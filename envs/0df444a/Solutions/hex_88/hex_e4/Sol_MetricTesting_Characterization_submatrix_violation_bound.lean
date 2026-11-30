-- Prove2me | solution 1 for MetricTesting.Characterization.submatrix_violation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:52:56.457881+00:00
-- url     : https://prove2.me/submissions/998149c9-26aa-457f-a6af-47f0c381ac51

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling

set_option autoImplicit false

noncomputable section

open MetricTesting.Characterization

attribute [local instance] Classical.propDecidable Classical.decEq

namespace CNVSub

theorem restrict_restrict {Λ : Set NNReal} {a b c : ℕ} (D : Array Λ c) (g : Fin b ↪ Fin c)
    (f : Fin a ↪ Fin b) :
    restrictArray (restrictArray D g) f = restrictArray D (f.trans g) := by
  funext e
  unfold restrictArray
  congr 1
  apply Subtype.ext
  simp [edgeMap, Finset.map_map]

/-- number of embeddings whose range contains `S`. -/
def cnt (r n : ℕ) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun g : Fin r ↪ Fin n => S ⊆ Finset.univ.map g).card

theorem exists_perm_map {n : ℕ} (S S' : Finset (Fin n)) (h : S.card = S'.card) :
    ∃ π : Equiv.Perm (Fin n), S.map π.toEmbedding = S' := by
  have hc : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ S'} := by
    simp [Fintype.card_coe, h]
  let e : {x // x ∈ S} ≃ {x // x ∈ S'} := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [Equiv.toEmbedding_apply]
    rw [Equiv.extendSubtype_apply_of_mem e x hx]
    exact (e ⟨x, hx⟩).2
  · rw [Finset.card_map, h]

theorem cnt_eq {r n : ℕ} (S S' : Finset (Fin n)) (h : S.card = S'.card) :
    cnt r n S = cnt r n S' := by
  obtain ⟨π, hπ⟩ := exists_perm_map S S' h
  unfold cnt
  refine Finset.card_bij' (fun g _ => g.trans π.toEmbedding)
    (fun g _ => g.trans π.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [← hπ, ← Finset.map_map]
    exact Finset.map_subset_map.mpr hg
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have : S = S'.map π.symm.toEmbedding := by
      rw [← hπ, Finset.map_map]; ext x; simp
    rw [this, ← Finset.map_map]
    exact Finset.map_subset_map.mpr hg
  · intro g _; ext x; simp
  · intro g _; ext x; simp

theorem sum_cnt {r n k : ℕ} :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), cnt r n S =
      Fintype.card (Fin r ↪ Fin n) * Nat.choose r k := by
  unfold cnt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.card_filter]
  have : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
      (fun S => S ⊆ Finset.univ.map g) = Finset.powersetCard k (Finset.univ.map g) := by
    ext S; simp [Finset.mem_powersetCard, and_comm]
  rw [this, Finset.card_powersetCard, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem cnt_mul {r n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    cnt r n S * Nat.choose n k = Fintype.card (Fin r ↪ Fin n) * Nat.choose r k := by
  rw [← sum_cnt (k := k)]
  have : ∀ S' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), cnt r n S' = cnt r n S := by
    intro S' hS'
    rw [Finset.mem_powersetCard] at hS'
    exact cnt_eq S' S (by rw [hS'.2, hS])
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

theorem invalid_le (F : LocalData) {n r : ℕ} (D : Array F.values n) (g : Fin r ↪ Fin n) :
    (if Valid F (restrictArray D g) then 0 else 1) ≤
      ((Violations F D).filter fun S => S ⊆ Finset.univ.map g).card := by
  split_ifs with hv
  · exact Nat.zero_le _
  · unfold Valid at hv
    push Not at hv
    obtain ⟨f, hf⟩ := hv
    rw [restrict_restrict] at hf
    apply Finset.card_pos.mpr
    refine ⟨Finset.univ.map (f.trans g), ?_⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · unfold Violations
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp, f.trans g, rfl, hf⟩
    · rw [← Finset.map_map]
      exact Finset.map_subset_map.mpr (Finset.subset_univ _)

theorem count_bound (F : LocalData) {n r : ℕ} (D : Array F.values n) :
    (Finset.univ.filter fun g : Fin r ↪ Fin n => ¬ Valid F (restrictArray D g)).card *
        Nat.choose n F.k ≤
      Nat.choose r F.k * (Violations F D).card * Fintype.card (Fin r ↪ Fin n) := by
  have h1 : (Finset.univ.filter fun g : Fin r ↪ Fin n => ¬ Valid F (restrictArray D g)).card ≤
      ∑ S ∈ Violations F D, cnt r n S := by
    calc _ = ∑ g : Fin r ↪ Fin n, (if Valid F (restrictArray D g) then 0 else 1) := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro g _
          split_ifs <;> simp_all
      _ ≤ ∑ g : Fin r ↪ Fin n, ((Violations F D).filter fun S => S ⊆ Finset.univ.map g).card :=
          Finset.sum_le_sum fun g _ => invalid_le F D g
      _ = ∑ S ∈ Violations F D, cnt r n S := by
          unfold cnt
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
  have hV : ∀ S ∈ Violations F D, S.card = F.k := by
    intro S hS
    unfold Violations at hS
    simp only [Finset.mem_filter] at hS
    exact hS.2.1
  calc _ ≤ (∑ S ∈ Violations F D, cnt r n S) * Nat.choose n F.k := Nat.mul_le_mul_right _ h1
    _ = ∑ S ∈ Violations F D, cnt r n S * Nat.choose n F.k := Finset.sum_mul _ _ _
    _ = ∑ S ∈ Violations F D, Fintype.card (Fin r ↪ Fin n) * Nat.choose r F.k :=
        Finset.sum_congr rfl fun S hS => cnt_mul S (hV S hS)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]; ring

end CNVSub

open CNVSub

theorem solution (F : LocalData) (n r : ℕ) (hk : F.k ≤ r) (hr : r ≤ n)
    (D : Array F.values n) :
    submatrixRejection F r D ≤
      (Nat.choose r F.k : ENNReal) * ENNReal.ofReal (violationDensity F D) := by
  set N := (Finset.univ.filter fun g : Fin r ↪ Fin n => ¬ Valid F (restrictArray D g)).card
  set E := Fintype.card (Fin r ↪ Fin n)
  have hE : 0 < E := by
    have : Nonempty (Fin r ↪ Fin n) := ⟨Fin.castLEEmb hr⟩
    exact Fintype.card_pos
  have hC : 0 < Nat.choose n F.k := Nat.choose_pos (hk.trans hr)
  have hsub : submatrixRejection F r D = ENNReal.ofReal ((N : ℝ) / (E : ℝ)) := by
    unfold submatrixRejection uniformAverage
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hE), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
    congr 1
    simp only [N, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro g _
    split_ifs <;> simp_all
  rw [hsub, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold violationDensity
  have hb := count_bound F D (r := r)
  have hb' : (N : ℝ) * (Nat.choose n F.k : ℝ) ≤
      (Nat.choose r F.k : ℝ) * ((Violations F D).card : ℝ) * (E : ℝ) := by exact_mod_cast hb
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hC' : (0 : ℝ) < Nat.choose n F.k := by exact_mod_cast hC
  rw [div_le_iff₀ hE', mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hC']
  linarith
