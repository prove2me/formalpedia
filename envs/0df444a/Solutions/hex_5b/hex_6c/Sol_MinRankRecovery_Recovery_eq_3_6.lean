-- Prove2me | solution 1 for MinRankRecovery.Recovery.eq_3_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:17:46.138888+00:00
-- url     : https://prove2.me/submissions/7120e93f-b76e-4a2f-892f-821c9dd7838f

import Mathlib
import Definitions.hex_a0.hex_96.Def_HighDimStat_MatrixRank_Core

open HighDimStat.MatrixRank Matrix

namespace P2M_5b6ce3a1

lemma nuclearNorm_of_diag {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : star U * U = 1) (μ : Fin n → ℝ)
    (hX : Xᴴ * X = U * diagonal μ * star U) :
    nuclearNorm X = ∑ i, Real.sqrt (μ i) := by
  have hroots := (posSemidef_conjTranspose_mul_self X).1.roots_charpoly_eq_eigenvalues₀
  have hcp : (Xᴴ * X).charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [hX, charpoly_mul_comm, ← mul_assoc, hU, one_mul, charpoly_diagonal]
  have hr2 : (Xᴴ * X).charpoly.roots = Multiset.map μ Finset.univ.val := by
    rw [hcp, Finset.prod_eq_multiset_prod]
    have := Polynomial.roots_multiset_prod_X_sub_C (Multiset.map μ Finset.univ.val)
    rw [Multiset.map_map] at this
    exact this
  rw [hr2, RCLike.ofReal_real_eq_id, Function.id_comp] at hroots
  unfold nuclearNorm singularValues
  rw [Equiv.sum_comp (finCongr (Fintype.card_fin n)).symm
    (fun s => Real.sqrt ((posSemidef_conjTranspose_mul_self X).1.eigenvalues₀ s))]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have := congrArg (fun s => (Multiset.map Real.sqrt s).sum) hroots
  simp only [Multiset.map_map] at this
  exact this.symm


/-- block projector diagonal -/
noncomputable def Dm {n : ℕ} (blk : Fin n → ℕ) (j : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun k => if blk k = j then 1 else 0)

noncomputable def Qm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (blk : Fin n → ℕ) (j : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := U * Dm blk j * star U

noncomputable def Rm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (blk : Fin n → ℕ) (j : ℕ) : Matrix (Fin m) (Fin n) ℝ := M * Qm U blk j

lemma Qm_conjTranspose {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (blk : Fin n → ℕ) (j : ℕ) :
    (Qm U blk j)ᴴ = Qm U blk j := by
  unfold Qm Dm
  rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc, star_trivial]

lemma Rm_gram {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (hU1 : star U * U = 1)
    (hspec : Mᴴ * M = U * diagonal lam * star U) (blk : Fin n → ℕ) (i j : ℕ) :
    (Rm M U blk i)ᴴ * Rm M U blk j =
      U * diagonal (fun k => if blk k = i ∧ blk k = j then lam k else 0) * star U := by
  unfold Rm
  rw [conjTranspose_mul, Qm_conjTranspose]
  have : Qm U blk i * Mᴴ * (M * Qm U blk j) = Qm U blk i * (Mᴴ * M) * Qm U blk j := by
    simp only [Matrix.mul_assoc]
  rw [this, hspec]
  unfold Qm Dm
  have e : U * diagonal (fun k => if blk k = i then (1:ℝ) else 0) * star U *
      (U * diagonal lam * star U) * (U * diagonal (fun k => if blk k = j then 1 else 0) * star U) =
      U * (diagonal (fun k => if blk k = i then (1:ℝ) else 0) * (star U * U) * diagonal lam *
        (star U * U) * diagonal (fun k => if blk k = j then 1 else 0)) * star U := by
    simp only [Matrix.mul_assoc]
  rw [e, hU1, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 3
  funext k
  by_cases hi : blk k = i <;> by_cases hj : blk k = j <;> simp [hi, hj]

lemma trace_gram {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    traceInner A B = trace (Aᴴ * B) := by
  unfold traceInner trace
  simp only [diag_apply, mul_apply, conjTranspose_apply, star_trivial]
  exact Finset.sum_comm

lemma frob_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = Real.sqrt (trace (Aᴴ * A)) := by
  unfold frobeniusNorm
  rw [← trace_gram]
  unfold traceInner
  simp only [sq]


lemma card_block {n : ℕ} (c : ℕ) (hc : 0 < c) (ρ : Fin n → ℕ) (hρinj : Function.Injective ρ)
    (j : ℕ) : (Finset.univ.filter (fun k => ρ k / c = j)).card ≤ c := by
  calc (Finset.univ.filter (fun k => ρ k / c = j)).card
      ≤ (Finset.Ico (c * j) (c * j + c)).card := by
        apply Finset.card_le_card_of_injOn ρ
        · intro k hk
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
          simp only [Finset.coe_Ico, Set.mem_Ico]
          constructor
          · rw [← hk]; exact Nat.mul_div_le (ρ k) c
          · rw [← hk]
            have := Nat.lt_div_mul_add (a := ρ k) hc
            rw [Nat.mul_comm c]
            exact this
        · exact hρinj.injOn
    _ = c := by simp

lemma block_ineq {n : ℕ} (c : ℕ) (hc : 0 < c) (ρ : Fin n → ℕ) (hρlt : ∀ k, ρ k < n)
    (hρinj : Function.Injective ρ) (hρsurj : ∀ t < n, ∃ k, ρ k = t) (lam : Fin n → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hanti : ∀ k k', ρ k < ρ k' → lam k' ≤ lam k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ (j : ℕ)),
      Real.sqrt (∑ k ∈ Finset.univ.filter (fun k => ρ k / c = j), lam k) ≤
      1 / Real.sqrt c * ∑ k, Real.sqrt (lam k) := by
  set T : ℕ → Finset (Fin n) := fun j => Finset.univ.filter (fun k => ρ k / c = j) with hT
  set S : ℕ → ℝ := fun j => ∑ k ∈ T j, Real.sqrt (lam k) with hS
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hcR
  have hS0 : ∀ j, 0 ≤ S j := fun j => Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
  have hA : ∀ j' : ℕ, Real.sqrt (∑ k ∈ T (j' + 1), lam k) ≤ S j' / Real.sqrt c := by
    intro j'
    by_cases hne : (T (j' + 1)).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀' : ρ k₀ / c = j' + 1 := by simpa [hT] using hk₀
      have hord : ∀ k ∈ T (j' + 1), ∀ k' ∈ T j', Real.sqrt (lam k) ≤ Real.sqrt (lam k') := by
        intro k hk k' hk'
        have h1 : ρ k / c = j' + 1 := by simpa [hT] using hk
        have h2 : ρ k' / c = j' := by simpa [hT] using hk'
        apply Real.sqrt_le_sqrt
        apply hanti
        by_contra hcon
        push Not at hcon
        have := Nat.div_le_div_right (c := c) hcon
        omega
      have hcard : c ≤ (T j').card := by
        have hsub : Finset.Ico (c * j') (c * j' + c) ⊆ (T j').image ρ := by
          intro t ht
          rw [Finset.mem_Ico] at ht
          have htn : t < n := by
            have h1 : c * (j' + 1) ≤ ρ k₀ := by rw [← hk₀']; exact Nat.mul_div_le _ _
            have h2 := hρlt k₀
            have h3 : c * (j' + 1) = c * j' + c := by ring
            omega
          obtain ⟨k, hk⟩ := hρsurj t htn
          rw [Finset.mem_image]
          refine ⟨k, ?_, hk⟩
          simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hk]
          apply Nat.div_eq_of_lt_le
          · rw [Nat.mul_comm]; exact ht.1
          · have : (j' + 1) * c = c * j' + c := by ring
            rw [this]; exact ht.2
        calc c = (Finset.Ico (c * j') (c * j' + c)).card := by simp
          _ ≤ ((T j').image ρ).card := Finset.card_le_card hsub
          _ ≤ (T j').card := Finset.card_image_le
      have hbound : ∀ k ∈ T (j' + 1), Real.sqrt (lam k) ≤ S j' / c := by
        intro k hk
        rw [le_div_iff₀ hcR]
        calc Real.sqrt (lam k) * c ≤ Real.sqrt (lam k) * (T j').card := by
              gcongr
          _ = ∑ k' ∈ T j', Real.sqrt (lam k) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ S j' := Finset.sum_le_sum fun k' hk' => hord k hk k' hk'
      have hsum : ∑ k ∈ T (j' + 1), lam k ≤ (S j') ^ 2 / c := by
        calc ∑ k ∈ T (j' + 1), lam k = ∑ k ∈ T (j' + 1), (Real.sqrt (lam k)) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => (Real.sq_sqrt (hlam k)).symm
          _ ≤ ∑ k ∈ T (j' + 1), (S j' / c) ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbound k hk) 2
          _ = (T (j' + 1)).card * (S j' / c) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ c * (S j' / c) ^ 2 := by
              gcongr
              exact_mod_cast card_block c hc ρ hρinj (j' + 1)
          _ = (S j') ^ 2 / c := by field_simp
      calc Real.sqrt (∑ k ∈ T (j' + 1), lam k) ≤ Real.sqrt ((S j') ^ 2 / c) :=
            Real.sqrt_le_sqrt hsum
        _ = S j' / Real.sqrt c := by
            rw [Real.sqrt_div' _ hcR.le, Real.sqrt_sq (hS0 _)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty, Real.sqrt_zero]
      exact div_nonneg (hS0 _) hsc.le
  have hinj : Set.InjOn (fun j : Fin n => (j : ℕ) - 1)
      ↑(Finset.univ.filter (fun j : Fin n => 1 ≤ (j : ℕ))) := by
    intro j₁ h₁ j₂ h₂ h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
    simp only at h
    exact Fin.ext (by omega)
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ (j : ℕ)),
        Real.sqrt (∑ k ∈ Finset.univ.filter (fun k => ρ k / c = j), lam k)
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ (j : ℕ)), S ((j : ℕ) - 1) / Real.sqrt c := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ (j : ℕ) := by simpa using hj
        have := hA ((j : ℕ) - 1)
        rwa [Nat.sub_add_cancel hj1] at this
    _ = (∑ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ (j : ℕ)), S ((j : ℕ) - 1)) /
          Real.sqrt c := by
        rw [Finset.sum_div]
    _ ≤ (∑ j' ∈ Finset.range n, S j') / Real.sqrt c := by
        gcongr
        rw [← Finset.sum_image (f := S) hinj]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          rw [Finset.mem_image] at ht
          obtain ⟨j, _, rfl⟩ := ht
          rw [Finset.mem_range]
          have := j.isLt
          omega
        · intro t _ _
          exact hS0 t
    _ = (∑ k, Real.sqrt (lam k)) / Real.sqrt c := by
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (g := fun k => ρ k / c)
          (fun k _ => Finset.mem_range.2 (lt_of_le_of_lt (Nat.div_le_self _ _) (hρlt k))) _
    _ = 1 / Real.sqrt c * ∑ k, Real.sqrt (lam k) := by ring

lemma col_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (hU1 : star U * U = 1)
    (hspec : Mᴴ * M = U * diagonal lam * star U) (k : Fin n) (hk : lam k = 0) (a : Fin m) :
    (M * U) a k = 0 := by
  have hG : (M * U)ᴴ * (M * U) = diagonal lam := by
    rw [conjTranspose_mul, ← star_eq_conjTranspose]
    calc star U * Mᴴ * (M * U) = star U * (Mᴴ * M) * U := by simp only [Matrix.mul_assoc]
      _ = star U * (U * diagonal lam * star U) * U := by rw [hspec]
      _ = (star U * U) * diagonal lam * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal lam := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hkk := congrFun (congrFun hG k) k
  simp only [mul_apply, conjTranspose_apply, star_trivial, diagonal_apply_eq] at hkk
  rw [hk] at hkk
  have := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_self_nonneg ((M * U) a k))).1 hkk a (Finset.mem_univ _)
  exact mul_self_eq_zero.1 this

lemma range_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (hU1 : star U * U = 1)
    (hspec : Mᴴ * M = U * diagonal lam * star U) (blk : Fin n → ℕ) (j : ℕ) :
    LinearMap.range (Matrix.toLin' (Rm M U blk j)ᵀ) ≤ LinearMap.range (Matrix.toLin' Mᵀ) := by
  have hQ : (Qm U blk j)ᵀ = Qm U blk j := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact Qm_conjTranspose U blk j
  have hMt : Mᵀ = Mᴴ := (conjTranspose_eq_transpose_of_trivial M).symm
  set W : Matrix (Fin m) (Fin m) ℝ :=
    M * U * diagonal (fun k => if blk k = j then (lam k)⁻¹ else 0) * star U * Mᴴ with hW
  have hkey : (Qm U blk j)ᵀ * Mᵀ = Mᵀ * W := by
    rw [hQ, hMt]
    have e1 : Mᴴ * W = U * (diagonal lam *
        diagonal (fun k => if blk k = j then (lam k)⁻¹ else 0)) * (star U * Mᴴ) := by
      calc Mᴴ * W = (Mᴴ * M) * U * diagonal (fun k => if blk k = j then (lam k)⁻¹ else 0) *
            star U * Mᴴ := by simp only [hW, Matrix.mul_assoc]
        _ = U * diagonal lam * (star U * U) *
            diagonal (fun k => if blk k = j then (lam k)⁻¹ else 0) * (star U * Mᴴ) := by
            rw [hspec]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e1]
    unfold Qm Dm
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [diagonal_mul_diagonal]
    ext k a
    rw [diagonal_mul, diagonal_mul]
    by_cases hb : blk k = j
    · by_cases hl : lam k = 0
      · have : (star U * Mᴴ) k a = 0 := by
          have h0 := col_zero M U lam hU1 hspec k hl a
          rw [star_eq_conjTranspose, ← conjTranspose_mul, conjTranspose_apply, h0, star_zero]
        rw [this]; simp
      · simp [hb, hl]
    · simp [hb]
  show LinearMap.range (Matrix.toLin' (M * Qm U blk j)ᵀ) ≤ _
  rw [transpose_mul, hkey, Matrix.toLin'_mul]
  exact LinearMap.range_comp_le_range _ _

end P2M_5b6ce3a1

open P2M_5b6ce3a1 in
theorem solution {m n : ℕ} (r : ℕ) (hr : 1 ≤ r) (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (N : ℕ) (R : Fin N → Matrix (Fin m) (Fin n) ℝ),
      M = ∑ i, R i ∧
      (∀ i, (R i).rank ≤ 3 * r) ∧
      (∀ i j, i ≠ j → traceInner (R i) (R j) = 0) ∧
      nuclearNorm M = ∑ i, nuclearNorm (R i) ∧
      (∀ i, LinearMap.range (Matrix.toLin' (R i)) ≤ LinearMap.range (Matrix.toLin' M)) ∧
      (∀ i, LinearMap.range (Matrix.toLin' (R i)ᵀ) ≤ LinearMap.range (Matrix.toLin' Mᵀ)) ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => 1 ≤ (i : ℕ)), frobeniusNorm (R i) ≤
        1 / Real.sqrt (3 * r) * nuclearNorm M := by
  classical
  set hG := (posSemidef_conjTranspose_mul_self M).1 with hGdef
  set U : Matrix (Fin n) (Fin n) ℝ := (hG.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
  have hU1 : star U * U = 1 := mem_unitaryGroup_iff'.1 hG.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := mem_unitaryGroup_iff.1 hG.eigenvectorUnitary.2
  set lam := hG.eigenvalues with hlamdef
  have hspec : Mᴴ * M = U * diagonal lam * star U := by
    have := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at this
    exact this
  have hlam : ∀ k, 0 ≤ lam k := (posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) with he
  set ρ : Fin n → ℕ := fun k => ((e.symm k : Fin (Fintype.card (Fin n))) : ℕ) with hρ
  have hρlt : ∀ k, ρ k < n := fun k => by
    have := (e.symm k).isLt
    simpa [hρ] using this
  have hρinj : Function.Injective ρ := fun k k' h => e.symm.injective (Fin.ext h)
  have hρsurj : ∀ t < n, ∃ k, ρ k = t := fun t ht =>
    ⟨e ⟨t, by simpa using ht⟩, by simp [hρ]⟩
  have hanti : ∀ k k', ρ k < ρ k' → lam k' ≤ lam k := fun k k' h =>
    hG.eigenvalues₀_antitone (le_of_lt (show e.symm k < e.symm k' from h))
  set c := 3 * r with hc
  have hcpos : 0 < c := by omega
  set blk : Fin n → ℕ := fun k => ρ k / c with hblk
  have hblklt : ∀ k, blk k < n := fun k => lt_of_le_of_lt (Nat.div_le_self _ _) (hρlt k)
  refine ⟨n, fun j => Rm M U blk j, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- sum
    have hD : ∑ j : Fin n, Dm blk (j : ℕ) = 1 := by
      ext a b
      simp only [Matrix.sum_apply, Dm, diagonal_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        simp only [if_true]
        rw [Finset.sum_eq_single ⟨blk a, hblklt a⟩]
        · simp
        · intro j _ hj
          have : blk a ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
          simp [this]
        · simp
      · simp [hab]
    calc M = M * (U * (∑ j : Fin n, Dm blk j) * star U) := by
          rw [hD, Matrix.mul_one, hU2, Matrix.mul_one]
      _ = ∑ j : Fin n, Rm M U blk j := by
          simp only [Rm, Qm, Finset.mul_sum, Finset.sum_mul]
          rw [Matrix.mul_sum]
  · -- rank
    intro j
    show (M * (U * Dm blk j * star U)).rank ≤ c
    calc (M * (U * Dm blk j * star U)).rank ≤ (U * Dm blk j * star U).rank := rank_mul_le_right _ _
      _ ≤ (U * Dm blk j).rank := rank_mul_le_left _ _
      _ ≤ (Dm blk j).rank := rank_mul_le_right _ _
      _ = Fintype.card {k // (if blk k = (j : ℕ) then (1:ℝ) else 0) ≠ 0} := by
          unfold Dm; rw [rank_diagonal]
      _ = (Finset.univ.filter (fun k => ρ k / c = (j : ℕ))).card := by
          rw [Fintype.card_subtype]
          congr 1
          ext k
          simp [hblk]
      _ ≤ c := card_block c hcpos ρ hρinj j
  · -- orthogonality
    intro i j hij
    rw [trace_gram, Rm_gram M U lam hU1 hspec blk i j]
    have : (fun k => if blk k = (i : ℕ) ∧ blk k = (j : ℕ) then lam k else 0) = fun _ => 0 := by
      funext k
      have : ¬ (blk k = (i : ℕ) ∧ blk k = (j : ℕ)) := fun h => hij (Fin.ext (h.1.symm.trans h.2))
      simp [this]
    rw [this, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, trace_zero]
  · -- nuclear norm
    rw [nuclearNorm_of_diag M U hU1 lam hspec]
    have hR : ∀ j : Fin n, nuclearNorm (Rm M U blk j) =
        ∑ k, (if blk k = (j : ℕ) then Real.sqrt (lam k) else 0) := by
      intro j
      rw [nuclearNorm_of_diag _ U hU1 _ (Rm_gram M U lam hU1 hspec blk j j)]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : blk k = (j : ℕ) <;> simp [h]
    simp only [hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single ⟨blk k, hblklt k⟩]
    · simp
    · intro j _ hj
      have : blk k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp
  · intro i
    show LinearMap.range (Matrix.toLin' (M * Qm U blk i)) ≤ _
    rw [Matrix.toLin'_mul]
    exact LinearMap.range_comp_le_range _ _
  · intro i
    exact range_transpose M U lam hU1 hspec blk i
  · -- frobenius
    have hF : ∀ j : Fin n, frobeniusNorm (Rm M U blk j) =
        Real.sqrt (∑ k ∈ Finset.univ.filter (fun k => ρ k / c = (j : ℕ)), lam k) := by
      intro j
      rw [frob_sq, Rm_gram M U lam hU1 hspec blk j j, trace_mul_comm, ← Matrix.mul_assoc, hU1,
        Matrix.one_mul, trace_diagonal, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hblk]
    simp only [hF]
    rw [nuclearNorm_of_diag M U hU1 lam hspec]
    have h3r : Real.sqrt (3 * (r : ℝ)) = Real.sqrt (c : ℝ) := by rw [hc]; push_cast; ring_nf
    rw [h3r]
    exact block_ineq c hcpos ρ hρlt hρinj hρsurj lam hlam hanti
