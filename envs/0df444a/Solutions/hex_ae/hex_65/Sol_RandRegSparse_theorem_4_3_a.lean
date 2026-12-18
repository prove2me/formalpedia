-- Prove2me | solution 1 for RandRegSparse.theorem_4_3_a
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:39:37.225601+00:00
-- url     : https://prove2.me/submissions/e14ef173-7848-4385-a75a-196294310dc9

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport
import Theorems.hex_28.hex_14.Thm_RandRegSparse_cm_no_big_cut
import Theorems.hex_2d.hex_0f.Thm_RandRegSparse_cm_edge_density_set
import Theorems.hex_ce.hex_bc.Thm_RandRegSparse_loss_bound_expansion

namespace RandRegSparse.SP
end RandRegSparse.SP

namespace RandRegSparse.T43

open Finset Real
open scoped Classical

variable {n d : ℕ}

/-- No-big-cut failure: two disjoint sets of size `≥ K` with no configuration edge between them. -/
def CutE (M : AFIsingKS.Matching n d) (K : ℕ) : Prop :=
  ∃ X Y : Finset (Fin n), Disjoint X Y ∧ K ≤ X.card ∧ K ≤ Y.card ∧ cmEdgeCount M X Y = 0

lemma cmProb_mono {P Q : AFIsingKS.Matching n d → Prop} (h : ∀ M, P M → Q M) :
    AFIsingKS.cmProb P ≤ AFIsingKS.cmProb Q := by
  unfold AFIsingKS.cmProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (fun M => by simp only [mem_filter, mem_univ, true_and]; exact h M)

lemma cmProb_nonneg (P : AFIsingKS.Matching n d → Prop) : 0 ≤ AFIsingKS.cmProb P := by
  unfold AFIsingKS.cmProb; positivity

lemma cmProb_exists_le {ι : Type*} (s : Finset ι) (P : ι → AFIsingKS.Matching n d → Prop) :
    AFIsingKS.cmProb (fun M => ∃ c ∈ s, P c M) ≤ ∑ c ∈ s, AFIsingKS.cmProb (P c) := by
  unfold AFIsingKS.cmProb
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have : univ.filter (fun M => ∃ c ∈ s, P c M) ⊆ s.biUnion (fun c => univ.filter (P c)) := by
    intro M hM; simp only [mem_filter, mem_univ, true_and] at hM
    obtain ⟨c, hc, h⟩ := hM; exact mem_biUnion.2 ⟨c, hc, by simp [h]⟩
  have h2 := (card_le_card this).trans card_biUnion_le
  convert (Nat.cast_le (α := ℝ)).2 h2 using 1
  · congr 2; ext M; simp
  · push_cast; apply sum_congr rfl; intro c _; congr 2

lemma cmProb_or_le (P Q : AFIsingKS.Matching n d → Prop) :
    AFIsingKS.cmProb (fun M => P M ∨ Q M) ≤ AFIsingKS.cmProb P + AFIsingKS.cmProb Q := by
  unfold AFIsingKS.cmProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have : univ.filter (fun M => P M ∨ Q M) ⊆ univ.filter P ∪ univ.filter Q := by
    intro M hM; simp only [mem_filter, mem_univ, true_and, mem_union] at hM ⊢; exact hM
  have h2 := (card_le_card this).trans (card_union_le _ _)
  convert (Nat.cast_le (α := ℝ)).2 h2 using 1
  · congr 2; ext M; simp
  · push_cast; congr 3

lemma matching_nonempty (h : Even (n * d)) : Nonempty (AFIsingKS.Matching n d) := by
  obtain ⟨m, hm⟩ := h
  let e : Fin n × Fin d ≃ Fin m × Fin 2 :=
    finProdFinEquiv.trans ((finCongr (by omega : n * d = m * 2)).trans finProdFinEquiv.symm)
  let f : Equiv.Perm (Fin m × Fin 2) := Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)
  let g : Equiv.Perm (Fin n × Fin d) := e.trans (f.trans e.symm)
  have key : ∀ b : Fin 2, Equiv.swap (0 : Fin 2) 1 b ≠ b := by decide
  have key2 : ∀ b : Fin 2, Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 b) = b := by decide
  have hf : ∀ y, f (f y) = y := by
    rintro ⟨i, b⟩
    simp only [f, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, key2]
  refine ⟨⟨g, ?_, ?_⟩⟩
  · intro x
    simp only [g, Equiv.trans_apply, Equiv.apply_symm_apply, hf, Equiv.symm_apply_apply]
  · intro x hx
    have h1 : f (e x) = e x := by
      have := congrArg e hx
      simpa [g] using this
    simp only [f, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Prod.ext_iff,
      true_and] at h1
    exact key _ h1.2

lemma card_matching_pos (h : Even (n * d)) : 0 < Fintype.card (AFIsingKS.Matching n d) :=
  Fintype.card_pos_iff.2 (matching_nonempty h)

lemma markov (Y : AFIsingKS.Matching n d → ℝ) (hY : ∀ M, 0 ≤ Y M) (t : ℝ) (ht : 0 < t) :
    AFIsingKS.cmProb (fun M => t < Y M) ≤ AFIsingKS.cmE (K := ℝ) Y / t := by
  unfold AFIsingKS.cmProb AFIsingKS.cmE
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ ht]
  calc ((univ.filter (fun M => t < Y M)).card : ℝ) * t = ∑ M ∈ univ.filter (fun M => t < Y M), t := by
        simp
    _ ≤ ∑ M ∈ univ.filter (fun M => t < Y M), Y M := sum_le_sum fun M hM => (mem_filter.1 hM).2.le
    _ ≤ ∑ M, Y M := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun M _ _ => hY M

lemma cmProb_compl (P : AFIsingKS.Matching n d → Prop) (h : Even (n * d)) :
    AFIsingKS.cmProb P = 1 - AFIsingKS.cmProb (fun M => ¬ P M) := by
  unfold AFIsingKS.cmProb
  have hc : (0 : ℝ) < Fintype.card (AFIsingKS.Matching n d) := by
    exact_mod_cast card_matching_pos h
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc.ne']
  have := card_filter_add_card_filter_not (s := (univ : Finset (AFIsingKS.Matching n d))) P
  rw [card_univ] at this
  rw [← this, Nat.cast_add]
  congr 2 <;> congr 1 <;> ext M <;> simp

end RandRegSparse.T43

namespace RandRegSparse.T4a

open Finset Real RandRegSparse.T43
open scoped Classical

variable {n d : ℕ}

/-- Small sets with at least as many (multi)edges as vertices (all sizes `1..K₀`). -/
noncomputable def cyc' (M : AFIsingKS.Matching n d) (K₀ : ℕ) : ℕ :=
  (univ.filter (fun C : Finset (Fin n) =>
    1 ≤ C.card ∧ C.card ≤ K₀ ∧ 2 * C.card ≤ cmEdgeCount M C C)).card

lemma perset (Z : Finset (Fin n)) (i : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hz : 4 * Z.card ≤ n) :
    AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => 2 * i ≤ cmEdgeCount M Z Z) ≤
      exp (4 * d * (Z.card : ℝ) ^ 2 / n) * (d * (Z.card : ℝ) ^ 2 / n) ^ i / (i.factorial : ℝ) :=
  RandRegSparse.cm_edge_density_set Z i hd hn hz

/-- **Loss bound for a fixed graph.** -/
theorem L_bound (M : AFIsingKS.Matching n d) (p r : ℝ) (K z₁ z₂ lam β K₀ : ℕ)
    (hcut : ¬ CutE M K)
    (hden1 : ∀ Z : Finset (Fin n), Z.card ≤ z₁ → cmEdgeCount M Z Z ≤ 3 * Z.card + 1)
    (hden2 : ∀ Z : Finset (Fin n), z₁ < Z.card → Z.card ≤ z₂ → cmEdgeCount M Z Z < 2 * lam * Z.card)
    (hz : (β + 1) * (2 * K) ≤ z₂) (hlam : lam * (β + 1) ≤ d) (hβd : 3 * (β + 1) ≤ 2 * d)
    (hβ : 1 ≤ β) (hd : 3 ≤ d) (hK₀ : 2 ≤ K₀)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : 1 - p = r ^ 3)
    (hb1 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * r ^ (2 * d - 6) ≤ 1)
    (hb2 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * (1 - p) ^ (β - 1) ≤ 1 / 2) :
    SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤
      n * (p * (1 - p) ^ d) + 5 * (cyc' M K₀ : ℝ) +
        n * ((2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 3 * r ^ (4 * d - 12) +
          (1 / 2) ^ (z₁ / (d + 1))) + ((n / K₀ : ℕ) : ℝ) := by
  have h := RandRegSparse.loss_bound_expansion M p r K z₁ z₂ lam β K₀
    (fun X Y hXY hX hY h0 => hcut ⟨X, Y, hXY, hX, hY, h0⟩) hden1 hden2 hz hlam hβd hβ hd hK₀
    hp0 hp1 hr0 hr1 hq hb1 hb2
  convert h using 4
  unfold cyc'
  congr 3

/-- Union bound over all sets of the given sizes. -/
lemma dens_union (zs : Finset ℕ) (i : ℕ → ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hz : ∀ z ∈ zs, 4 * z ≤ n) :
    AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
        ∃ Z : Finset (Fin n), Z.card ∈ zs ∧ 2 * i Z.card ≤ cmEdgeCount M Z Z) ≤
      ∑ z ∈ zs, (n.choose z : ℝ) *
        (exp (4 * d * (z : ℝ) ^ 2 / n) * (d * (z : ℝ) ^ 2 / n) ^ (i z) / ((i z).factorial : ℝ)) := by
  refine (cmProb_mono (Q := fun M => ∃ z ∈ zs, ∃ Z ∈ (univ : Finset (Fin n)).powersetCard z,
      2 * i z ≤ cmEdgeCount M Z Z) ?_).trans ?_
  · rintro M ⟨Z, hZ, h⟩
    exact ⟨Z.card, hZ, Z, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, h⟩
  refine (cmProb_exists_le _ _).trans (sum_le_sum fun z hz' => ?_)
  refine (cmProb_exists_le _ _).trans ?_
  have hcard : ((univ : Finset (Fin n)).powersetCard z).card = n.choose z := by simp
  rw [← hcard, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun Z hZ => ?_
  have hZc : Z.card = z := (mem_powersetCard.1 hZ).2
  have := perset (d := d) Z (i z) hd hn (by rw [hZc]; exact hz z hz')
  rw [hZc] at this
  exact this

/-- Expected number of small dense sets. -/
lemma E_cyc (K₀ : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 4 * K₀ ≤ n) :
    AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d => (cyc' M K₀ : ℝ)) ≤
      ∑ z ∈ Icc 1 K₀, (n.choose z : ℝ) *
        (exp (4 * d * (z : ℝ) ^ 2 / n) * (d * (z : ℝ) ^ 2 / n) ^ z / (z.factorial : ℝ)) := by
  have e1 : AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d => (cyc' M K₀ : ℝ)) =
      ∑ C : Finset (Fin n), AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
        1 ≤ C.card ∧ C.card ≤ K₀ ∧ 2 * C.card ≤ cmEdgeCount M C C) := by
    unfold AFIsingKS.cmE AFIsingKS.cmProb cyc'
    rw [← sum_div]
    congr 1
    simp_rw [card_filter]
    push_cast
    rw [sum_comm]
  rw [e1]
  have e2 : ∀ C : Finset (Fin n), AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
        1 ≤ C.card ∧ C.card ≤ K₀ ∧ 2 * C.card ≤ cmEdgeCount M C C) =
      if C.card ∈ Icc 1 K₀ then AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
        2 * C.card ≤ cmEdgeCount M C C) else 0 := by
    intro C
    split_ifs with h
    · rw [mem_Icc] at h
      unfold AFIsingKS.cmProb; congr 3; ext M; simp [h.1, h.2]
    · rw [mem_Icc] at h
      unfold AFIsingKS.cmProb
      have : ∀ M : AFIsingKS.Matching n d,
          ¬ (1 ≤ C.card ∧ C.card ≤ K₀ ∧ 2 * C.card ≤ cmEdgeCount M C C) :=
        fun M h' => h ⟨h'.1, h'.2.1⟩
      simp only [Nat.cast_eq_zero, div_eq_zero_iff, card_eq_zero, filter_eq_empty_iff]
      left; intro M _; exact this M
  simp_rw [e2]
  rw [← sum_filter]
  have e3 : univ.filter (fun C : Finset (Fin n) => C.card ∈ Icc 1 K₀) =
      (Icc 1 K₀).biUnion (fun z => (univ : Finset (Fin n)).powersetCard z) := by
    ext C; simp [mem_powersetCard]
  rw [e3, sum_biUnion]
  · refine sum_le_sum fun z hz => ?_
    have hcard : ((univ : Finset (Fin n)).powersetCard z).card = n.choose z := by simp
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun C hC => ?_
    have hCc : C.card = z := (mem_powersetCard.1 hC).2
    have hz4 : 4 * C.card ≤ n := by rw [hCc]; have := (mem_Icc.1 hz).2; omega
    have := perset (d := d) C C.card hd hn hz4
    rw [hCc] at this ⊢
    exact this
  · intro z _ z' _ hzz'
    rw [Function.onFun, disjoint_left]
    intro C h1 h2
    exact hzz' ((mem_powersetCard.1 h1).2.symm.trans (mem_powersetCard.1 h2).2)

end RandRegSparse.T4a

-- ===== Num4a =====

namespace RandRegSparse.N4a

open Finset Real

/-- Generic bound on `C(n,z) e^{4dz²/n} (dz²/n)^i / i!`. -/
lemma term_gen (n z i : ℕ) (d : ℝ) (hn : 1 ≤ n) (hz : 1 ≤ z) (hd : 0 ≤ d) :
    (n.choose z : ℝ) * (exp (4 * d * (z : ℝ) ^ 2 / n) * (d * (z : ℝ) ^ 2 / n) ^ i /
        (i.factorial : ℝ)) ≤
      exp (z + 4 * d * (z : ℝ) ^ 2 / n) * ((n : ℝ) / z) ^ z *
        (exp 1 * d * (z : ℝ) ^ 2 / (n * i)) ^ i := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have hzf : (0 : ℝ) < z.factorial := by exact_mod_cast Nat.factorial_pos z
  have hif : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have h1 : (n.choose z : ℝ) ≤ ((n : ℝ) / z) ^ z * exp z := by
    refine (Nat.choose_le_pow_div z n).trans ?_
    have h := pow_div_factorial_le_exp (x := (z : ℝ)) hzr.le z
    have e : (n : ℝ) ^ z / (z.factorial : ℝ) = ((n : ℝ) / z) ^ z * ((z : ℝ) ^ z / z.factorial) := by
      rw [div_pow]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : (d * (z : ℝ) ^ 2 / n) ^ i / (i.factorial : ℝ) ≤
      (exp 1 * d * (z : ℝ) ^ 2 / (n * i)) ^ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    have hir : (0 : ℝ) < i := by exact_mod_cast hi
    have h := pow_div_factorial_le_exp (x := (i : ℝ)) hir.le i
    have e : (d * (z : ℝ) ^ 2 / n) ^ i / (i.factorial : ℝ) =
        (d * (z : ℝ) ^ 2 / (n * i)) ^ i * ((i : ℝ) ^ i / i.factorial) := by
      rw [div_pow, div_pow, mul_pow]; field_simp; ring
    rw [e]
    have e2 : (exp 1 * d * (z : ℝ) ^ 2 / (n * i)) ^ i = (d * (z : ℝ) ^ 2 / (n * i)) ^ i * exp i := by
      rw [show exp (i : ℝ) = exp 1 ^ i by rw [← exp_nat_mul, mul_one]]
      rw [← mul_pow]; congr 1; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hE : 0 ≤ exp (4 * d * (z : ℝ) ^ 2 / n) := (exp_pos _).le
  calc (n.choose z : ℝ) * (exp (4 * d * (z : ℝ) ^ 2 / n) * (d * (z : ℝ) ^ 2 / n) ^ i /
        (i.factorial : ℝ))
      = (n.choose z : ℝ) * (exp (4 * d * (z : ℝ) ^ 2 / n) *
          ((d * (z : ℝ) ^ 2 / n) ^ i / (i.factorial : ℝ))) := by ring
    _ ≤ (((n : ℝ) / z) ^ z * exp z) * (exp (4 * d * (z : ℝ) ^ 2 / n) *
          (exp 1 * d * (z : ℝ) ^ 2 / (n * i)) ^ i) := by
        apply mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hE) (by positivity) (by positivity)
    _ = _ := by rw [exp_add]; ring

/-- `∑_{z=1}^{N} z 2^{-(z-1)} ≤ 4`. -/
lemma sum_lin_half (N : ℕ) : ∑ z ∈ Icc 1 N, (z : ℝ) * (1 / 2) ^ (z - 1) ≤ 4 := by
  have key : ∀ N : ℕ, ∑ z ∈ Icc 1 N, (z : ℝ) * (1 / 2) ^ (z - 1) + (N + 2) * (1 / 2) ^ N * 2 = 4 := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega)]
      have : (((N + 1 : ℕ) : ℝ) + 2) * (1 / 2) ^ (N + 1) * 2 =
          (N + 2) * (1 / 2) ^ N * 2 - ((N : ℝ) + 1) * (1 / 2) ^ N := by
        push_cast; rw [pow_succ]; ring
      rw [this, show N + 1 - 1 = N by omega]
      push_cast
      linarith
  have := key N
  have : 0 ≤ ((N : ℝ) + 2) * (1 / 2) ^ N * 2 := by positivity
  linarith

/-- `∑_{z ∈ (a, b]} 2^{-z} ≤ 2^{-a}`. -/
lemma sum_half_Ioc (a b : ℕ) : ∑ z ∈ Ioc a b, ((1 : ℝ) / 2) ^ z ≤ (1 / 2) ^ a := by
  rcases le_or_gt b a with h | h
  · rw [Ioc_eq_empty (by omega)]; simp
  have e : Ioc a b = Ico (a + 1) (b + 1) := by ext z; simp only [mem_Ioc, mem_Ico]; omega
  rw [e]
  refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
  rw [pow_succ]; ring

/-- **Density at scale 1.5.** -/
lemma dens1_sum (n : ℕ) (d : ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d) (z₁ : ℕ)
    (hz₁ : (z₁ : ℝ) ≤ n / (4 * exp 7 * d ^ 3)) :
    ∑ z ∈ Icc 1 z₁, (n.choose z : ℝ) *
        (exp (4 * d * (z : ℝ) ^ 2 / n) * (d * (z : ℝ) ^ 2 / n) ^ ((3 * z + 2) / 2) /
          (((3 * z + 2) / 2).factorial : ℝ)) ≤ 4 * exp 4 * d ^ 2 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d := by linarith
  have hE7 : (1 : ℝ) ≤ exp 7 := one_le_exp (by norm_num)
  have hterm : ∀ z ∈ Icc 1 z₁, (n.choose z : ℝ) *
      (exp (4 * d * (z : ℝ) ^ 2 / n) * (d * (z : ℝ) ^ 2 / n) ^ ((3 * z + 2) / 2) /
        (((3 * z + 2) / 2).factorial : ℝ)) ≤ exp 4 * d ^ 2 / n * ((z : ℝ) * (1 / 2) ^ (z - 1)) := by
    intro z hz
    obtain ⟨hz1, hzz⟩ := mem_Icc.1 hz
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
    rw [show k + 1 - 1 = k by omega]
    set z := k + 1 with hzdef
    set i := (3 * z + 2) / 2 with hi
    have hzi : z + 1 ≤ i := by omega
    have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    have hz0 : (0 : ℝ) < z := by linarith
    have hzn : (z : ℝ) ≤ n / (4 * exp 7 * d ^ 3) := (by exact_mod_cast hzz : (z : ℝ) ≤ z₁).trans hz₁
    have hD3 : 0 < 4 * exp 7 * d ^ 3 := mul_pos (mul_pos (by norm_num) (exp_pos 7)) (pow_pos hd0 3)
    have hzn' : 4 * exp 7 * d ^ 3 * z ≤ n := by
      rw [le_div_iff₀ hD3] at hzn; linarith
    have h4dz : 4 * d * z ≤ n := by
      have h1 : d ≤ d ^ 3 := by have := one_le_pow₀ (n := 2) hd; nlinarith
      have h2 : d ^ 3 ≤ exp 7 * d ^ 3 := by have := pow_pos hd0 3; nlinarith
      have : 4 * d ≤ 4 * exp 7 * d ^ 3 := by linarith
      have := mul_le_mul_of_nonneg_right this hz0.le
      linarith
    refine (term_gen n z i d hn hz1 hd0.le).trans ?_
    have hexp : exp (z + 4 * d * (z : ℝ) ^ 2 / n) ≤ exp (2 * z) := by
      rw [exp_le_exp]
      have : 4 * d * (z : ℝ) ^ 2 / n ≤ z := by
        rw [div_le_iff₀ hnr]
        have := mul_le_mul_of_nonneg_right h4dz hz0.le
        nlinarith
      linarith
    set x : ℝ := exp 1 * d * z / n with hx
    have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (mul_nonneg (exp_pos 1).le hd0.le) hz0.le) hnr.le
    have hD2 : 0 < 4 * exp 6 * d ^ 2 := mul_pos (mul_pos (by norm_num) (exp_pos 6)) (pow_pos hd0 2)
    have hxB : x ≤ 1 / (4 * exp 6 * d ^ 2) := by
      rw [hx, div_le_div_iff₀ hnr hD2]
      have e : exp 1 * exp 6 = exp 7 := by rw [← exp_add]; norm_num
      have : exp 1 * d * z * (4 * exp 6 * d ^ 2) = 4 * exp 7 * d ^ 3 * z := by rw [← e]; ring
      linarith
    have hpair : (exp 1 * d * (z : ℝ) ^ 2 / (n * i)) ^ i ≤ x ^ i := by
      have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      apply pow_le_pow_left₀ (div_nonneg (by positivity) (by positivity))
      rw [hx, div_le_div_iff₀ (by positivity) hnr]
      have hzi' : (z : ℝ) ≤ i := by exact_mod_cast (by omega : z ≤ i)
      have h0 : 0 ≤ exp 1 * d * z := mul_nonneg (mul_nonneg (exp_pos 1).le hd0.le) hz0.le
      have h1 : (z : ℝ) * n ≤ i * n := mul_le_mul_of_nonneg_right hzi' hnr.le
      have h2 := mul_le_mul_of_nonneg_left h1 h0
      nlinarith
    have hsplit : ((n : ℝ) / z) ^ z * x ^ i = (exp 1 * d) ^ z * x ^ (i - z) := by
      have : x ^ i = x ^ z * x ^ (i - z) := by rw [← pow_add]; congr 1; omega
      rw [this, ← mul_assoc, ← mul_pow]
      congr 2
      rw [hx]; field_simp
    have hB : 0 < 2 * exp 3 * d := mul_pos (mul_pos (by norm_num) (exp_pos 3)) hd0
    have hxi : x ^ (i - z) ≤ x * (1 / (2 * exp 3 * d)) ^ k := by
      have h1 : x ^ (i - z) = x * x ^ (i - z - 1) := by rw [← pow_succ']; congr 1; omega
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ hx0
      have hxs : x ≤ (1 / (2 * exp 3 * d)) ^ 2 := by
        refine hxB.trans (le_of_eq ?_)
        have : exp 3 ^ 2 = exp 6 := by rw [← exp_nat_mul]; norm_num
        field_simp; rw [← this]; ring
      calc x ^ (i - z - 1) ≤ ((1 / (2 * exp 3 * d)) ^ 2) ^ (i - z - 1) :=
            pow_le_pow_left₀ hx0 hxs _
        _ = (1 / (2 * exp 3 * d)) ^ (2 * (i - z - 1)) := by rw [← pow_mul]
        _ ≤ (1 / (2 * exp 3 * d)) ^ k := by
            apply pow_le_pow_of_le_one (div_nonneg zero_le_one hB.le)
            · rw [div_le_one hB]
              have : (1 : ℝ) ≤ exp 3 := one_le_exp (by norm_num)
              nlinarith
            · omega
    have hE : exp (2 * (z : ℝ)) = exp 2 ^ z := by rw [← exp_nat_mul]; ring_nf
    have hed : 0 ≤ exp 1 * d := mul_nonneg (exp_pos 1).le hd0.le
    calc exp (z + 4 * d * (z : ℝ) ^ 2 / n) * ((n : ℝ) / z) ^ z *
          (exp 1 * d * (z : ℝ) ^ 2 / (n * i)) ^ i
        ≤ exp (2 * z) * (((n : ℝ) / z) ^ z * x ^ i) := by
          rw [mul_assoc]
          exact mul_le_mul hexp (mul_le_mul_of_nonneg_left hpair (by positivity))
            (by positivity) (by positivity)
      _ = exp 2 ^ z * ((exp 1 * d) ^ z * x ^ (i - z)) := by rw [hsplit, hE]
      _ ≤ exp 2 ^ z * ((exp 1 * d) ^ z * (x * (1 / (2 * exp 3 * d)) ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hxi (pow_nonneg hed _)
      _ = exp 4 * d ^ 2 / n * ((z : ℝ) * (1 / 2) ^ k) := by
          rw [hx, hzdef]
          have e2 : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
          have e3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
          have e4 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
          rw [e2, e3, e4]
          have he : exp 1 ≠ 0 := (exp_pos 1).ne'
          have hd' : d ≠ 0 := hd0.ne'
          rw [div_pow, mul_pow, mul_pow, one_pow]
          simp only [one_div, inv_pow]
          push_cast
          field_simp
          ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have := sum_lin_half z₁
  have h0 : 0 ≤ exp 4 * d ^ 2 / n := by positivity
  calc exp 4 * d ^ 2 / n * ∑ z ∈ Icc 1 z₁, (z : ℝ) * (1 / 2) ^ (z - 1) ≤ exp 4 * d ^ 2 / n * 4 :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

/-- **Density at scale `λ`.** -/
lemma dens2_sum (n : ℕ) (d α : ℝ) (lam z₁ z₂ : ℕ) (hn : 1 ≤ n) (hd : 0 < d) (hlam : 1 ≤ lam)
    (hα : (z₂ : ℝ) ≤ α * n) (hα0 : 0 ≤ α)
    (hbase : exp (1 + 4 * d * α) * (exp 1 * d / lam) ^ lam * α ^ (lam - 1) ≤ 1 / 2) :
    ∑ z ∈ Ioc z₁ z₂, (n.choose z : ℝ) *
        (exp (4 * d * (z : ℝ) ^ 2 / n) * (d * (z : ℝ) ^ 2 / n) ^ (lam * z) /
          ((lam * z).factorial : ℝ)) ≤ (1 / 2) ^ z₁ := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlr : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  refine le_trans (sum_le_sum fun z hz => ?_) (sum_half_Ioc z₁ z₂)
  obtain ⟨hz1, hzz⟩ := mem_Ioc.1 hz
  have hz1' : 1 ≤ z := by omega
  have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz1'
  refine (term_gen n z (lam * z) d hn hz1' hd.le).trans ?_
  set x : ℝ := (z : ℝ) / n
  have hx0 : 0 < x := by positivity
  have hxα : x ≤ α := by
    rw [div_le_iff₀ hnr]; exact (by exact_mod_cast hzz : (z : ℝ) ≤ z₂).trans hα
  have e1 : exp (z + 4 * d * (z : ℝ) ^ 2 / n) = exp (1 + 4 * d * x) ^ z := by
    rw [← exp_nat_mul]; congr 1; simp only [x]; field_simp
  have e2 : ((n : ℝ) / z) ^ z * (exp 1 * d * (z : ℝ) ^ 2 / (n * ((lam * z : ℕ) : ℝ))) ^ (lam * z) =
      ((exp 1 * d / lam) ^ lam * x ^ (lam - 1)) ^ z := by
    rw [pow_mul, ← mul_pow]
    congr 1
    have hl : lam = (lam - 1) + 1 := by omega
    have hxne : x ≠ 0 := hx0.ne'
    have : exp 1 * d * (z : ℝ) ^ 2 / (n * ((lam * z : ℕ) : ℝ)) = exp 1 * d / lam * x := by
      simp only [x]; push_cast; field_simp
    rw [this, mul_pow]
    conv_lhs => rw [hl, pow_succ x]
    have hnz : (n : ℝ) / z = 1 / x := by simp only [x]; field_simp
    rw [hnz, ← hl]
    field_simp
  rw [mul_assoc, e2, e1, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ hbase
  have h1 : exp (1 + 4 * d * x) ≤ exp (1 + 4 * d * α) := by
    rw [exp_le_exp]; nlinarith
  have h2 : x ^ (lam - 1) ≤ α ^ (lam - 1) := pow_le_pow_left₀ hx0.le hxα _
  calc exp (1 + 4 * d * x) * ((exp 1 * d / lam) ^ lam * x ^ (lam - 1))
      ≤ exp (1 + 4 * d * α) * ((exp 1 * d / lam) ^ lam * α ^ (lam - 1)) := by gcongr
    _ = _ := by ring

/-- **Small dense sets in expectation.** -/
lemma cyc_sum (n K₀ : ℕ) (d : ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hK : 4 * d * K₀ ≤ n) :
    ∑ z ∈ Icc 1 K₀, (n.choose z : ℝ) *
        (exp (4 * d * (z : ℝ) ^ 2 / n) * (d * (z : ℝ) ^ 2 / n) ^ z / (z.factorial : ℝ)) ≤
      K₀ * (exp 3 * d) ^ K₀ := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ z ∈ Icc 1 K₀, (n.choose z : ℝ) *
      (exp (4 * d * (z : ℝ) ^ 2 / n) * (d * (z : ℝ) ^ 2 / n) ^ z / (z.factorial : ℝ)) ≤
      (exp 3 * d) ^ K₀ := by
    intro z hz
    obtain ⟨hz1, hzK⟩ := mem_Icc.1 hz
    have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    have hzK' : (z : ℝ) ≤ K₀ := by exact_mod_cast hzK
    refine (term_gen n z z d hn hz1 (by linarith)).trans ?_
    have hz0 : (0 : ℝ) < z := by linarith
    have e : exp (z + 4 * d * (z : ℝ) ^ 2 / n) * ((n : ℝ) / z) ^ z *
        (exp 1 * d * (z : ℝ) ^ 2 / (n * z)) ^ z = (exp (1 + 4 * d * z / n) * (exp 1 * d)) ^ z := by
      have ea : exp (z + 4 * d * (z : ℝ) ^ 2 / n) = exp (1 + 4 * d * z / n) ^ z := by
        rw [← exp_nat_mul]; congr 1; field_simp
      have eb : ((n : ℝ) / z) ^ z * (exp 1 * d * (z : ℝ) ^ 2 / (n * z)) ^ z = (exp 1 * d) ^ z := by
        rw [← mul_pow]; congr 1; field_simp
      rw [mul_assoc, ea, eb]; ring
    rw [e]
    have h1 : exp (1 + 4 * d * z / n) * (exp 1 * d) ≤ exp 3 * d := by
      have : 4 * d * z / n ≤ 1 := by
        rw [div_le_one hnr]; nlinarith
      have h2 : exp (1 + 4 * d * z / n) ≤ exp 2 := by rw [exp_le_exp]; linarith
      have e3 : exp 2 * exp 1 = exp 3 := by rw [← exp_add]; norm_num
      have hed : 0 ≤ exp 1 * d := mul_nonneg (exp_pos 1).le (by linarith)
      calc exp (1 + 4 * d * z / n) * (exp 1 * d) ≤ exp 2 * (exp 1 * d) :=
            mul_le_mul_of_nonneg_right h2 hed
        _ = exp 3 * d := by rw [← e3]; ring
    have h3d : 1 ≤ exp 3 * d := by
      have : (1 : ℝ) ≤ exp 3 := one_le_exp (by norm_num)
      nlinarith
    calc (exp (1 + 4 * d * z / n) * (exp 1 * d)) ^ z ≤ (exp 3 * d) ^ z :=
          pow_le_pow_left₀ (by positivity) h1 z
      _ ≤ (exp 3 * d) ^ K₀ := pow_le_pow_right₀ h3d hzK
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp

end RandRegSparse.N4a

-- ===== Asym4a =====

namespace RandRegSparse.A4a

open Finset Real Filter Topology

/-- `1/w ≤ e (d+1)` for `w = t (1-t)^d`, `t = 1/(d+1)`. -/
lemma inv_w (d : ℕ) (hd : 1 ≤ d) :
    2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d) ≤ 2 * exp 1 * (d + 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (1 - 1 / (d + 1 : ℝ)) = d / (d + 1) := by field_simp; ring
  have h2 : ((d + 1 : ℝ) / d) ^ d ≤ exp 1 := by
    have : (d + 1 : ℝ) / d = 1 / d + 1 := by field_simp; ring
    rw [this]
    calc (1 / (d : ℝ) + 1) ^ d ≤ exp (1 / d) ^ d :=
          pow_le_pow_left₀ (by positivity) (add_one_le_exp _) d
      _ = exp 1 := by rw [← exp_nat_mul]; congr 1; field_simp
  have h3 : exp (-1) ≤ ((d : ℝ) / (d + 1)) ^ d := by
    have : ((d : ℝ) / (d + 1)) ^ d = 1 / ((d + 1 : ℝ) / d) ^ d := by
      rw [div_pow, div_pow, one_div_div]
    rw [this, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h2
  rw [h1]
  have hw : 1 / (d + 1 : ℝ) * exp (-1) ≤ 1 / (d + 1 : ℝ) * ((d : ℝ) / (d + 1)) ^ d :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have hpos : 0 < 1 / (d + 1 : ℝ) * exp (-1) := by positivity
  calc 2 / (1 / (d + 1 : ℝ) * ((d : ℝ) / (d + 1)) ^ d) ≤ 2 / (1 / (d + 1 : ℝ) * exp (-1)) :=
        div_le_div_of_nonneg_left (by norm_num) hpos hw
    _ = 2 * exp 1 * (d + 1) := by
        rw [exp_neg]; field_simp

/-- The expansion parameter `β`. -/
noncomputable def betaP (q : ℝ) (d : ℕ) : ℕ :=
  ⌈log (8 * exp 2 * ((d : ℝ) + 1) ^ 2) / log (1 / q)⌉₊ + 1

lemma hb2_ok (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) (hd : 1 ≤ d) :
    (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * q ^ (betaP q d - 1) ≤ 1 / 2 := by
  set L := log (1 / q)
  have hL : 0 < L := log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  set X := 8 * exp 2 * ((d : ℝ) + 1) ^ 2
  have hX : 0 < X := by positivity
  have hb : betaP q d - 1 = ⌈log X / L⌉₊ := by simp [betaP, X, L]
  rw [hb]
  have hqpow : q ^ ⌈log X / L⌉₊ ≤ 1 / X := by
    have e : q ^ ⌈log X / L⌉₊ = exp (-(⌈log X / L⌉₊ * L)) := by
      rw [← exp_log (pow_pos hq0 _), log_pow]
      congr 1
      simp only [L, one_div, log_inv]
      ring
    rw [e, show 1 / X = exp (-(log X)) by rw [exp_neg, exp_log hX, one_div]]
    rw [exp_le_exp, neg_le_neg_iff]
    have := Nat.le_ceil (log X / L)
    rw [div_le_iff₀ hL] at this
    linarith
  have hw := inv_w d hd
  have hw0 : 0 ≤ 2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d) := by
    apply div_nonneg (by norm_num)
    apply mul_nonneg (by positivity)
    apply pow_nonneg
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  calc (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * q ^ ⌈log X / L⌉₊
      ≤ (2 * exp 1 * (d + 1)) ^ 2 * (1 / X) :=
        mul_le_mul (pow_le_pow_left₀ hw0 hw 2) hqpow (by positivity) (by positivity)
    _ = 1 / 2 := by
        simp only [X]
        have : exp 1 ^ 2 = exp 2 := by rw [← exp_nat_mul]; norm_num
        field_simp; rw [← this]; ring

/-- Upper bound for `β + 1`. -/
lemma beta_le (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) (hd : 1 ≤ d) :
    ((betaP q d + 1 : ℕ) : ℝ) ≤ (7 + 2 * log d) / log (1 / q) + 3 := by
  set L := log (1 / q)
  have hL : 0 < L := log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogX : log (8 * exp 2 * ((d : ℝ) + 1) ^ 2) ≤ 7 + 2 * log d := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_exp, log_pow]
    have h8 : log 8 ≤ 3 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have := add_one_le_exp (3 : ℝ)
      have h : (2.7 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num)
        (by have := exp_one_gt_d9; linarith) 3
      rw [← exp_nat_mul] at h; norm_num at h; linarith
    have hd1 : log ((d : ℝ) + 1) ≤ 1 + log d := by
      have : (d : ℝ) + 1 ≤ 2 * d := by linarith
      calc log ((d : ℝ) + 1) ≤ log (2 * d) := log_le_log (by positivity) this
        _ = log 2 + log d := log_mul (by norm_num) (by positivity)
        _ ≤ 1 + log d := by
            have : log 2 ≤ 1 := by
              rw [log_le_iff_le_exp (by norm_num)]
              have := exp_one_gt_d9; linarith
            linarith
    push_cast; linarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ log (8 * exp 2 * ((d : ℝ) + 1) ^ 2) / L by
    apply div_nonneg _ hL.le
    apply log_nonneg
    have : (1 : ℝ) ≤ exp 2 := one_le_exp (by norm_num)
    have : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith)
  have : log (8 * exp 2 * ((d : ℝ) + 1) ^ 2) / L ≤ (7 + 2 * log d) / L :=
    div_le_div_of_nonneg_right hlogX hL.le
  simp only [betaP]
  push_cast
  linarith

/-- `log d ≤ L (β+1)/2`. -/
lemma log_le_beta (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) (hd : 1 ≤ d) :
    log d ≤ log (1 / q) * ((betaP q d + 1 : ℕ) : ℝ) / 2 := by
  set L := log (1 / q)
  have hL : 0 < L := log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 2 * log d ≤ log (8 * exp 2 * ((d : ℝ) + 1) ^ 2) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_exp, log_pow]
    have : log d ≤ log ((d : ℝ) + 1) := log_le_log (by positivity) (by linarith)
    have : 0 ≤ log 8 := log_nonneg (by norm_num)
    push_cast; linarith
  have h2 := Nat.le_ceil (log (8 * exp 2 * ((d : ℝ) + 1) ^ 2) / L)
  rw [div_le_iff₀ hL] at h2
  simp only [betaP]
  push_cast
  nlinarith

/-- **The base inequality for the second density scale.** -/
lemma base_ok (d b : ℕ) (L : ℝ) (hL : 0 < L) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hℓ : log d ≤ L * b / 2)
    (hK : 200 * (1 + L) * (b : ℝ) ^ 4 ≤ d) :
    exp (1 + 4 * d * (17 * b * log d / d)) * (exp 1 * d / ((d / b : ℕ) : ℝ)) ^ (d / b) *
      (17 * b * log d / d) ^ (d / b - 1) ≤ 1 / 2 := by
  set u := d / b with hu
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  set ℓ := log d
  have hℓ0 : 0 ≤ ℓ := log_nonneg hdr
  have hb2 : (b : ℝ) ≤ b ^ 2 := by nlinarith
  have hb3 : (b : ℝ) ^ 2 ≤ b ^ 3 := by nlinarith
  have hb4 : (b : ℝ) ^ 3 ≤ b ^ 4 := by nlinarith
  -- `u ≥ d/(2b)`
  have hub : (d : ℝ) < (u + 1) * b := by
    have : d < (d / b + 1) * b := by
      have := Nat.lt_div_mul_add (a := d) (show 0 < b by omega)
      nlinarith [Nat.div_add_mod d b, Nat.mod_lt d (show 0 < b by omega)]
    exact_mod_cast this
  have hdb : 2 * (b : ℝ) ≤ d / b := by
    rw [le_div_iff₀ hb0]; nlinarith
  have hu2 : (d : ℝ) / (2 * b) ≤ u := by
    rw [div_le_iff₀ (by positivity)]
    have : (d : ℝ) / b < u + 1 := by rw [div_lt_iff₀ hb0]; linarith
    have : (1 : ℝ) ≤ d / (2 * b) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have e : (d : ℝ) / b = 2 * (d / (2 * b)) := by field_simp
    nlinarith
  have hu0 : (0 : ℝ) < u := by
    have : (1 : ℝ) ≤ d / (2 * b) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hu1 : 1 ≤ u := by exact_mod_cast hu0
  set α := 17 * b * ℓ / d
  have hα0 : 0 ≤ α := by positivity
  -- `e d / u ≤ 2 e b`
  have hA : exp 1 * d / u ≤ 2 * exp 1 * b := by
    rw [div_le_iff₀ hu0]
    have : (d : ℝ) ≤ 2 * b * u := by rw [div_le_iff₀ (by positivity)] at hu2; linarith
    nlinarith [exp_pos 1]
  -- `e d α / u ≤ exp(-1)`
  have hy : exp 1 * d / u * α ≤ exp (-1) := by
    have h1 : exp 1 * d / u * α ≤ 2 * exp 1 * b * α := mul_le_mul_of_nonneg_right hA hα0
    have h2 : 2 * exp 1 * b * α ≤ 17 * exp 1 * L * b ^ 3 / d := by
      simp only [α]
      have e : 2 * exp 1 * b * (17 * b * ℓ / d) = (34 * exp 1 * b ^ 2 * ℓ) / d := by ring
      rw [e, div_le_div_iff_of_pos_right hd0]
      have : 34 * exp 1 * (b : ℝ) ^ 2 * ℓ ≤ 34 * exp 1 * b ^ 2 * (L * b / 2) :=
        mul_le_mul_of_nonneg_left hℓ (by positivity)
      linarith
    have h3 : 17 * exp 1 * L * b ^ 3 / d ≤ exp (-1) := by
      rw [div_le_iff₀ hd0, exp_neg]
      have he : exp 1 ≤ 3 := by have := exp_one_lt_d9; linarith
      have he1 : 0 < exp 1 := exp_pos 1
      rw [← div_eq_inv_mul, le_div_iff₀ he1]
      have : 17 * exp 1 * L * (b : ℝ) ^ 3 * exp 1 ≤ 17 * 9 * L * b ^ 4 := by
        have : exp 1 * exp 1 ≤ 9 := by nlinarith
        have hL3 : 0 ≤ 17 * L * (b : ℝ) ^ 3 := by positivity
        calc 17 * exp 1 * L * (b : ℝ) ^ 3 * exp 1 = 17 * L * b ^ 3 * (exp 1 * exp 1) := by ring
          _ ≤ 17 * L * b ^ 3 * 9 := mul_le_mul_of_nonneg_left this hL3
          _ ≤ 17 * 9 * L * b ^ 4 := by nlinarith
      nlinarith
    linarith
  -- assemble
  have hsplit : (exp 1 * d / u) ^ u * α ^ (u - 1) = (exp 1 * d / u) * (exp 1 * d / u * α) ^ (u - 1) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ']
    congr 2; omega
  have hpow : (exp 1 * d / u * α) ^ (u - 1) ≤ exp (-1) ^ (u - 1) :=
    pow_le_pow_left₀ (by positivity) hy _
  have hexp1 : exp (1 + 4 * d * α) ≤ exp (1 + 34 * L * b ^ 2) := by
    rw [exp_le_exp]
    have : 4 * d * α = 68 * b * ℓ := by simp only [α]; field_simp; ring
    rw [this]; nlinarith
  have hE : exp (-1) ^ (u - 1) = exp (-((u : ℝ) - 1)) := by
    rw [← exp_nat_mul]; congr 1; push_cast [Nat.cast_sub hu1]; ring
  calc exp (1 + 4 * d * α) * (exp 1 * d / u) ^ u * α ^ (u - 1)
      = exp (1 + 4 * d * α) * ((exp 1 * d / u) * (exp 1 * d / u * α) ^ (u - 1)) := by
        rw [mul_assoc, hsplit]
    _ ≤ exp (1 + 34 * L * b ^ 2) * ((2 * exp 1 * b) * exp (-((u : ℝ) - 1))) := by
        rw [← hE]
        apply mul_le_mul hexp1 (mul_le_mul hA hpow (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = 2 * exp 1 * b * exp (2 + 34 * L * b ^ 2 - u) := by
        rw [mul_comm, mul_assoc, ← exp_add]; ring_nf
    _ ≤ 1 / 2 := by
        have h1 : 4 * exp 1 * b ≤ exp (4 * exp 1 * b) := by
          have := add_one_le_exp (4 * exp 1 * b); linarith
        have h2 : 4 * exp 1 * b + (2 + 34 * L * b ^ 2 - u) ≤ 0 := by
          have he : exp 1 ≤ 3 := by have := exp_one_lt_d9; linarith
          have hu3 : 100 * (1 + L) * (b : ℝ) ^ 3 ≤ u := by
            refine le_trans ?_ hu2
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          nlinarith
        have : 4 * exp 1 * b * exp (2 + 34 * L * b ^ 2 - u) ≤ 1 := by
          calc 4 * exp 1 * b * exp (2 + 34 * L * b ^ 2 - u)
              ≤ exp (4 * exp 1 * b) * exp (2 + 34 * L * b ^ 2 - u) :=
                mul_le_mul_of_nonneg_right h1 (exp_pos _).le
            _ = exp (4 * exp 1 * b + (2 + 34 * L * b ^ 2 - u)) := by rw [← exp_add]
            _ ≤ exp 0 := exp_le_exp.2 h2
            _ = 1 := exp_zero
        linarith

/-- Eventually in `d`: the polynomial-times-geometric condition. -/
lemma ev_D1 (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ᶠ d : ℕ in atTop, 15 ≤ d ∧ 32 * exp 3 * ((d : ℝ) + 1) ^ 3 * r ^ (d - 15) ≤ 1 := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (by rw [abs_of_pos hr0]; exact hr1)
  have hpos : 0 < r ^ 15 / (256 * exp 3) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hpos), eventually_ge_atTop 15] with d h1 h2
  refine ⟨h2, ?_⟩
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h3 : ((d : ℝ) + 1) ^ 3 ≤ 8 * (d : ℝ) ^ 3 := by
    have : (d : ℝ) + 1 ≤ 2 * d := by linarith
    calc ((d : ℝ) + 1) ^ 3 ≤ (2 * d) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * (d : ℝ) ^ 3 := by ring
  have h4 : r ^ (d - 15) = r ^ d / r ^ 15 := by
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  rw [h4]
  have h5 : (d : ℝ) ^ 3 * r ^ d ≤ r ^ 15 / (256 * exp 3) := h1.le
  rw [le_div_iff₀ (by positivity)] at h5
  rw [mul_div_assoc', div_le_one (by positivity)]
  have : 0 ≤ r ^ d := by positivity
  calc 32 * exp 3 * ((d : ℝ) + 1) ^ 3 * r ^ d ≤ 32 * exp 3 * (8 * (d : ℝ) ^ 3) * r ^ d := by
        gcongr
    _ = (d : ℝ) ^ 3 * r ^ d * (256 * exp 3) := by ring
    _ ≤ r ^ 15 := h5

/-- Eventually in `d`: `K₂ (β+1)^4 ≤ d` for the logarithmic bound on `β+1`. -/
lemma ev_D2 (L : ℝ) (hL : 0 < L) :
    ∀ᶠ d : ℕ in atTop, 200 * (1 + L) * ((7 + 2 * log d) / L + 3) ^ 4 ≤ d := by
  set A : ℝ := 9 / L + 3
  have hA : 0 < A := by positivity
  set c : ℝ := 1 / (200 * (1 + L) * A ^ 4)
  have hc : 0 < c := by positivity
  have h := (isLittleO_pow_log_id_atTop (n := 4)).bound hc
  have h' : ∀ᶠ x : ℝ in atTop, log x ^ 4 ≤ c * x ∧ 1 ≤ log x := by
    filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1]
      with x h1 h2 h3
    refine ⟨?_, h2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by simp; linarith)] at h1
    simpa using h1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h'] with d ⟨h1, h2⟩
  have hb : (7 + 2 * log d) / L + 3 ≤ A * log d := by
    simp only [A]
    rw [add_mul, div_mul_eq_mul_div]
    have : (7 + 2 * log d) / L ≤ 9 * log d / L := by
      apply div_le_div_of_nonneg_right _ hL.le; linarith
    linarith
  have hb0 : 0 ≤ (7 + 2 * log d) / L + 3 := by
    have : 0 ≤ (7 + 2 * log d) / L := div_nonneg (by linarith) hL.le
    linarith
  calc 200 * (1 + L) * ((7 + 2 * log d) / L + 3) ^ 4 ≤ 200 * (1 + L) * (A * log d) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb 4) (by positivity)
    _ = 200 * (1 + L) * A ^ 4 * log d ^ 4 := by ring
    _ ≤ 200 * (1 + L) * A ^ 4 * (c * d) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = d := by simp only [c]; field_simp

end RandRegSparse.A4a

-- ===== Main4a =====

namespace RandRegSparse.T4a

open Finset Real Filter RandRegSparse.T43 RandRegSparse.SP RandRegSparse.N4a RandRegSparse.A4a
open scoped Classical

variable {n d : ℕ}

lemma half_pow_le (m : ℕ) (x : ℝ) (hx : 0 < x) (hm : 1 / x ≤ m) : (1 / 2 : ℝ) ^ m ≤ x := by
  have h2 : (m : ℝ) + 1 ≤ 2 ^ m := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast this
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hx] at hm
  linarith [mul_le_mul_of_nonneg_left h2 hx.le]

/-- On the good event the loss is at most `ε n`. -/
lemma good_bound (M : AFIsingKS.Matching n d) (p r ε : ℝ) (K z₁ z₂ lam β K₀ : ℕ)
    (hcut : ¬ CutE M K)
    (hden1 : ∀ Z : Finset (Fin n), Z.card ≤ z₁ → cmEdgeCount M Z Z ≤ 3 * Z.card + 1)
    (hden2 : ∀ Z : Finset (Fin n), z₁ < Z.card → Z.card ≤ z₂ → cmEdgeCount M Z Z < 2 * lam * Z.card)
    (hz : (β + 1) * (2 * K) ≤ z₂) (hlam : lam * (β + 1) ≤ d) (hβd : 3 * (β + 1) ≤ 2 * d)
    (hβ : 1 ≤ β) (hd : 3 ≤ d) (hK₀ : 2 ≤ K₀)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : 1 - p = r ^ 3)
    (hb1 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * r ^ (2 * d - 6) ≤ 1)
    (hb2 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * (1 - p) ^ (β - 1) ≤ 1 / 2)
    (hcyc : (cyc' M K₀ : ℝ) ≤ (1 - p) ^ (d + 1) / 20 * n)
    (hC : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 3 * r ^ (4 * d - 12) ≤
      (1 - p) ^ (d + 1) / 4)
    (hD : (1 / 2 : ℝ) ^ (z₁ / (d + 1)) ≤ (1 - p) ^ (d + 1) / 4)
    (hK₀r : 4 / (1 - p) ^ (d + 1) ≤ K₀) (hqd : (1 - p) ^ d ≤ ε) (hp1' : p < 1) :
    SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ ε * n := by
  have h := L_bound M p r K z₁ z₂ lam β K₀ hcut hden1 hden2 hz hlam hβd hβ hd hK₀ hp0 hp1 hr0 hr1
    hq hb1 hb2
  set Q := (1 - p) ^ (d + 1)
  have hq0 : 0 < 1 - p := by linarith
  have hQ0 : 0 < Q := pow_pos hq0 _
  have hQ : Q = (1 - p) ^ d * (1 - p) := pow_succ _ _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK₀0 : (0 : ℝ) < K₀ := by exact_mod_cast (by omega : 0 < K₀)
  have hnK : (((n / K₀ : ℕ) : ℝ)) ≤ n * Q / 4 := by
    refine (Nat.cast_div_le).trans ?_
    rw [div_le_iff₀ hK₀0]
    rw [div_le_iff₀ hQ0] at hK₀r
    linarith [mul_le_mul_of_nonneg_left hK₀r hn0]
  have hCD : (n : ℝ) * ((2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 3 * r ^ (4 * d - 12) +
      (1 / 2) ^ (z₁ / (d + 1))) ≤ n * (Q / 2) := by
    apply mul_le_mul_of_nonneg_left _ hn0; linarith
  have hqε : (n : ℝ) * (1 - p) ^ d ≤ n * ε := mul_le_mul_of_nonneg_left hqd hn0
  have : (n : ℝ) * (p * (1 - p) ^ d) + 5 * (cyc' M K₀ : ℝ) + n * (Q / 2) + n * Q / 4 ≤
      n * (1 - p) ^ d := by
    have : 5 * (cyc' M K₀ : ℝ) ≤ 5 * (Q / 20 * n) := by linarith
    have e : (n : ℝ) * (p * (1 - p) ^ d) + 5 * (Q / 20 * n) + n * (Q / 2) + n * Q / 4 =
        n * (1 - p) ^ d := by rw [hQ]; ring
    linarith
  linarith


set_option maxHeartbeats 1000000 in
/-- The `n → ∞` part: for a fixed admissible `d`. -/
theorem n_part (p r ε θ : ℝ) (d β lam : ℕ) (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hr3 : 1 - p = r ^ 3) (h15 : 15 ≤ d) (hlog1 : 1 ≤ log d) (hexp2 : exp 2 ≤ d)
    (hβ1 : 1 ≤ β) (hb3d : 3 * (β + 1) ≤ 2 * d) (hlamb : lam * (β + 1) ≤ d) (hlam1 : 1 ≤ lam)
    (hbase : exp (1 + 4 * d * (17 * ((β + 1 : ℕ) : ℝ) * log d / d)) * (exp 1 * d / lam) ^ lam *
      (17 * ((β + 1 : ℕ) : ℝ) * log d / d) ^ (lam - 1) ≤ 1 / 2)
    (h16 : 16 * log d ≤ d) (h68 : 68 * ((β + 1 : ℕ) : ℝ) * log d ≤ d)
    (hb1 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * r ^ (2 * d - 6) ≤ 1)
    (hb2 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * (1 - p) ^ (β - 1) ≤ 1 / 2)
    (hC : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 3 * r ^ (4 * d - 12) ≤
      (1 - p) ^ (d + 1) / 4)
    (hεq : (1 - p) ^ d ≤ ε) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) →
        1 - θ ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ ε * n) := by
  have hq0 : 0 < 1 - p := by linarith
  have hdr : (15 : ℝ) ≤ d := by exact_mod_cast h15
  have hd0r : (0 : ℝ) < d := by linarith
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (1 - p) ^ (d + 1) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQdef]; exact pow_pos hq0 _
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℕ, K₀ = ⌈4 / Q⌉₊ + 2 := ⟨_, rfl⟩
  have hK₀2 : 2 ≤ K₀ := by omega
  have hK₀r : 4 / Q ≤ K₀ := by
    have h1 : 4 / Q ≤ (⌈4 / Q⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / Q⌉₊ : ℝ) ≤ K₀ := by exact_mod_cast (by omega : ⌈4 / Q⌉₊ ≤ K₀)
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = Q / 20 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  obtain ⟨B₀, hB₀def⟩ : ∃ B₀ : ℝ, B₀ = K₀ * (exp 3 * d) ^ K₀ := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B₀ := by rw [hB₀def]; positivity
  obtain ⟨c7, hc7def⟩ : ∃ c7 : ℝ, c7 = 4 * exp 7 * (d : ℝ) ^ 3 := ⟨_, rfl⟩
  have hc7 : 0 < c7 := by rw [hc7def]; positivity
  have hc7ge : 4 ≤ c7 := by
    have h1 : (1 : ℝ) ≤ exp 7 := one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have := one_le_mul_of_one_le_of_one_le h1 h2
    rw [hc7def]; linarith
  set b : ℕ := β + 1 with hbdef
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hev : ∀ᶠ n : ℕ in atTop,
      (2 * d + 4 * K₀ * d + 2 : ℝ) ≤ n ∧ 16 * exp 4 * (d : ℝ) ^ 2 / θ ≤ n ∧
      c7 * (4 / θ + 1) ≤ n ∧ c7 * ((d + 1) * (4 / Q + 1) + 1) ≤ n ∧
      4 * B₀ / (δ * θ) ≤ n ∧ max 1 (log (4 / θ)) ≤ log n := by
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [ht.eventually_ge_atTop (2 * d + 4 * K₀ * d + 2 : ℝ),
      ht.eventually_ge_atTop (16 * exp 4 * (d : ℝ) ^ 2 / θ),
      ht.eventually_ge_atTop (c7 * (4 / θ + 1)),
      ht.eventually_ge_atTop (c7 * ((d + 1) * (4 / Q + 1) + 1)),
      ht.eventually_ge_atTop (4 * B₀ / (δ * θ)),
      (tendsto_log_atTop.comp ht).eventually_ge_atTop (max 1 (log (4 / θ)))]
      with n h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn hevn => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hN n hn
  have hKd0 : (0 : ℝ) ≤ 4 * K₀ * d := by positivity
  have hnr : (2 : ℝ) ≤ n := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hdn : (d : ℝ) ≤ n := by linarith
  have h2dn : 2 * (d : ℝ) ≤ n := by linarith
  -- parameters depending on `n`
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌈8 * n * log d / d⌉₊ := ⟨_, rfl⟩
  obtain ⟨z₁, hz₁def⟩ : ∃ z₁ : ℕ, z₁ = ⌊(n : ℝ) / c7⌋₊ := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂def⟩ : ∃ z₂ : ℕ, z₂ = b * (2 * K) := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = 17 * b * log d / d := ⟨_, rfl⟩
  have hKge : 8 * n * log d / d ≤ K := by rw [hKdef]; exact Nat.le_ceil _
  have hKle : (K : ℝ) ≤ 8 * n * log d / d + 1 := by
    rw [hKdef]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have h8 : 8 * (n : ℝ) * log d / d ≤ n / 2 := by
    rw [div_le_iff₀ hd0r]
    have := mul_le_mul_of_nonneg_left h16 hn0.le
    linarith
  have hKn : K ≤ n := by
    have : (K : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hz₂α : (z₂ : ℝ) ≤ α * n := by
    have e : (z₂ : ℝ) = 2 * b * K := by rw [hz₂def]; push_cast; ring
    rw [e]
    have h2b : 2 * (b : ℝ) * K ≤ 2 * b * (8 * n * log d / d + 1) :=
      mul_le_mul_of_nonneg_left hKle (by positivity)
    have hnl : 2 * (d : ℝ) ≤ n * log d := by
      have := mul_le_mul_of_nonneg_left hlog1 hn0.le
      linarith
    have h2 : 2 * (b : ℝ) ≤ b * n * log d / d := by
      rw [le_div_iff₀ hd0r]
      have := mul_le_mul_of_nonneg_left hnl hb0
      linarith
    have e2 : α * n = 16 * b * n * log d / d + b * n * log d / d := by
      rw [hαdef]; ring
    have e3 : 2 * (b : ℝ) * (8 * n * log d / d + 1) = 16 * b * n * log d / d + 2 * b := by ring
    linarith
  have h4α : 4 * α ≤ 1 := by
    rw [hαdef, show 4 * (17 * (b : ℝ) * log d / d) = (68 * b * log d) / d by ring,
      div_le_one hd0r]
    exact h68
  have hz₂n : 4 * z₂ ≤ n := by
    have h1 : 4 * (z₂ : ℝ) ≤ 4 * α * n := by linarith
    have h2 : 4 * α * n ≤ 1 * n := mul_le_mul_of_nonneg_right h4α hn0.le
    have : (4 * z₂ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hz₁r : (z₁ : ℝ) ≤ n / c7 := by rw [hz₁def]; exact Nat.floor_le (by positivity)
  have hz₁ge : (n : ℝ) / c7 - 1 ≤ z₁ := by
    have := Nat.lt_floor_add_one ((n : ℝ) / c7); rw [hz₁def]; linarith
  have hD : (1 / 2 : ℝ) ^ (z₁ / (d + 1)) ≤ (1 - p) ^ (d + 1) / 4 := by
    rw [← hQdef]
    apply half_pow_le _ _ (by positivity)
    have h1 : (z₁ : ℝ) ≥ (d + 1) * (4 / Q + 1) := by
      have : (n : ℝ) / c7 ≥ (d + 1) * (4 / Q + 1) + 1 := by
        rw [ge_iff_le, le_div_iff₀ hc7]; linarith
      linarith
    have hd1' : (0 : ℝ) < d + 1 := by positivity
    have h3 : (z₁ : ℝ) < (((z₁ / (d + 1) : ℕ) : ℝ) + 1) * (d + 1) := by
      have : z₁ < (z₁ / (d + 1) + 1) * (d + 1) := by
        have := Nat.lt_div_mul_add (a := z₁) (show 0 < d + 1 by omega)
        rw [add_mul, one_mul]; exact this
      exact_mod_cast this
    rw [one_div_div]
    by_contra hc
    push_neg at hc
    have : (((z₁ / (d + 1) : ℕ) : ℝ) + 1) * (d + 1) < (4 / Q + 1) * (d + 1) :=
      mul_lt_mul_of_pos_right (by linarith) hd1'
    linarith
  -- the good event
  set good : AFIsingKS.Matching n d → Prop := fun M =>
    ¬ CutE M K ∧ (∀ Z : Finset (Fin n), Z.card ≤ z₁ → cmEdgeCount M Z Z ≤ 3 * Z.card + 1) ∧
      (∀ Z : Finset (Fin n), z₁ < Z.card → Z.card ≤ z₂ → cmEdgeCount M Z Z < 2 * lam * Z.card) ∧
      (cyc' M K₀ : ℝ) ≤ δ * n with hgood
  have hgoodL : ∀ M, good M →
      SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ ε * n := by
    rintro M ⟨g1, g2, g3, g4⟩
    have g4' : (cyc' M K₀ : ℝ) ≤ (1 - p) ^ (d + 1) / 20 * n := by
      rw [← hQdef, ← hδdef]; exact g4
    have hK₀r' : 4 / (1 - p) ^ (d + 1) ≤ K₀ := by rw [← hQdef]; exact hK₀r
    exact good_bound M p r ε K z₁ z₂ lam β K₀ g1 g2 g3 (by rw [hz₂def])
      hlamb hb3d hβ1 hd3 hK₀2 hp0.le hp1.le hr0.le hr1.le hr3
      hb1 hb2 g4' hC hD hK₀r' hεq hp1
  -- probabilities
  have hcut : AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => CutE M K) ≤ θ / 4 := by
    refine (RandRegSparse.cm_no_big_cut (n := n) (d := d) (K := K) hexp2 hdn hKge hKn).trans ?_
    have h1 : 1 ≤ log n := (le_max_left _ _).trans c6
    have h2 : log (4 / θ) ≤ log n := (le_max_right _ _).trans c6
    have h3 : log n ≤ log n ^ 2 := by
      calc log n = log n * 1 := by ring
        _ ≤ log n * log n := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = log n ^ 2 := by ring
    have hl : log (4 / θ) ≤ 16 * log n ^ 2 := by linarith
    calc exp (-(16 * log n ^ 2)) ≤ exp (-(log (4 / θ))) := exp_le_exp.2 (by linarith)
      _ = θ / 4 := by rw [exp_neg, exp_log (by positivity), inv_div]
  have hd1p : AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
      ∃ Z : Finset (Fin n), Z.card ∈ Icc 1 z₁ ∧ 2 * ((3 * Z.card + 2) / 2) ≤ cmEdgeCount M Z Z) ≤
      θ / 4 := by
    have hz₁' : (z₁ : ℝ) ≤ n / (4 * exp 7 * (d : ℝ) ^ 3) := by rw [← hc7def]; exact hz₁r
    refine (dens_union (Icc 1 z₁) (fun z => (3 * z + 2) / 2) hd1 hn1 ?_).trans ?_
    · intro z hz
      have hz' : (z : ℝ) ≤ n / c7 :=
        (by exact_mod_cast (mem_Icc.1 hz).2 : (z : ℝ) ≤ z₁).trans hz₁r
      have : (n : ℝ) / c7 ≤ n / 4 := div_le_div_of_nonneg_left hn0.le (by norm_num) hc7ge
      have : (4 * z : ℝ) ≤ n := by linarith
      exact_mod_cast this
    refine (dens1_sum n d hn1 (by linarith) z₁ hz₁').trans ?_
    rw [div_le_iff₀ hn0]
    rw [div_le_iff₀ hθ] at c2
    linarith
  have hd2p : AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
      ∃ Z : Finset (Fin n), Z.card ∈ Ioc z₁ z₂ ∧ 2 * (lam * Z.card) ≤ cmEdgeCount M Z Z) ≤
      θ / 4 := by
    refine (dens_union (Ioc z₁ z₂) (fun z => lam * z) hd1 hn1 ?_).trans ?_
    · intro z hz; have := (mem_Ioc.1 hz).2; omega
    have hbase' : exp (1 + 4 * d * α) * (exp 1 * d / lam) ^ lam * α ^ (lam - 1) ≤ 1 / 2 := by
      rw [hαdef]; exact hbase
    have hα0 : 0 ≤ α := by rw [hαdef]; positivity
    refine (dens2_sum n d α lam z₁ z₂ hn1 hd0r hlam1 hz₂α hα0 hbase').trans ?_
    apply half_pow_le _ _ (by positivity)
    have : (n : ℝ) / c7 ≥ 4 / θ + 1 := by rw [ge_iff_le, le_div_iff₀ hc7]; linarith
    rw [one_div_div]; linarith
  have hcycp : AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => δ * n < (cyc' M K₀ : ℝ)) ≤
      θ / 4 := by
    refine (markov _ (fun M => Nat.cast_nonneg _) (δ * n) (by positivity)).trans ?_
    have hK1 : (4 : ℝ) * K₀ ≤ 4 * K₀ * d := by
      have h1 : (1 : ℝ) ≤ d := by linarith
      have h2 : (0 : ℝ) ≤ 4 * K₀ := by positivity
      calc (4 : ℝ) * K₀ = 4 * K₀ * 1 := by ring
        _ ≤ 4 * K₀ * d := mul_le_mul_of_nonneg_left h1 h2
    have h4K : 4 * K₀ ≤ n := by
      have : (4 * K₀ : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have h4dK : 4 * (d : ℝ) * K₀ ≤ n := by linarith
    have hE := (E_cyc K₀ hd1 hn1 h4K).trans (cyc_sum n K₀ d hn1 (by linarith) h4dK)
    rw [← hB₀def] at hE
    rw [div_le_iff₀ (by positivity)]
    have h5 : 4 * B₀ ≤ n * (δ * θ) := by
      rw [div_le_iff₀ (by positivity)] at c5; linarith
    have e : θ / 4 * (δ * n) = n * (δ * θ) / 4 := by ring
    rw [e]
    linarith
  -- combine
  have hbad : ∀ M : AFIsingKS.Matching n d, ¬ good M →
      (CutE M K ∨ (∃ Z : Finset (Fin n), Z.card ∈ Icc 1 z₁ ∧
          2 * ((3 * Z.card + 2) / 2) ≤ cmEdgeCount M Z Z)) ∨
      ((∃ Z : Finset (Fin n), Z.card ∈ Ioc z₁ z₂ ∧ 2 * (lam * Z.card) ≤ cmEdgeCount M Z Z) ∨
        δ * n < (cyc' M K₀ : ℝ)) := by
    intro M hM
    simp only [hgood, not_and_or, not_forall, not_le, not_lt] at hM
    rcases hM with h | ⟨Z, hZ, h⟩ | ⟨Z, hZ1, hZ2, h⟩ | h
    · exact Or.inl (Or.inl (by simpa using h))
    · refine Or.inl (Or.inr ⟨Z, mem_Icc.2 ⟨?_, hZ⟩, by omega⟩)
      by_contra h0
      have : Z = ∅ := card_eq_zero.1 (by omega)
      subst this
      simp [cmEdgeCount] at h
    · exact Or.inr (Or.inl ⟨Z, mem_Ioc.2 ⟨hZ1, hZ2⟩, by rw [← mul_assoc]; exact h⟩)
    · exact Or.inr (Or.inr h)
  have hPbad : AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => ¬ good M) ≤ θ := by
    refine (cmProb_mono hbad).trans ?_
    refine (cmProb_or_le _ _).trans ?_
    have h1 := cmProb_or_le (n := n) (d := d) (fun M => CutE M K)
      (fun M => ∃ Z : Finset (Fin n), Z.card ∈ Icc 1 z₁ ∧
        2 * ((3 * Z.card + 2) / 2) ≤ cmEdgeCount M Z Z)
    have h2 := cmProb_or_le (n := n) (d := d)
      (fun M => ∃ Z : Finset (Fin n), Z.card ∈ Ioc z₁ z₂ ∧ 2 * (lam * Z.card) ≤ cmEdgeCount M Z Z)
      (fun M => δ * n < (cyc' M K₀ : ℝ))
    linarith
  have hcomp := cmProb_compl good hevn
  calc 1 - θ ≤ 1 - AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => ¬ good M) := by linarith
    _ = AFIsingKS.cmProb good := hcomp.symm
    _ ≤ _ := cmProb_mono hgoodL

set_option maxHeartbeats 1000000 in
theorem main_a (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ d : ℕ,
      (Real.log (1 / ε) + c * ε * Real.log (1 / ε) ^ 2) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
      ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) →
        1 - θ ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ ε * n) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set L := log (1 / (1 - p)) with hLdef
  have hL : 0 < L := log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  set r : ℝ := (1 - p) ^ ((1 : ℝ) / 3) with hrdef
  have hr0 : 0 < r := rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := rpow_lt_one hq0.le hq1 (by norm_num)
  have hr3 : 1 - p = r ^ 3 := by
    rw [hrdef, ← rpow_natCast, ← rpow_mul hq0.le]; norm_num
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 ((ev_D1 r hr0 hr1).and (ev_D2 L hL))
  refine ⟨(1 - p) ^ d₀, pow_pos hq0 _, 1, one_pos, ?_⟩
  intro ε hε0 hε1 d hd θ hθ
  -- `(1-p)^d ≤ ε` and `d ≥ d₀`
  have hlε : log (1 / ε) ≤ d * L := by
    have h0 : 0 ≤ 1 * ε * log (1 / ε) ^ 2 := by positivity
    rw [div_le_iff₀ hL] at hd; linarith
  have hεq : (1 - p) ^ d ≤ ε := by
    have e1 : (1 - p) ^ d = exp (-(d * L)) := by
      rw [← exp_log (pow_pos hq0 d), log_pow]; congr 1; simp only [L, one_div, log_inv]; ring
    rw [e1]
    calc exp (-(d * L)) ≤ exp (-(log (1 / ε))) := exp_le_exp.2 (by linarith)
      _ = ε := by rw [one_div, log_inv, neg_neg, exp_log hε0]
  have hdd₀ : d₀ ≤ d := by
    by_contra h
    push_neg at h
    have : (1 - p) ^ d₀ ≤ (1 - p) ^ d := pow_le_pow_of_le_one hq0.le hq1.le h.le
    linarith
  obtain ⟨⟨h15, hD1⟩, hD2⟩ := hd₀ d hdd₀
  -- facts about `d`
  have hd1 : 1 ≤ d := by omega
  have hdr : (15 : ℝ) ≤ d := by exact_mod_cast h15
  have hd0r : (0 : ℝ) < d := by linarith
  have hlog1 : 1 ≤ log d := by
    rw [le_log_iff_exp_le hd0r]; have := exp_one_lt_d9; linarith
  have hexp2 : exp 2 ≤ d := by
    have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    have h1 := exp_one_lt_d9
    have h2 : exp 1 * exp 1 ≤ 3 * 3 :=
      mul_le_mul (by linarith) (by linarith) (exp_pos 1).le (by norm_num)
    linarith
  set β := betaP (1 - p) d with hβdef
  set b := β + 1 with hbdef
  have hb_le := beta_le (1 - p) hq0 hq1 d hd1
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hbR0 : (0 : ℝ) ≤ (7 + 2 * log d) / log (1 / (1 - p)) + 3 := by
    have : 0 ≤ (7 + 2 * log d) / L := div_nonneg (by linarith) hL.le
    linarith
  have hb4 : 200 * (1 + L) * (b : ℝ) ^ 4 ≤ d :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb_le 4) (by positivity)).trans hD2
  have hℓb := log_le_beta (1 - p) hq0 hq1 d hd1
  have hβ1 : 1 ≤ β := by simp [hβdef, betaP]
  have hbr : (2 : ℝ) ≤ b := by
    have : (2 : ℕ) ≤ b := by omega
    exact_mod_cast this
  have hbpow : (b : ℝ) ≤ (b : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ b := by linarith
    calc (b : ℝ) = b * 1 := by ring
      _ ≤ b * b ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) hb0
      _ = b ^ 4 := by ring
  have hb3d : 3 * b ≤ 2 * d := by
    have hLb : 0 ≤ L * (b : ℝ) ^ 4 := by positivity
    have : (3 : ℝ) * b ≤ 2 * d := by linarith
    exact_mod_cast this
  have hbd : b ≤ d := by omega
  set lam := d / b with hlamdef
  have hlam1 : 1 ≤ lam := Nat.div_pos hbd (by omega)
  have hlamb : lam * b ≤ d := Nat.div_mul_le_self d b
  have hbase := base_ok d b L hL (by omega) hd1 hℓb hb4
  have h16 : 16 * log d ≤ d := by
    have : 16 * log d ≤ 8 * L * b := by linarith
    have h1 := mul_le_mul_of_nonneg_left hbpow hL.le
    have h2 : 0 ≤ (b : ℝ) ^ 4 := by positivity
    have : 8 * L * (b : ℝ) ≤ 200 * (1 + L) * b ^ 4 := by linarith
    linarith
  have h68 : 68 * b * log d ≤ d := by
    have : 68 * (b : ℝ) * log d ≤ 34 * L * b ^ 2 := by
      have := mul_le_mul_of_nonneg_left hℓb (show 0 ≤ 68 * (b : ℝ) by positivity)
      linarith
    have : 34 * L * (b : ℝ) ^ 2 ≤ 200 * (1 + L) * b ^ 4 := by
      have h0 : (b : ℝ) ^ 2 ≤ b ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left h0 hL.le
      have h2 : 0 ≤ (b : ℝ) ^ 4 := by positivity
      have h3 : 0 ≤ L * (b : ℝ) ^ 4 := by positivity
      linarith
    linarith
  -- `w`-bounds
  set W := 2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d) with hWdef
  have hW := inv_w d hd1
  have hW0 : 0 ≤ W := by
    apply div_nonneg (by norm_num)
    apply mul_nonneg (by positivity)
    apply pow_nonneg
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hb2 := hb2_ok (1 - p) hq0 hq1 d hd1
  have hE3 : 0 < exp 1 := exp_pos 1
  have hrpow : r ^ (2 * d - 6) ≤ r ^ (d - 15) := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  have hWsq : W ^ 2 ≤ 32 * exp 3 * ((d : ℝ) + 1) ^ 3 := by
    have h1 : W ^ 2 ≤ (2 * exp 1 * (d + 1)) ^ 2 := pow_le_pow_left₀ hW0 hW 2
    have e3 : exp 3 = exp 1 * exp 1 * exp 1 := by rw [← exp_add, ← exp_add]; norm_num
    have h2 : (2 * exp 1 * ((d : ℝ) + 1)) ^ 2 ≤ 32 * exp 3 * ((d : ℝ) + 1) ^ 3 := by
      rw [e3]
      have he : (1 : ℝ) ≤ exp 1 := one_le_exp (by norm_num)
      have hd' : (1 : ℝ) ≤ d + 1 := by linarith
      have : (2 * exp 1 * ((d : ℝ) + 1)) ^ 2 = 4 * (exp 1 * exp 1) * ((d : ℝ) + 1) ^ 2 := by ring
      rw [this]
      have h3 : ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hd' (by norm_num)
      have h4 : exp 1 * exp 1 ≤ exp 1 * exp 1 * exp 1 := le_mul_of_one_le_right (by positivity) he
      have h5 := mul_le_mul h4 h3 (by positivity) (by positivity)
      have h6 : 0 ≤ exp 1 * exp 1 * exp 1 * ((d : ℝ) + 1) ^ 3 := by positivity
      linarith
    linarith
  have hb1 : W ^ 2 * r ^ (2 * d - 6) ≤ 1 := by
    calc W ^ 2 * r ^ (2 * d - 6) ≤ 32 * exp 3 * ((d : ℝ) + 1) ^ 3 * r ^ (d - 15) :=
          mul_le_mul hWsq hrpow (by positivity) (by positivity)
      _ ≤ 1 := hD1
  have hC : W ^ 3 * r ^ (4 * d - 12) ≤ (1 - p) ^ (d + 1) / 4 := by
    have h1 : W ^ 3 ≤ (2 * exp 1 * (d + 1)) ^ 3 := pow_le_pow_left₀ hW0 hW 3
    have e3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    have hsplit : r ^ (4 * d - 12) = r ^ (d - 15) * (1 - p) ^ (d + 1) := by
      rw [hr3, ← pow_mul, ← pow_add]; congr 1; omega
    rw [hsplit]
    have h2 : (2 * exp 1 * ((d : ℝ) + 1)) ^ 3 * r ^ (d - 15) ≤ 1 / 4 := by
      have : (2 * exp 1 * ((d : ℝ) + 1)) ^ 3 = (32 * exp 3 * ((d : ℝ) + 1) ^ 3) / 4 := by
        rw [e3]; ring
      rw [this, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by norm_num)]
      linarith
    have hQ0 : 0 ≤ (1 - p) ^ (d + 1) := by positivity
    calc W ^ 3 * (r ^ (d - 15) * (1 - p) ^ (d + 1))
        = (W ^ 3 * r ^ (d - 15)) * (1 - p) ^ (d + 1) := by ring
      _ ≤ ((2 * exp 1 * (d + 1)) ^ 3 * r ^ (d - 15)) * (1 - p) ^ (d + 1) := by
          apply mul_le_mul_of_nonneg_right _ hQ0
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (1 / 4) * (1 - p) ^ (d + 1) := mul_le_mul_of_nonneg_right h2 hQ0
      _ = (1 - p) ^ (d + 1) / 4 := by ring
  exact n_part p r ε θ d β lam hp0 hp1 hr0 hr1 hr3 h15 hlog1 hexp2 hβ1 hb3d
    hlamb hlam1 hbase h16 h68 hb1 hb2 hC hεq hθ

end RandRegSparse.T4a

open RandRegSparse in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ d : ℕ,
      (Real.log (1 / ε) + c * ε * Real.log (1 / ε) ^ 2) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
      ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) →
        1 - θ ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ ε * n) :=
  RandRegSparse.T4a.main_a p hp0 hp1
