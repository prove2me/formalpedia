-- Prove2me | solution 1 for CodeSW.rc_reduction
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:19:09.000293+00:00
-- url     : https://prove2.me/submissions/21ced0a5-1eaa-43a1-bea4-a4bcaf55aaf7

import Definitions.hex_b1.hex_0a.Def_CodeSW_cswKernel
import Definitions.hex_ff.hex_6a.Def_CodeSW_rc
import Definitions.hex_75.hex_b7.Def_mm_mixing

section
open Matrix

noncomputable section
namespace CodeSW.Dev.RC
open MarkovMixing

lemma mem_kerA_iff {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c))
    (x : Fin n → ZMod 2) : x ∈ kerA h A ↔ A ⊆ satChecks h x := by
  unfold kerA satChecks
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx e he
    have := congrFun hx ⟨e, he⟩
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this
  · intro hx
    funext e
    have := hx e.2
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this

open Classical in
lemma card_kerA {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c)) :
    (Finset.univ.filter fun x => x ∈ kerA h A).card = 2 ^ kDim h A := by
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := kerA h A)
  rw [ZMod.card, Fintype.card_subtype] at h1
  exact h1

variable {c n : ℕ}

open Classical in
/-- cluster formation `K : X → Ω` -/
def Kmat (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) : Matrix (Fin n → ZMod 2) (Finset (Fin c)) ℝ :=
  fun x A => if A ⊆ satChecks h x then p ^ A.card * (1 - p) ^ ((satChecks h x).card - A.card) else 0

open Classical in
/-- cluster update `L : Ω → X` -/
def Lmat (h : Matrix (Fin c) (Fin n) (ZMod 2)) : Matrix (Finset (Fin c)) (Fin n → ZMod 2) ℝ :=
  fun A y => if y ∈ kerA h A then ((2 : ℝ) ^ kDim h A)⁻¹ else 0

open Classical in
lemma csw_eq (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) :
    cswKernelP h p = Kmat h p * Lmat h := by
  ext x y
  simp only [cswKernelP, Matrix.mul_apply, Kmat, Lmat]
  have e : (satChecks h x).powerset = Finset.univ.filter (fun A => A ⊆ satChecks h x) := by
    ext A; simp
  rw [e, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  split_ifs <;> simp


open Classical in
lemma sw_eq (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) :
    swRC h p = Lmat h * Kmat h p := by
  ext B A
  simp only [swRC, Matrix.mul_apply, Lmat, Kmat]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mem_kerA_iff h A x]
  by_cases h1 : A ⊆ satChecks h x <;> by_cases h2 : x ∈ kerA h B <;> simp [h1, h2] <;> ring

lemma K_nonneg (h : Matrix (Fin c) (Fin n) (ZMod 2)) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (x : Fin n → ZMod 2) (A : Finset (Fin c)) : 0 ≤ Kmat h p x A := by
  unfold Kmat; split_ifs
  · exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  · exact le_refl _

lemma L_nonneg (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c)) (y : Fin n → ZMod 2) :
    0 ≤ Lmat h A y := by
  unfold Lmat; split_ifs
  · positivity
  · exact le_refl _

lemma K_rowsum (h : Matrix (Fin c) (Fin n) (ZMod 2)) {p : ℝ} (x : Fin n → ZMod 2) :
    ∑ A, Kmat h p x A = 1 := by
  classical
  have e : (satChecks h x).powerset = Finset.univ.filter (fun A => A ⊆ satChecks h x) := by
    ext A; simp
  have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (satChecks h x)
  rw [e, Finset.sum_filter] at this
  simp only [Kmat]
  rw [this]; simp

lemma L_rowsum (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c)) :
    ∑ y, Lmat h A y = 1 := by
  classical
  simp only [Lmat]
  rw [← Finset.sum_filter, Finset.sum_const, card_kerA, nsmul_eq_mul]
  simp


lemma hw_eq (h : Matrix (Fin c) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    hammingWeight (h *ᵥ y) = c - (satChecks h y).card := by
  classical
  unfold hammingWeight satChecks
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c)))
    (fun e => (h *ᵥ y) e = 0)
  simp only [Finset.card_univ, Fintype.card_fin, ne_eq] at this ⊢
  omega

lemma card_sat_le (h : Matrix (Fin c) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    (satChecks h y).card ≤ c := by
  calc (satChecks h y).card ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_le_univ _
    _ = c := by simp

lemma gibbs_w (h : Matrix (Fin c) (Fin n) (ZMod 2)) (β : ℝ) (y : Fin n → ZMod 2) :
    Real.exp (-2 * β * (hammingWeight (h *ᵥ y) : ℝ)) = (1 - bondProb β) ^ (c - (satChecks h y).card) := by
  rw [hw_eq]
  unfold bondProb
  rw [sub_sub_cancel, ← Real.exp_nat_mul]
  congr 1; ring

open Classical in
lemma G1 (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (y : Fin n → ZMod 2) :
    ∑ A, rcWeight h p A * Lmat h A y = (1 - p) ^ (c - (satChecks h y).card) := by
  have e : (satChecks h y).powerset = Finset.univ.filter (fun A => A ⊆ satChecks h y) := by
    ext A; simp
  have h1 : ∀ A : Finset (Fin c), rcWeight h p A * Lmat h A y =
      if A ⊆ satChecks h y then p ^ A.card * (1 - p) ^ (c - A.card) else 0 := by
    intro A
    unfold rcWeight Lmat
    simp only [mem_kerA_iff h A y]
    by_cases hy : A ⊆ satChecks h y
    · simp only [hy, if_true]
      have : (2 : ℝ) ^ kDim h A ≠ 0 := by positivity
      field_simp
    · simp [hy]
  simp_rw [h1]
  rw [← Finset.sum_filter, ← e]
  have h2 := Finset.sum_pow_mul_eq_add_pow p (1 - p) (satChecks h y)
  have h3 : ∀ A ∈ (satChecks h y).powerset, p ^ A.card * (1 - p) ^ (c - A.card) =
      (1 - p) ^ (c - (satChecks h y).card) * (p ^ A.card * (1 - p) ^ ((satChecks h y).card - A.card)) := by
    intro A hA
    have hA' := Finset.card_le_card (Finset.mem_powerset.mp hA)
    have hc := card_sat_le h y
    have : c - A.card = (c - (satChecks h y).card) + ((satChecks h y).card - A.card) := by omega
    rw [this, pow_add]; ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, h2]
  simp


lemma pow_KL {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (K : Matrix α β ℝ) (L : Matrix β α ℝ) (m : ℕ) : (K * L) ^ (m + 1) = K * (L * K) ^ m * L := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (K * L) (m + 1), ih, pow_succ' (L * K) m]
    simp only [Matrix.mul_assoc]

lemma funcbound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ ν φ : Ω → ℝ)
    (h0 : ∀ B, 0 ≤ φ B) (h1 : ∀ B, φ B ≤ 1) :
    |∑ B, (μ B - ν B) * φ B| ≤ tvDist μ ν := by
  classical
  have hbdd : BddAbove (Set.range fun A : Finset Ω => |∑ x ∈ A, μ x - ∑ x ∈ A, ν x|) :=
    (Set.finite_range _).bddAbove
  have hS : ∀ A : Finset Ω, |∑ x ∈ A, μ x - ∑ x ∈ A, ν x| ≤ tvDist μ ν := fun A =>
    le_ciSup hbdd A
  set U := Finset.univ.filter (fun B => 0 < μ B - ν B) with hU
  set V := Finset.univ.filter (fun B => μ B - ν B < 0) with hV
  have hUs : ∑ B ∈ U, (μ B - ν B) ≤ tvDist μ ν := by
    have := hS U; rw [← Finset.sum_sub_distrib] at this
    exact (le_abs_self _).trans this
  have hVs : -tvDist μ ν ≤ ∑ B ∈ V, (μ B - ν B) := by
    have := hS V; rw [← Finset.sum_sub_distrib] at this
    have := (abs_le.mp this).1
    linarith
  rw [abs_le]
  constructor
  · have : ∑ B ∈ V, (μ B - ν B) ≤ ∑ B, (μ B - ν B) * φ B := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B => μ B - ν B < 0)]
      have a1 : ∑ B ∈ V, (μ B - ν B) ≤ ∑ B ∈ V, (μ B - ν B) * φ B :=
        Finset.sum_le_sum (fun B hB => by
          have : μ B - ν B < 0 := (Finset.mem_filter.mp hB).2
          nlinarith [h1 B])
      have a2 : 0 ≤ ∑ B ∈ Finset.univ.filter (fun B => ¬ (μ B - ν B < 0)), (μ B - ν B) * φ B :=
        Finset.sum_nonneg (fun B hB => by
          have : ¬ (μ B - ν B < 0) := (Finset.mem_filter.mp hB).2
          exact mul_nonneg (not_lt.mp this) (h0 B))
      rw [← hV] at *
      linarith
    linarith
  · have : ∑ B, (μ B - ν B) * φ B ≤ ∑ B ∈ U, (μ B - ν B) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B => 0 < μ B - ν B)]
      have a1 : ∑ B ∈ U, (μ B - ν B) * φ B ≤ ∑ B ∈ U, (μ B - ν B) :=
        Finset.sum_le_sum (fun B hB => by
          have : 0 < μ B - ν B := (Finset.mem_filter.mp hB).2
          nlinarith [h1 B])
      have a2 : ∑ B ∈ Finset.univ.filter (fun B => ¬ (0 < μ B - ν B)), (μ B - ν B) * φ B ≤ 0 :=
        Finset.sum_nonpos (fun B hB => by
          have : ¬ (0 < μ B - ν B) := (Finset.mem_filter.mp hB).2
          exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp this) (h0 B))
      rw [← hU] at *
      linarith
    linarith


lemma Zr_eq (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) :
    ∑ B, rcWeight h p B = ∑ y, (1 - p) ^ (c - (satChecks h y).card) := by
  classical
  calc ∑ B, rcWeight h p B = ∑ B, rcWeight h p B * ∑ y, Lmat h B y := by
        simp [L_rowsum]
    _ = ∑ y, ∑ B, rcWeight h p B * Lmat h B y := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl (fun y _ => G1 h p y)

lemma phiL (h : Matrix (Fin c) (Fin n) (ZMod 2)) (β : ℝ) (y : Fin n → ZMod 2) :
    gibbs h β y = ∑ B, rc h (bondProb β) B * Lmat h B y := by
  classical
  unfold gibbs rc
  simp_rw [gibbs_w]
  rw [Zr_eq]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, G1]

end CodeSW.Dev.RC

namespace CodeSW
open CodeSW.Dev.RC in
theorem chk_rc_reduction {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (β : ℝ) (hβ : 0 < β)
    (t : ℕ) :
    MarkovMixing.distStationary (cswKernel h β) (gibbs h β) (t + 1) ≤
      MarkovMixing.distStationary (swRC h (bondProb β)) (rc h (bondProb β)) t := by
  classical
  set p := bondProb β with hp
  have hp0 : 0 ≤ p := by
    have : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hp]; unfold bondProb; linarith
  have hp1 : p ≤ 1 := by
    have : 0 < Real.exp (-2 * β) := Real.exp_pos _
    rw [hp]; unfold bondProb; linarith
  set R := (swRC h p) ^ t with hR
  have hcsw : (cswKernel h β) ^ (t + 1) = Kmat h p * R * Lmat h := by
    have : cswKernel h β = Kmat h p * Lmat h := csw_eq h p
    rw [this, pow_KL, hR, sw_eq]
  set dd := MarkovMixing.distStationary (swRC h p) (rc h p) t with hdd
  have hbdd : BddAbove (Set.range fun A => MarkovMixing.tvDist (MarkovMixing.rowDist (swRC h p) t A) (rc h p)) :=
    (Set.finite_range _).bddAbove
  have hT : ∀ A : Finset (Fin c), MarkovMixing.tvDist (MarkovMixing.rowDist (swRC h p) t A) (rc h p) ≤ dd :=
    fun A => le_ciSup hbdd A
  unfold MarkovMixing.distStationary
  refine ciSup_le (fun x => ?_)
  unfold MarkovMixing.tvDist
  refine ciSup_le (fun S => ?_)
  set Ls : Finset (Fin c) → ℝ := fun B => ∑ y ∈ S, Lmat h B y with hLs
  have hLs0 : ∀ B, 0 ≤ Ls B := fun B => Finset.sum_nonneg (fun y _ => L_nonneg h B y)
  have hLs1 : ∀ B, Ls B ≤ 1 := fun B => by
    calc Ls B ≤ ∑ y, Lmat h B y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => L_nonneg h B y)
      _ = 1 := L_rowsum h B
  have hrowK : ∑ A, Kmat h p x A = 1 := K_rowsum h x
  have e1 : ∑ y ∈ S, MarkovMixing.rowDist (cswKernel h β) (t + 1) x y =
      ∑ B, (Kmat h p * R) x B * Ls B := by
    have : ∀ y, MarkovMixing.rowDist (cswKernel h β) (t + 1) x y =
        ∑ B, (Kmat h p * R) x B * Lmat h B y := by
      intro y
      show ((cswKernel h β) ^ (t + 1)) x y = _
      rw [hcsw, Matrix.mul_apply]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hLs, Finset.mul_sum]
  have e2 : ∑ y ∈ S, gibbs h β y = ∑ B, rc h p B * Ls B := by
    simp_rw [phiL h β]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hLs, Finset.mul_sum]
  have e3 : ∑ y ∈ S, MarkovMixing.rowDist (cswKernel h β) (t + 1) x y - ∑ y ∈ S, gibbs h β y =
      ∑ A, Kmat h p x A * ∑ B, (R A B - rc h p B) * Ls B := by
    rw [e1, e2, ← Finset.sum_sub_distrib]
    have : ∀ B, (Kmat h p * R) x B * Ls B - rc h p B * Ls B =
        ∑ A, Kmat h p x A * ((R A B - rc h p B) * Ls B) := by
      intro B
      have a : (Kmat h p * R) x B = ∑ A, Kmat h p x A * R A B := Matrix.mul_apply
      have b : rc h p B * Ls B = ∑ A, Kmat h p x A * (rc h p B * Ls B) := by
        rw [← Finset.sum_mul, hrowK, one_mul]
      rw [a, Finset.sum_mul, b, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun A _ => by ring)
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.mul_sum]
  rw [e3]
  have hT2 : ∀ A, |∑ B, (R A B - rc h p B) * Ls B| ≤ dd := fun A =>
    (funcbound (fun B => R A B) (rc h p) Ls hLs0 hLs1).trans (hT A)
  calc |∑ A, Kmat h p x A * ∑ B, (R A B - rc h p B) * Ls B|
      ≤ ∑ A, |Kmat h p x A * ∑ B, (R A B - rc h p B) * Ls B| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A, Kmat h p x A * dd := by
        refine Finset.sum_le_sum (fun A _ => ?_)
        rw [abs_mul, abs_of_nonneg (K_nonneg h hp0 hp1 x A)]
        exact mul_le_mul_of_nonneg_left (hT2 A) (K_nonneg h hp0 hp1 x A)
    _ = dd := by rw [← Finset.sum_mul, hrowK, one_mul]

end CodeSW
end
end

theorem solution : type_of% @CodeSW.chk_rc_reduction := @CodeSW.chk_rc_reduction
