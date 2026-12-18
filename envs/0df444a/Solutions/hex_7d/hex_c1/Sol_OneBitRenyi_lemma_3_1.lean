-- Prove2me | solution 1 for OneBitRenyi.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:59:27.56515+00:00
-- url     : https://prove2.me/submissions/32786167-7611-4221-a8e6-8ebd311f26cb

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi

open Matrix
open scoped ENNReal ComplexOrder

open OneBitRenyi

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace R31

/-! ### Real analysis of `x ↦ log Σ μ_i^x` -/

section real

variable {ι : Type*} (T : Finset ι) (μ : ι → ℝ)

/-- Hölder in the form `Σ a^t b^u ≤ (Σ a)^t (Σ b)^u`, `t + u = 1`. -/
lemma holder_tu (a b : ι → ℝ) (ha : ∀ i ∈ T, 0 < a i) (hb : ∀ i ∈ T, 0 < b i) (hT : T.Nonempty)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u = 1) :
    ∑ i ∈ T, a i ^ t * b i ^ u ≤ (∑ i ∈ T, a i) ^ t * (∑ i ∈ T, b i) ^ u := by
  set A := ∑ i ∈ T, a i with hA
  set B := ∑ i ∈ T, b i with hB
  have hA0 : 0 < A := Finset.sum_pos ha hT
  have hB0 : 0 < B := Finset.sum_pos hb hT
  have key : ∀ i ∈ T, (a i / A) ^ t * (b i / B) ^ u ≤ t * (a i / A) + u * (b i / B) := by
    intro i hi
    exact Real.geom_mean_le_arith_mean2_weighted ht hu (div_nonneg (ha i hi).le hA0.le)
      (div_nonneg (hb i hi).le hB0.le) htu
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
    ← Finset.sum_div, div_self hA0.ne', div_self hB0.ne', mul_one, mul_one, htu] at hsum
  have e : ∀ i ∈ T, (a i / A) ^ t * (b i / B) ^ u = (a i ^ t * b i ^ u) / (A ^ t * B ^ u) := by
    intro i hi
    rw [Real.div_rpow (ha i hi).le hA0.le, Real.div_rpow (hb i hi).le hB0.le]
    field_simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, div_le_one (by positivity)] at hsum
  exact hsum

variable (hμ : ∀ i ∈ T, 0 < μ i) (hT : T.Nonempty)

/-- `F(x) = Σ_{i ∈ T} μ_i^x`. -/
noncomputable def FF (x : ℝ) : ℝ := ∑ i ∈ T, μ i ^ x

include hμ hT in
lemma FF_pos (x : ℝ) : 0 < FF T μ x :=
  Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (hμ i hi) x) hT

include hμ hT in
lemma convex_logFF : ConvexOn ℝ Set.univ (fun x => Real.log (FF T μ x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : FF T μ (a * x + b * y) = ∑ i ∈ T, (μ i ^ x) ^ a * (μ i ^ y) ^ b := by
    unfold FF
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Real.rpow_mul (hμ i hi).le, ← Real.rpow_mul (hμ i hi).le,
      ← Real.rpow_add (hμ i hi)]
    ring_nf
  have h2 := holder_tu T (fun i => μ i ^ x) (fun i => μ i ^ y)
    (fun i hi => Real.rpow_pos_of_pos (hμ i hi) x) (fun i hi => Real.rpow_pos_of_pos (hμ i hi) y)
    hT a b ha hb hab
  rw [← h1] at h2
  have hx := FF_pos T μ hμ hT x
  have hy := FF_pos T μ hμ hT y
  calc Real.log (FF T μ (a * x + b * y))
      ≤ Real.log ((FF T μ x) ^ a * (FF T μ y) ^ b) :=
        Real.log_le_log (FF_pos T μ hμ hT _) h2
    _ = a * Real.log (FF T μ x) + b * Real.log (FF T μ y) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hx a).ne' (Real.rpow_pos_of_pos hy b).ne',
          Real.log_rpow hx, Real.log_rpow hy]

include hμ hT in
/-- Jensen: `(x - 1) Σ μ log μ ≤ log Σ μ^x` when `Σ μ = 1`. -/
lemma jensen_FF (h1 : ∑ i ∈ T, μ i = 1) (x : ℝ) :
    (x - 1) * ∑ i ∈ T, μ i * Real.log (μ i) ≤ Real.log (FF T μ x) := by
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := T) (w := μ)
    (p := fun i => μ i ^ (x - 1)) (fun i hi => (hμ i hi).le) h1
    (fun i hi => Real.rpow_pos_of_pos (hμ i hi) _)
  simp only [smul_eq_mul] at hJ
  have e1 : ∑ i ∈ T, μ i * Real.log (μ i ^ (x - 1)) = (x - 1) * ∑ i ∈ T, μ i * Real.log (μ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Real.log_rpow (hμ i hi)]
    ring
  have e2 : ∑ i ∈ T, μ i * μ i ^ (x - 1) = FF T μ x := by
    unfold FF
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have : μ i ^ x = μ i ^ (1 : ℝ) * μ i ^ (x - 1) := by
      rw [← Real.rpow_add (hμ i hi)]
      ring_nf
    rw [this, Real.rpow_one]
  rw [e1, e2] at hJ
  exact hJ

include hμ hT in
lemma FF_le_max (h1 : ∑ i ∈ T, μ i = 1) (L : ℝ) (hL : ∀ i ∈ T, μ i ≤ L) (x : ℝ) (hx : 1 ≤ x) :
    Real.log (FF T μ x) ≤ (x - 1) * Real.log L := by
  obtain ⟨i0, hi0⟩ := hT
  have hL0 : 0 < L := lt_of_lt_of_le (hμ i0 hi0) (hL i0 hi0)
  have h : FF T μ x ≤ L ^ (x - 1) := by
    unfold FF
    calc ∑ i ∈ T, μ i ^ x = ∑ i ∈ T, μ i * μ i ^ (x - 1) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have : μ i ^ x = μ i ^ (1 : ℝ) * μ i ^ (x - 1) := by
            rw [← Real.rpow_add (hμ i hi)]
            ring_nf
          rw [this, Real.rpow_one]
      _ ≤ ∑ i ∈ T, μ i * L ^ (x - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_left _ (hμ i hi).le
          exact Real.rpow_le_rpow (hμ i hi).le (hL i hi) (by linarith)
      _ = L ^ (x - 1) := by rw [← Finset.sum_mul, h1, one_mul]
  calc Real.log (FF T μ x) ≤ Real.log (L ^ (x - 1)) :=
        Real.log_le_log (FF_pos T μ hμ ⟨i0, hi0⟩ x) h
    _ = (x - 1) * Real.log L := Real.log_rpow hL0 _

/-- The finite-order Rényi expression `R(x) = (1 - x)⁻¹ log F(x)`. -/
noncomputable def RR (x : ℝ) : ℝ := (1 - x)⁻¹ * Real.log (FF T μ x)

include hμ hT in
lemma RR_anti (h1 : ∑ i ∈ T, μ i = 1) (x y : ℝ) (hxy : x ≤ y) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    RR T μ y ≤ RR T μ x := by
  have hf1 : Real.log (FF T μ 1) = 0 := by
    unfold FF
    simp only [Real.rpow_one]
    rw [h1, Real.log_one]
  have hc := (convex_logFF T μ hμ hT).secant_mono (a := 1) (Set.mem_univ _) (Set.mem_univ x)
    (Set.mem_univ y) hx1 hy1 hxy
  simp only [hf1, sub_zero] at hc
  unfold RR
  have ex : (1 - x)⁻¹ * Real.log (FF T μ x) = -(Real.log (FF T μ x) / (x - 1)) := by
    have : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have : 1 - x ≠ 0 := fun h => this (by linarith)
    field_simp
    ring
  have ey : (1 - y)⁻¹ * Real.log (FF T μ y) = -(Real.log (FF T μ y) / (y - 1)) := by
    have : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
    have : 1 - y ≠ 0 := fun h => this (by linarith)
    field_simp
    ring
  rw [ex, ey]
  linarith

include hμ hT in
lemma RR_ge_S (h1 : ∑ i ∈ T, μ i = 1) (x : ℝ) (hx : x < 1) :
    -(∑ i ∈ T, μ i * Real.log (μ i)) ≤ RR T μ x := by
  have hJ := jensen_FF T μ hμ hT h1 x
  unfold RR
  have hpos : 0 < (1 - x)⁻¹ := inv_pos.mpr (by linarith)
  have := mul_le_mul_of_nonneg_left hJ hpos.le
  have e : (1 - x)⁻¹ * ((x - 1) * ∑ i ∈ T, μ i * Real.log (μ i)) =
      -(∑ i ∈ T, μ i * Real.log (μ i)) := by
    have : 1 - x ≠ 0 := by linarith
    field_simp
    ring
  linarith

include hμ hT in
lemma RR_le_S (h1 : ∑ i ∈ T, μ i = 1) (x : ℝ) (hx : 1 < x) :
    RR T μ x ≤ -(∑ i ∈ T, μ i * Real.log (μ i)) := by
  have hJ := jensen_FF T μ hμ hT h1 x
  unfold RR
  have hneg : (1 - x)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
  have := mul_le_mul_of_nonpos_left hJ hneg
  have e : (1 - x)⁻¹ * ((x - 1) * ∑ i ∈ T, μ i * Real.log (μ i)) =
      -(∑ i ∈ T, μ i * Real.log (μ i)) := by
    have : 1 - x ≠ 0 := by linarith
    field_simp
    ring
  linarith

include hμ hT in
lemma RR_ge_max (h1 : ∑ i ∈ T, μ i = 1) (L : ℝ) (hL : ∀ i ∈ T, μ i ≤ L) (x : ℝ) (hx : 1 < x) :
    -Real.log L ≤ RR T μ x := by
  have hM := FF_le_max T μ hμ hT h1 L hL x hx.le
  unfold RR
  have hneg : (1 - x)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
  have := mul_le_mul_of_nonpos_left hM hneg
  have e : (1 - x)⁻¹ * ((x - 1) * Real.log L) = -Real.log L := by
    have : 1 - x ≠ 0 := by linarith
    field_simp
    ring
  linarith

include hμ hT in
lemma S_ge_max (h1 : ∑ i ∈ T, μ i = 1) (L : ℝ) (hL : ∀ i ∈ T, μ i ≤ L) :
    -Real.log L ≤ -(∑ i ∈ T, μ i * Real.log (μ i)) := by
  have h : ∑ i ∈ T, μ i * Real.log (μ i) ≤ ∑ i ∈ T, μ i * Real.log L := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hμ i hi) (hL i hi)) (hμ i hi).le
  rw [← Finset.sum_mul, h1, one_mul] at h
  linarith

end real

section mat

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma spec_eq (ρ : Matrix n n ℂ) (hH : ρ.IsHermitian) :
    spec ρ = Finset.univ.val.map hH.eigenvalues := by
  unfold spec
  rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  congr 1

lemma eig_sum (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) : ∑ i, hρ.1.1.eigenvalues i = 1 := by
  have h := hρ.1.1.trace_eq_sum_eigenvalues
  have h3 : (∑ i, ((hρ.1.1.eigenvalues i : ℝ) : ℂ)) = 1 := h.symm.trans hρ.2
  have h2 : ((∑ i, hρ.1.1.eigenvalues i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    exact h3
  exact Complex.ofReal_injective h2

lemma sum_filter_pos (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ i ∈ Finset.univ.filter (fun i => 0 < hρ.1.1.eigenvalues i), g (hρ.1.1.eigenvalues i) =
      ∑ i, g (hρ.1.1.eigenvalues i) := by
  rw [Finset.sum_filter_of_ne]
  intro i _ hi
  rcases (hρ.1.eigenvalues_nonneg i).eq_or_lt with h | h
  · exfalso; apply hi; rw [← h, hg]
  · exact h

lemma opNorm_ge (ρ : Matrix n n ℂ) (hH : ρ.IsHermitian) (i : n) :
    hH.eigenvalues i ≤ opNorm ρ := by
  unfold opNorm
  set v := hH.eigenvectorBasis i with hv
  have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have happ : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ρ v = (hH.eigenvalues i : ℂ) • v := by
    have h1 : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ρ v =
        WithLp.toLp 2 (ρ *ᵥ v.ofLp) := by
      rw [← Matrix.toEuclideanCLM_toLp]
    rw [h1]
    have h2 := hH.mulVec_eigenvectorBasis i
    rw [← hv] at h2
    ext j
    have := congrFun h2 j
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
    rw [this]
    simp [Pi.smul_apply, RCLike.real_smul_eq_coe_mul]
  have hle := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ρ).le_opNorm v
  rw [happ, norm_smul, hv1, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
  exact le_trans (le_abs_self _) hle

lemma trace_sq (ρ : Matrix n n ℂ) (hH : ρ.IsHermitian) :
    (ρ * ρ).trace = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) ^ 2 := by
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hD
  have e : ρ * ρ = U * (D * D) * star U := by
    rw [hspec]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hD,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [sq]

end mat

end R31

open R31 in
/-- **Lemma 3.1** (elementary Rényi bounds), arXiv:2609.18747v1, p. 7. Let `ρ` be a density matrix
of rank `q`. (i) `p ↦ H_p(ρ)` is nonincreasing on `[0, ∞]`; (ii) `H_p(ρ) ≤ log q` for every
`p ∈ [0, ∞]`; (iii) `H_p(ρ) ≥ H_2(ρ) = −log Tr(ρ²)` for every `0 ≤ p ≤ 2`. -/
theorem solution {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) :
    (∀ p p' : ℝ≥0∞, p ≤ p' → renyi p' ρ ≤ renyi p ρ) ∧
    (∀ p : ℝ≥0∞, renyi p ρ ≤ Real.log (ρ.rank : ℝ)) ∧
    (∀ p : ℝ≥0∞, p ≤ 2 → renyi 2 ρ ≤ renyi p ρ) ∧
    renyi 2 ρ = - Real.log (ρ * ρ).trace.re := by
  set hH := hρ.1.1 with hHdef
  set μ := hH.eigenvalues with hμdef
  set T := Finset.univ.filter (fun i => 0 < μ i) with hTdef
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => hρ.1.eigenvalues_nonneg i
  have hμ1 : ∑ i, μ i = 1 := eig_sum ρ hρ
  have hTpos : ∀ i ∈ T, 0 < μ i := fun i hi => (Finset.mem_filter.mp hi).2
  have hTsum : ∑ i ∈ T, μ i = 1 := by
    have h := sum_filter_pos ρ hρ (fun x => x) rfl
    rw [hTdef]
    exact h.trans hμ1
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hTsum
    exact zero_ne_one hTsum
  obtain ⟨i0, hi0⟩ := hTne
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ μ ⟨i0, Finset.mem_univ _⟩
  set L := μ imax with hLdef
  have hL : ∀ i ∈ T, μ i ≤ L := fun i _ => himax i (Finset.mem_univ _)
  have hL0 : 0 < L := lt_of_lt_of_le (hTpos i0 hi0) (hL i0 hi0)
  have hLop : L ≤ opNorm ρ := opNorm_ge ρ hH imax
  have hTne' : T.Nonempty := ⟨i0, hi0⟩
  set S := -(∑ i ∈ T, μ i * Real.log (μ i)) with hS
  -- the four regimes of `renyi`
  have hfilter : ∀ x : ℝ, (((spec ρ).filter (fun y => 0 < y)).map (fun y => y ^ x)).sum = FF T μ x := by
    intro x
    rw [spec_eq ρ hH, Multiset.filter_map, Multiset.map_map]
    unfold FF
    rw [Finset.sum_eq_multiset_sum, hTdef, Finset.filter_val]
    rfl
  have hfin : ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ 1 → p ≠ ⊤ → renyi p ρ = RR T μ p.toReal := by
    intro p h0 h1 htop
    unfold renyi
    rw [if_neg h0, if_neg h1, if_neg htop, hfilter]
    rfl
  have hzero : renyi 0 ρ = RR T μ 0 := by
    unfold renyi RR FF
    rw [if_pos rfl]
    simp only [Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, sub_zero, inv_one, one_mul]
    congr 1
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype, hTdef]
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact lt_of_le_of_ne (hμ0 i) (Ne.symm h)
    · intro h; exact h.ne'
  have hone : renyi 1 ρ = S := by
    unfold renyi
    rw [if_neg one_ne_zero, if_pos rfl, spec_eq ρ hH, Multiset.map_map]
    have : (Multiset.map (Real.negMulLog ∘ hH.eigenvalues) Finset.univ.val).sum =
        ∑ i, Real.negMulLog (μ i) := rfl
    rw [this, ← sum_filter_pos ρ hρ Real.negMulLog Real.negMulLog_zero, hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show -(μ i) * Real.log (μ i) = -(μ i * Real.log (μ i))
    ring
  have htop : renyi ⊤ ρ = -Real.log (opNorm ρ) := by
    unfold renyi
    rw [if_neg ENNReal.top_ne_zero, if_neg ENNReal.top_ne_one, if_pos rfl]
  have htopL : renyi ⊤ ρ ≤ -Real.log L := by
    rw [htop]
    have := Real.log_le_log hL0 hLop
    linarith
  -- a uniform description through real orders
  have hR : ∀ p : ℝ≥0∞, p ≠ 1 → p ≠ ⊤ → renyi p ρ = RR T μ p.toReal := by
    intro p h1 htp
    by_cases h0 : p = 0
    · rw [h0, hzero]; rfl
    · exact hfin p h0 h1 htp
  -- every order is at least `-log L`
  have hgeL : ∀ p : ℝ≥0∞, p ≠ ⊤ → -Real.log L ≤ renyi p ρ := by
    intro p htp
    by_cases h1 : p = 1
    · rw [h1, hone]; exact S_ge_max T μ hTpos hTne' hTsum L hL
    · rw [hR p h1 htp]
      rcases lt_or_gt_of_ne (show p.toReal ≠ 1 from fun h => h1 (by
        rw [← ENNReal.ofReal_toReal htp, h, ENNReal.ofReal_one])) with hlt | hgt
      · exact le_trans (S_ge_max T μ hTpos hTne' hTsum L hL) (RR_ge_S T μ hTpos hTne' hTsum _ hlt)
      · exact RR_ge_max T μ hTpos hTne' hTsum L hL _ hgt
  -- monotonicity
  have hmono : ∀ p p' : ℝ≥0∞, p ≤ p' → renyi p' ρ ≤ renyi p ρ := by
    intro p p' hpp'
    by_cases htp' : p' = ⊤
    · rw [htp']
      by_cases htp : p = ⊤
      · rw [htp]
      · exact le_trans htopL (hgeL p htp)
    have htp : p ≠ ⊤ := ne_top_of_le_ne_top htp' hpp'
    have hx : p.toReal ≤ p'.toReal := ENNReal.toReal_mono htp' hpp'
    have hne1 : ∀ q : ℝ≥0∞, q ≠ ⊤ → q ≠ 1 → q.toReal ≠ 1 := by
      intro q hq h1 h
      apply h1
      rw [← ENNReal.ofReal_toReal hq, h, ENNReal.ofReal_one]
    by_cases h1' : p' = 1
    · by_cases h1 : p = 1
      · rw [h1, h1']
      · rw [h1', hone, hR p h1 htp]
        have : p.toReal < 1 := by
          have := hx
          rw [h1'] at this
          simp at this
          exact lt_of_le_of_ne this (hne1 p htp h1)
        exact RR_ge_S T μ hTpos hTne' hTsum _ this
    · by_cases h1 : p = 1
      · rw [h1, hone, hR p' h1' htp']
        have : 1 < p'.toReal := by
          have := hx
          rw [h1] at this
          simp at this
          exact lt_of_le_of_ne this (Ne.symm (hne1 p' htp' h1'))
        exact RR_le_S T μ hTpos hTne' hTsum _ this
      · rw [hR p h1 htp, hR p' h1' htp']
        exact RR_anti T μ hTpos hTne' hTsum _ _ hx (hne1 p htp h1) (hne1 p' htp' h1')
  refine ⟨hmono, fun p => ?_, fun p hp => hmono p 2 hp, ?_⟩
  · have := hmono 0 p bot_le
    rw [hzero] at this
    have e : RR T μ 0 = Real.log (ρ.rank : ℝ) := by
      rw [← hzero]
      unfold renyi
      rw [if_pos rfl]
    linarith
  · rw [hR 2 (by norm_num) (by norm_num)]
    unfold RR
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hF : FF T μ 2 = (ρ * ρ).trace.re := by
      rw [trace_sq ρ hH]
      unfold FF
      have : ∀ i, μ i ^ (2 : ℝ) = μ i ^ 2 := fun i => by norm_cast
      simp_rw [this]
      rw [hTdef, sum_filter_pos ρ hρ (fun x => x ^ 2) (by norm_num)]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      norm_cast
    rw [hF]
    norm_num
