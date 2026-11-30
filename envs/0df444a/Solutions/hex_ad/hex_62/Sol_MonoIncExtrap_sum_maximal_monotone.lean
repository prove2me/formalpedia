-- Prove2me | solution 1 for MonoIncExtrap.sum_maximal_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T05:59:58.192901+00:00
-- url     : https://prove2.me/submissions/80780acf-76e2-45ca-97ef-7d80559561f7


import Definitions.hex_24.hex_75.Def_MonoIncExtrap_Setting
import Theorems.hex_8e.hex_45.Thm_DouglasRachfordPPA_GenDR_resolvent_single_valued_full_domain

open InnerProductSpace ThreeOpSplitting.Convergence DouglasRachfordPPA.GenDR MonoIncExtrap
open scoped NNReal

private theorem resolvent_lipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : H → Set H} (hB : IsMonotoneOp B) {c : ℝ} (hc : 0 < c)
    {J : H → H} (hJ : IsResolvent c B J) (x y : H) :
    ‖J x - J y‖ ≤ ‖x - y‖ := by
  have hmono := hB (J x) (J y) _ _ (hJ x) (hJ y)
  rw [← smul_sub, show x - J x - (y - J y) = (x - y) - (J x - J y) by abel,
    real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq] at hmono
  have h := nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hc)
  have hb := real_inner_le_norm (J x - J y) (x - y)
  by_contra! hlt
  nlinarith only [h, hb, mul_pos ((norm_nonneg (x - y)).trans_lt hlt) (sub_pos.mpr hlt)]

private theorem resolvent_at_graph {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : H → Set H} (hB : IsMonotoneOp B) {c : ℝ} (hc : 0 < c)
    {J : H → H} (hJ : IsResolvent c B J) {x b : H} (hb : b ∈ B x) :
    J (x + c • b) = x := by
  set w := x + c • b
  have hmono := hB (J w) x _ _ (hJ w) hb
  have hv : c⁻¹ • (w - J w) - b = -(c⁻¹ • (J w - x)) := by
    calc
      _ = c⁻¹ • (w - J w - c • b) := by
        rw [smul_sub c⁻¹ (w - J w) (c • b), smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      _ = _ := by rw [show w - J w - c • b = -(J w - x) by dsimp [w]; abel, smul_neg]
  rw [hv, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hmono
  by_contra hne
  have hp := mul_pos (inv_pos.mpr hc) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith

private theorem forward_contraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (F : H → H) (a : H) {L c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hscale : c * (L + 1) ^ 2 = 1)
    (hmon : IsMonotoneOn F K) (hlip : IsLipschitzOn F K L)
    {x y : H} (hx : x ∈ K) (hy : y ∈ K) :
    ‖(x - c • (F x + x - a)) - (y - c • (F y + y - a))‖ ≤ (1 - c / 2) * ‖x - y‖ := by
  have hG : (F x + x - a) - (F y + y - a) = (F x - F y) + (x - y) := by abel
  rw [show (x - c • (F x + x - a)) - (y - c • (F y + y - a)) =
    (x - y) - c • ((F x + x - a) - (F y + y - a)) by
      rw [smul_sub c (F x + x - a) (F y + y - a)]
      abel, hG]
  let d := x - y
  let v := (F x - F y) + (x - y)
  change ‖d - c • v‖ ≤ (1 - c / 2) * ‖d‖
  have hvBound : ‖v‖ ≤ (L + 1) * ‖d‖ := by
    calc
      _ ≤ ‖F x - F y‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hlip x hx y hy]
  have hvInner : ‖d‖ ^ 2 ≤ ⟪d, v⟫_ℝ := by
    have h := hmon x hx y hy
    rw [real_inner_comm] at h
    change _ ≤ ⟪x - y, (F x - F y) + (x - y)⟫_ℝ
    rw [inner_add_right, real_inner_self_eq_norm_sq]
    linarith only [h]
  have hsq : ‖d - c • v‖ ^ 2 ≤ ((1 - c / 2) * ‖d‖) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hinner := mul_le_mul_of_nonneg_left hvInner hc.le
    have hnorm := mul_le_mul_of_nonneg_left hvBound hc.le
    have hnorm2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) hnorm 2
    calc
      _ ≤ ‖d‖ ^ 2 - 2 * (c * ‖d‖ ^ 2) + (c * ((L + 1) * ‖d‖)) ^ 2 := by
        linarith only [hinner, hnorm2]
      _ = (1 - c) * ‖d‖ ^ 2 := by
        linear_combination (c * ‖d‖ ^ 2) * hscale
      _ ≤ _ := by nlinarith only [sq_nonneg (c * ‖d‖)]
  exact le_of_pow_le_pow_left₀ (by positivity : (2 : ℕ) ≠ 0)
    (mul_nonneg (by linarith) (norm_nonneg d)) hsq

private theorem sum_range {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {μ : ℝ}
    (h : Assumption1 F B μ) (a : EuclideanSpace ℝ (Fin n)) :
    ∃ y : EuclideanSpace ℝ (Fin n), a - y ∈ sumOp F B y := by
  let H := EuclideanSpace ℝ (Fin n)
  obtain ⟨x₀, b₀, hb₀⟩ := h.dom_nonempty
  let G (x : H) := F x + x - a
  let R := 2 * ‖G x₀ + b₀‖
  let K : Set H := Metric.closedBall x₀ R ∩ closure (dom B)
  have hK : IsClosed K := Metric.isClosed_closedBall.inter isClosed_closure
  have hcompact : IsCompact K := (isCompact_closedBall x₀ R).inter_right isClosed_closure
  have hsub : K ⊆ closure (dom B) := Set.inter_subset_right
  obtain ⟨L, hL, hLK⟩ := h.locally_lipschitz K hsub hcompact
  let c : ℝ := ((L + 1) ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply inv_le_one_of_one_le₀
    nlinarith only [hL, sq_nonneg L]
  have hscale : c * (L + 1) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨J, hJ, _⟩ := (resolvent_single_valued_full_domain c hc B).2.2 h.maximal
  let V (x : H) := x - c • G x
  let T (x : H) := J (V x)
  have hx₀ : x₀ ∈ K := ⟨Metric.mem_closedBall_self (by positivity), subset_closure ⟨b₀, hb₀⟩⟩
  have hTlip (x : H) (hx : x ∈ K) (y : H) (hy : y ∈ K) :
      ‖T x - T y‖ ≤ (1 - c / 2) * ‖x - y‖ :=
    (resolvent_lipschitz h.maximal.1 hc hJ (V x) (V y)).trans
      (forward_contraction K F a hc hc1 hscale
        (fun x hx y hy => h.monotone x (hsub hx) y (hsub hy)) hLK hx hy)
  have hTcenter : ‖T x₀ - x₀‖ ≤ c * ‖G x₀ + b₀‖ := by
    have hj := resolvent_at_graph h.maximal.1 hc hJ hb₀
    calc
      ‖T x₀ - x₀‖ = ‖J (V x₀) - J (x₀ + c • b₀)‖ := by rw [hj]
      _ ≤ ‖V x₀ - (x₀ + c • b₀)‖ := resolvent_lipschitz h.maximal.1 hc hJ _ _
      _ = _ := by
        rw [show V x₀ - (x₀ + c • b₀) = -(c • (G x₀ + b₀)) by
          dsimp [V]; rw [smul_add]; abel, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hTK (x : H) (hx : x ∈ K) : T x ∈ K := by
    refine ⟨?_, subset_closure ⟨_, hJ (V x)⟩⟩
    have hd : ‖x - x₀‖ ≤ R := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hx.1
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖T x - x₀‖ = ‖(T x - T x₀) + (T x₀ - x₀)‖ := by congr 1; abel
      _ ≤ ‖T x - T x₀‖ + ‖T x₀ - x₀‖ := norm_add_le _ _
      _ ≤ (1 - c / 2) * R + c * ‖G x₀ + b₀‖ :=
        add_le_add ((hTlip x hx x₀ hx₀).trans (mul_le_mul_of_nonneg_left hd (by linarith))) hTcenter
      _ = R := by dsimp [R]; ring
  let T' (x : K) : K := ⟨T x, hTK x x.property⟩
  let k : ℝ≥0 := ⟨1 - c / 2, by linarith⟩
  have hcontract : ContractingWith k T' := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · change (1 - c / 2 : ℝ) < 1
      linarith
    · change dist (T (x : H)) (T (y : H)) ≤ (1 - c / 2) * dist (x : H) (y : H)
      rw [dist_eq_norm (T (x : H)) (T (y : H)), dist_eq_norm (x : H) (y : H)]
      exact hTlip x x.property y y.property
  letI : CompleteSpace K := hK.completeSpace_coe
  letI : Nonempty K := ⟨⟨x₀, hx₀⟩⟩
  let y := ContractingWith.fixedPoint T' hcontract
  have hy : T (y : H) = y := congrArg Subtype.val hcontract.fixedPoint_isFixedPt
  have hmem := hJ (V y)
  change c⁻¹ • (V y - T y) ∈ B (T y) at hmem
  rw [hy, show V y - (y : H) = -(c • G y) by dsimp [V]; abel,
    smul_neg, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hmem
  exact ⟨y, -G y, hmem, by dsimp [G]; abel⟩

theorem solution {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {μ : ℝ}
    (h : Assumption1 F B μ) : IsMaximalMonotone (sumOp F B) := by
  refine ⟨?_, ?_⟩
  · intro x y u v hu hv
    have hx : x ∈ dom B := by obtain ⟨b, hb, _⟩ := hu; exact ⟨b, hb⟩
    have hy : y ∈ dom B := by obtain ⟨b, hb, _⟩ := hv; exact ⟨b, hb⟩
    rw [real_inner_comm]
    exact (mul_nonneg h.μ_nonneg (sq_nonneg _)).trans (h.strong x hx y hy u hu v hv)
  · intro A hA hsub
    funext x
    apply Set.Subset.antisymm _ (hsub x)
    intro u hu
    obtain ⟨y, hy⟩ := sum_range h (x + u)
    have hm := hA x y u ((x + u) - y) hu (hsub y hy)
    rw [show u - (x + u - y) = -(x - y) by abel,
      inner_neg_right, real_inner_self_eq_norm_sq] at hm
    have he : x = y := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
    subst y
    simpa only [add_sub_cancel_left] using hy

