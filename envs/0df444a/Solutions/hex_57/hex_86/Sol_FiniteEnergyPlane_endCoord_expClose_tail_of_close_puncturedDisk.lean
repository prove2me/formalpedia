-- Prove2me | solution 1 for FiniteEnergyPlane.endCoord_expClose_tail_of_close_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T08:05:41.188024+00:00
-- url     : https://prove2.me/submissions/976863fe-6a83-4d1c-a7b9-6ad33ec633f0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Theorems.hex_57.hex_1d.Thm_FiniteEnergyPlane_exists_iteratedFDeriv_sub_trivialCylinder_le
import Theorems.hex_22.hex_cc.Thm_FiniteEnergyPlane_crEquations_aCoord_proj
import Theorems.hex_11.hex_f3.Thm_FiniteEnergyPlane_exists_uniform_expDecay_fderiv_sub_trivialCylinder
import Theorems.hex_f8.hex_7c.Thm_FiniteEnergyPlane_exists_uniform_tame_of_contDiff_family
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_e1.hex_3f.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.hex_5f.hex_bb.Thm_DbarRegularity_exists_bound_iteratedFDeriv_prodMk_of_isCompact
import Theorems.hex_64.hex_11.Thm_FiniteEnergyPlane_exists_dist_cylEndAt_le_of_close
import Theorems.hex_06.hex_90.Thm_FiniteEnergyPlane_exists_shift_expClose_of_expDecay_fderiv
import Theorems.hex_d5.hex_49.Thm_FiniteEnergyPlane_exists_pos_closedBall_subset_ball_of_finset



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

noncomputable section

/-- The real-linear map `q ↦ -2π (q.1 + i q.2)`. -/
def midLc : ℝ × ℝ →L[ℝ] ℂ :=
  (-(2 * π : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem midLc_apply (q : ℝ × ℝ) : midLc q = -(2 * π : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) := by
  simp [midLc]
  ring

theorem midLc_add (q c : ℝ × ℝ) :
    Complex.exp (midLc (q + c)) = Complex.exp (midLc q) * Complex.exp (midLc c) := by
  rw [map_add, Complex.exp_add]

theorem mid_cyl_eq (z : ℂ) (q : ℝ × ℝ) :
    cylEndAt z q.1 q.2 = z + Complex.exp (midLc q) := by
  rw [midLc_apply]
  simp only [cylEndAt, cwLoop]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mid_norm_cyl (q : ℝ × ℝ) : ‖Complex.exp (midLc q)‖ = Real.exp (-(2 * π * q.1)) := by
  rw [Complex.norm_exp, midLc_apply]
  congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
  norm_num

theorem mid_hasFDerivAt_cyl (z : ℂ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => z + Complex.exp (midLc q))
      (Complex.exp (midLc q) • midLc) q := by
  have h := (midLc.hasFDerivAt (x := q)).cexp
  simpa using h.const_add z

theorem mid_fderiv_endCoord (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ)
    (hd : DifferentiableAt ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))) :
    fderiv ℝ (endCoord H u z) q =
      (fderiv ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))).comp
        (Complex.exp (midLc q) • midLc) := by
  have he : endCoord H u z = (fun y => symplCoord H (u y)) ∘
      (fun q : ℝ × ℝ => z + Complex.exp (midLc q)) := by
    funext q'
    simp only [endCoord, Function.comp_apply, mid_cyl_eq]
  rw [he]
  exact (hd.hasFDerivAt.comp q (mid_hasFDerivAt_cyl z q)).fderiv

theorem mid_endCoord_eq (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ) :
    endCoord H u z q = symplCoord H (u (z + Complex.exp (midLc q))) := by
  simp only [endCoord, mid_cyl_eq]

/-- `y ↦ (aCoord y, proj y)` is smooth on `y ≠ 0` and inverted by `(a, x) ↦ e^{2a} x`. -/
theorem mid_symplCoord (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ContDiffOn ℝ ∞ (symplCoord H) {y | y ≠ 0} ∧
      ∀ y : V 1, y ≠ 0 → Real.exp (2 * (symplCoord H y).1) • (symplCoord H y).2 = y := by
  obtain ⟨-, hp, ha, hrep, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  refine ⟨ha.prodMk hp, fun y hy => ?_⟩
  exact ((hrep y hy).2).symm

theorem mid_continuous_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous fun x : (ℂ →L[ℝ] F) × ℂ => x.1.comp (x.2 • midLc) :=
  continuous_fst.clm_comp (continuous_snd.smul continuous_const)

end

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

theorem deep_periodic_shift {H : V 1 → ℝ} (P : ReebOrbit H) (c : ℝ) :
    ∃ c' ∈ Icc (0:ℝ) P.T, ∀ y, P.x (y + c) = P.x (y + c') := by
  have hp : Function.Periodic P.x P.T := P.periodic
  refine ⟨c - ⌊c / P.T⌋ * P.T, ⟨?_, ?_⟩, fun y => ?_⟩
  · have := (le_div_iff₀ P.T_pos).1 (Int.floor_le (c / P.T)); linarith
  · have := (div_lt_iff₀ P.T_pos).1 (Int.lt_floor_add_one (c / P.T)); nlinarith
  · rw [← hp.sub_int_mul_eq ⌊c / P.T⌋ (x := y + c)]
    congr 1; ring

theorem deep_triv_bound (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) :
    ∃ M : ℝ, ∀ k ∈ Finset.Icc 1 3, ∀ d c : ℝ,
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => (-P.T * q.1 + d, P.x (-P.T * q.2 + c))) 0‖ ≤ M := by
  have hx := ReebOrbit.contDiff_x H hH P
  set f : ℝ × (ℝ × ℝ) → ℝ × V 1 := fun y => (-P.T * y.2.1, P.x (-P.T * y.2.2 + y.1)) with hf
  have hfs : ContDiff ℝ ∞ f := by
    refine ContDiff.prodMk ?_ (hx.comp ?_) <;> fun_prop
  obtain ⟨δ, hδ, M, hM⟩ := DbarRegularity.exists_bound_iteratedFDeriv_prodMk_of_isCompact
    (univ : Set (ℝ × (ℝ × ℝ))) isOpen_univ 3 f ((contDiff_infty.1 hfs 3).contDiffOn)
    (Icc 0 P.T) isCompact_Icc (0 : ℝ × ℝ) (fun _ _ => trivial)
  refine ⟨M, fun k hk d c => ?_⟩
  obtain ⟨hk1, hk3⟩ := Finset.mem_Icc.1 hk
  obtain ⟨c', hc', hcc⟩ := deep_periodic_shift P c
  have heq : (fun q : ℝ × ℝ => (-P.T * q.1 + d, P.x (-P.T * q.2 + c))) =
      (fun q => f (c', q)) + fun _ => ((d, 0) : ℝ × V 1) := by
    funext q
    simp [hf, hcc]
  have h1 : ContDiff ℝ k (fun q => f (c', q)) :=
    (hfs.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast le_top)
  rw [heq, iteratedFDeriv_add_apply h1.contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega)]
  simpa using hM c' hc' 0 (mem_ball_self hδ) k hk3

/-- The end at `(s, t)` read in the window `ζ ↦ z + e^{-2π(s + it + ζ)}`. -/
noncomputable def deepU (u : ℂ → V 1) (z : ℂ) (a : ℝ × ℝ) (ζ : ℂ) : V 1 :=
  u (z + Complex.exp (midLc a) * Complex.exp (-(2 * π : ℂ) * ζ))

theorem deepU_eq (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (a q : ℝ × ℝ) :
    symplCoord H (deepU u z a ⟨q.1, q.2⟩) = endCoord H u z (q + a) := by
  rw [mid_endCoord_eq, midLc_add, deepU, midLc_apply q, mul_comm (Complex.exp (midLc a))]
  congr 5
  rw [Complex.mk_eq_add_mul_I]; ring

theorem deep_W (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (P : ReebOrbit H) (hP : P.IsNondegenerate) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ K b : ℝ, 0 < b ∧ ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < b →
      ∀ (z : ℂ) (u : ℂ → V 1) (r d c S₀ : ℝ), Real.exp (-(2 * π * S₀)) ≤ r →
      ContDiffOn ℝ ∞ u (ball z r \ {z}) → (∀ w ∈ ball z r \ {z}, u w ≠ 0) →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball z r \ {z}) u →
      (∀ s > S₀, ∀ t : ℝ, dist (endCoord H u z (s, t)) (-P.T * s + d, P.x (-P.T * t + c)) ≤ b) →
      ContDiffOn ℝ ∞ (endCoord H u z) (Ioi (S₀ + 1) ×ˢ univ) ∧
        ∀ s > S₀ + 1, ∀ t : ℝ, endCoord H u z (s, t + 1) = endCoord H u z (s, t) ∧
          H (endCoord H u z (s, t)).2 = 1 ∧
          ‖fderiv ℝ (endCoord H u z) (s, t) (1, 0) - (-P.T, 0)‖ ≤
            K * Real.exp (-(μ * (s - (S₀ + 1)))) ∧
          ‖fderiv ℝ (endCoord H u z) (s, t) (0, 1) -
            (0, (-P.T) • reeb H (endCoord H u z (s, t)).2)‖ ≤
            K * Real.exp (-(μ * (s - (S₀ + 1)))) := by
  obtain ⟨m, BJ, b₁, hm, hb₁, htame⟩ :=
    exists_uniform_tame_of_contDiff_family H hH J hsmooth p₀ (hcomp p₀ hp₀)
  obtain ⟨M, hM⟩ := deep_triv_bound H hH P
  obtain ⟨θ, hθ, μ, hμ, K, hdec⟩ :=
    exists_uniform_expDecay_fderiv_sub_trivialCylinder H hH P hP m (max BJ (M + 1)) hm
  choose bk hbk hwin using fun k : ℕ => exists_iteratedFDeriv_sub_trivialCylinder_le H hH J δ hcomp
    hsmooth p₀ hp₀ P k (min θ 1) (lt_min hθ one_pos)
  refine ⟨μ, hμ, K, min (min b₁ θ) (min (bk 1) (min (bk 2) (bk 3))),
    lt_min (lt_min hb₁ hθ) (lt_min (hbk 1) (lt_min (hbk 2) (hbk 3))), ?_⟩
  intro p hp hpp z u r d c S₀ hr hu hne hhol hclose
  have hb : ∀ k ∈ Finset.Icc 1 3,
      min (min b₁ θ) (min (bk 1) (min (bk 2) (bk 3))) ≤ bk k := by
    intro k hk
    obtain ⟨h1, h3⟩ := Finset.mem_Icc.1 hk
    interval_cases k <;> simp
  set v := endCoord H u z with hv
  have hJp := hcomp p hp
  obtain ⟨hac, -, -, hrep, -⟩ := jtilde_isAlmostComplexOn H hH (J p) hJp
  obtain ⟨hsc, -⟩ := mid_symplCoord H hH (J p) hJp
  have hO : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  have hΩ : IsOpen (ball z r \ {z}) := isOpen_ball.sdiff isClosed_singleton
  have hmem : ∀ (a : ℝ × ℝ) (ζ : ℂ), S₀ < a.1 + ζ.re →
      z + Complex.exp (midLc a) * Complex.exp (-(2 * π : ℂ) * ζ) ∈ ball z r \ {z} := by
    intro a ζ h
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, mid_norm_cyl, Complex.norm_exp,
        ← Real.exp_add]
      refine lt_of_lt_of_le (Real.exp_lt_exp.2 ?_) hr
      have : (-(2 * π : ℂ) * ζ).re = -(2 * π * ζ.re) := by simp
      rw [this]; nlinarith [Real.pi_pos]
    · simp [Complex.exp_ne_zero]
  have hUs : ∀ a : ℝ × ℝ, S₀ + 1 < a.1 → ContDiffOn ℝ ∞ (deepU u z a) (ball 0 1) ∧
      (∀ ζ ∈ ball (0:ℂ) 1, deepU u z a ζ ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) (deepU u z a) := by
    intro a ha
    have hm' : ∀ ζ ∈ ball (0:ℂ) 1, z + Complex.exp (midLc a) * Complex.exp (-(2 * π : ℂ) * ζ) ∈
        ball z r \ {z} := by
      intro ζ hζ
      refine hmem a ζ ?_
      have := (abs_le.1 (Complex.abs_re_le_norm ζ)).1
      rw [mem_ball_zero_iff] at hζ; linarith
    refine ⟨hu.comp ?_ hm', fun ζ hζ => hne _ (hm' ζ hζ), ?_⟩
    · have : ContDiff ℂ ∞ (fun ζ : ℂ => z + Complex.exp (midLc a) * Complex.exp (-(2 * π : ℂ) * ζ)) := by
        fun_prop
      exact (this.restrict_scalars ℝ).contDiffOn
    · refine isJHolomorphicOn_comp_of_differentiableAt _ _ _ u hhol
        (fun w hw => hac.2.2 _ (hne w hw)) _ (fun ζ hζ => ⟨by fun_prop, hm' ζ hζ⟩)
  have hvq : ∀ a : ℝ × ℝ, (fun q => v (q + a)) =
      fun q : ℝ × ℝ => symplCoord H (deepU u z a ⟨q.1, q.2⟩) := fun a => by
    funext q; rw [deepU_eq]
  set L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap with hL
  have hLa : ∀ q : ℝ × ℝ, L q = ⟨q.1, q.2⟩ := fun q => by
    apply Complex.ext <;> simp [hL]
  have hscU : ∀ a : ℝ × ℝ, S₀ + 1 < a.1 →
      ContDiffOn ℝ ∞ (fun ζ => symplCoord H (deepU u z a ζ)) (ball 0 1) := fun a ha =>
    hsc.comp (hUs a ha).1 (hUs a ha).2.1
  have hvs : ContDiffOn ℝ ∞ v (Ioi (S₀ + 1) ×ˢ univ) := by
    intro a ha
    have h1 : ContDiffAt ℝ ∞ (fun ζ => symplCoord H (deepU u z a ζ)) (L 0) := by
      rw [map_zero]
      exact (hscU a ha.1).contDiffAt (ball_mem_nhds _ one_pos)
    have h2 : ContDiffAt ℝ ∞ (fun q => v (q + a)) 0 := by
      rw [hvq a]
      have := h1.comp (0 : ℝ × ℝ) L.contDiff.contDiffAt
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      simp [hLa]
    have h3 : ContDiffAt ℝ ∞ (fun q => v (q - a + a)) a := by
      have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q - a) a := by fun_prop
      have h2' : ContDiffAt ℝ ∞ (fun q => v (q + a)) (a - a) := by rw [sub_self]; exact h2
      exact ContDiffAt.comp (g := fun q => v (q + a)) (f := fun q : ℝ × ℝ => q - a) a h2' hs
    simp only [sub_add_cancel] at h3
    exact h3.contDiffWithinAt
  have hiter : ∀ (k : ℕ) (a : ℝ × ℝ), iteratedFDeriv ℝ k v a =
      iteratedFDeriv ℝ k (fun q => v (q + a)) 0 := fun k a => by
    rw [iteratedFDeriv_comp_add_right, zero_add]
  have htrivs : ∀ d c : ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => (-P.T * q.1 + d, P.x (-P.T * q.2 + c))) := by
    intro d c
    refine ContDiff.prodMk (by fun_prop) ((ReebOrbit.contDiff_x H hH P).comp (by fun_prop))
  have hwina : ∀ k ∈ Finset.Icc 1 3, ∀ a : ℝ × ℝ, S₀ + 1 < a.1 →
      ‖iteratedFDeriv ℝ k (fun q => v (q + a) -
        (-P.T * q.1 + (d - P.T * a.1), P.x (-P.T * q.2 + (c - P.T * a.2)))) 0‖ ≤ min θ 1 := by
    intro k hk a ha
    have hv' : ∀ q : ℝ × ℝ, v (q + a) = symplCoord H (deepU u z a ⟨q.1, q.2⟩) := fun q =>
      congrFun (hvq a) q
    simp only [hv']
    refine hwin k p hp (hpp.trans_le (hb k hk)) (deepU u z a) (d - P.T * a.1) (c - P.T * a.2)
      (hUs a ha).1 (hUs a ha).2.1 (hUs a ha).2.2 fun ζ hζ => ?_
    have h1 := hclose (ζ.re + a.1) (by
      have := (abs_le.1 (Complex.abs_re_le_norm ζ)).1
      rw [mem_ball_zero_iff] at hζ; linarith) (ζ.im + a.2)
    have h2 := deepU_eq H u z a (ζ.re, ζ.im)
    simp only [Complex.eta] at h2
    rw [h2]
    refine le_trans (le_of_eq ?_) (h1.trans (hb k hk))
    congr 1
    refine Prod.ext ?_ ?_
    · show -P.T * ζ.re + (d - P.T * a.1) = -P.T * (ζ.re + a.1) + d
      ring
    · show P.x _ = P.x _
      congr 1; ring
  have hvat : ∀ a : ℝ × ℝ, S₀ + 1 < a.1 → ContDiffAt ℝ ∞ (fun q => v (q + a)) 0 := by
    intro a ha
    have : ContDiffAt ℝ ∞ v (0 + a) := by
      rw [zero_add]
      exact hvs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ha, trivial⟩)
    have h' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q + a) 0 := by fun_prop
    exact ContDiffAt.comp (g := v) (f := fun q : ℝ × ℝ => q + a) (0 : ℝ × ℝ) this h'
  have hfd0 : ∀ a : ℝ × ℝ, fderiv ℝ v a = fderiv ℝ (fun q => v (q + a)) 0 := fun a => by
    rw [fderiv_comp_add_right, zero_add]
  have hper : ∀ s t : ℝ, v (s, t + 1) = v (s, t) := by
    intro s t
    have : midLc (s, t + 1) = midLc (s, t) - 2 * π * Complex.I := by
      rw [midLc_apply, midLc_apply]; push_cast; ring
    rw [hv, mid_endCoord_eq, mid_endCoord_eq, this, Complex.exp_periodic.sub_eq]
  have hH1 : ∀ s > S₀ + 1, ∀ t : ℝ, H (v (s, t)).2 = 1 := by
    intro s hs t
    have h := deepU_eq H u z (s, t) 0
    rw [zero_add] at h
    rw [hv, ← h]
    exact (hrep _ ((hUs (s, t) hs).2.1 _ (by
      have : (⟨(0:ℝ×ℝ).1, (0:ℝ×ℝ).2⟩ : ℂ) = 0 := rfl
      rw [this]; exact mem_ball_self one_pos))).1
  refine ⟨hvs, fun s hs t => ⟨hper s t, hH1 s hs t, ?_⟩⟩
  refine hdec (J p) (fun x hx y hy => ?_) (S₀ + 1) v hvs (fun s hs t => ⟨hper s t, hH1 s hs t, ?_⟩)
    (fun s hs => ⟨c, fun t => ?_⟩) s hs t
  · obtain ⟨h1, h2⟩ := htame p (hpp.trans_le ((min_le_left _ _).trans (min_le_left _ _))) x hx y hy
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  · have hU := hUs (s, t) hs
    have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
    have hUd : DifferentiableAt ℝ (deepU u z (s, t)) 0 := (hU.2.2 0 h0).1
    obtain ⟨c1, c2, c3⟩ := crEquations_aCoord_proj H hH (J p) hJp (deepU u z (s, t)) 0 hUd
      (hU.2.1 0 h0) (hU.2.2 0 h0).2
    have hG : DifferentiableAt ℝ (fun ζ => symplCoord H (deepU u z (s, t) ζ)) 0 :=
      ((hscU (s, t) hs).contDiffAt (ball_mem_nhds _ one_pos)).differentiableAt (by simp)
    have hfv : fderiv ℝ v (s, t) =
        (fderiv ℝ (fun ζ => symplCoord H (deepU u z (s, t) ζ)) 0).comp L := by
      rw [hfd0, hvq]
      have hG' : HasFDerivAt (fun ζ => symplCoord H (deepU u z (s, t) ζ))
          (fderiv ℝ (fun ζ => symplCoord H (deepU u z (s, t) ζ)) 0) (L 0) := by
        rw [map_zero]; exact hG.hasFDerivAt
      have := (hG'.comp (0 : ℝ × ℝ) L.hasFDerivAt).fderiv
      rw [← this]
      congr 1
    have hL1 : L (1, 0) = 1 := by rw [hLa]; rfl
    have hL2 : L (0, 1) = Complex.I := by rw [hLa]; rfl
    have hval : v (s, t) = symplCoord H (deepU u z (s, t) 0) := by
      have h := deepU_eq H u z (s, t) 0
      rw [zero_add] at h
      exact h.symm
    have hg1 : ∀ ξ : ℂ, (fderiv ℝ (fun ζ => symplCoord H (deepU u z (s, t) ζ)) 0 ξ).1 =
        fderiv ℝ (fun ζ => aCoord H (deepU u z (s, t) ζ)) 0 ξ := fun ξ => by
      have := (hG.hasFDerivAt.fst).fderiv
      simp only [symplCoord] at this ⊢
      rw [this]; rfl
    have hg2 : ∀ ξ : ℂ, (fderiv ℝ (fun ζ => symplCoord H (deepU u z (s, t) ζ)) 0 ξ).2 =
        fderiv ℝ (fun ζ => proj H (deepU u z (s, t) ζ)) 0 ξ := fun ξ => by
      have := (hG.hasFDerivAt.snd).fderiv
      simp only [symplCoord] at this ⊢
      rw [this]; rfl
    simp only [hfv, hval, ContinuousLinearMap.comp_apply, hL1, hL2, hg1, hg2]
    refine ⟨c1, c2, c3, fun k hk => ?_⟩
    have h1 := hwina k hk (s, t) hs
    rw [hiter]
    have hk' : ContDiffAt ℝ k (fun q => v (q + (s, t))) 0 :=
      (hvat (s, t) hs).of_le (by exact_mod_cast le_top)
    have ht' := ((htrivs (d - P.T * s) (c - P.T * t)).of_le
      (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ ∞)).contDiffAt (x := (0 : ℝ × ℝ))
    have hsub : iteratedFDeriv ℝ k (fun q => v (q + (s, t)) -
        (-P.T * q.1 + (d - P.T * s), P.x (-P.T * q.2 + (c - P.T * t)))) 0 =
        iteratedFDeriv ℝ k (fun q => v (q + (s, t))) 0 - iteratedFDeriv ℝ k
          (fun q : ℝ × ℝ => (-P.T * q.1 + (d - P.T * s), P.x (-P.T * q.2 + (c - P.T * t)))) 0 :=
      iteratedFDeriv_sub_apply hk' ht'
    have h2 := hM k hk (d - P.T * s) (c - P.T * t)
    simp only at h1
    rw [hsub] at h1
    have h3 := norm_le_norm_add_norm_sub' (iteratedFDeriv ℝ k (fun q => v (q + (s, t))) 0)
      (iteratedFDeriv ℝ k
          (fun q : ℝ × ℝ => (-P.T * q.1 + (d - P.T * s), P.x (-P.T * q.2 + (c - P.T * t)))) 0)
    have h4 := min_le_right θ 1
    exact le_trans (by linarith) (le_max_right _ _)
  · refine ⟨?_, ?_⟩
    · have h1 := hclose s (by linarith) t
      rw [dist_eq_norm] at h1
      have h2 := (norm_snd_le (endCoord H u z (s, t) - (-P.T * s + d, P.x (-P.T * t + c)))).trans h1
      exact h2.trans ((min_le_left _ _).trans (min_le_right _ _))
    · have h1 := hwina 1 (by simp) (s, t) hs
      rw [norm_iteratedFDeriv_one] at h1
      have hk' := (hvat (s, t) hs).differentiableAt (by simp)
      have ht' := ((htrivs (d - P.T * s) (c - P.T * t)).differentiable (by simp)) 0
      have hsub := (hk'.hasFDerivAt.sub ht'.hasFDerivAt).fderiv
      have hx1 : HasDerivAt (fun y : ℝ => P.x (-P.T * y + (c - P.T * t)))
          ((-P.T) • reeb H (P.x (-P.T * t + c))) 0 := by
        have e1 : HasDerivAt (fun y : ℝ => -P.T * y + (c - P.T * t)) (-P.T) 0 := by
          simpa using ((hasDerivAt_id (0:ℝ)).const_mul (-P.T)).add_const (c - P.T * t)
        have e2 := (P.hasDerivAt (-P.T * 0 + (c - P.T * t))).scomp (0:ℝ) e1
        have e3 : -P.T * 0 + (c - P.T * t) = -P.T * t + c := by ring
        rw [e3] at e2
        exact e2
      have hx2 : (fderiv ℝ (fun q : ℝ × ℝ =>
          (-P.T * q.1 + (d - P.T * s), P.x (-P.T * q.2 + (c - P.T * t)))) 0 (0, 1)).2 =
          (-P.T) • reeb H (P.x (-P.T * t + c)) := by
        have e5 : HasDerivAt (fun y : ℝ => ((0:ℝ), y)) ((0:ℝ), (1:ℝ)) 0 :=
          (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
        have e4 := HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => ((0:ℝ), y)) (0:ℝ)
          ht'.hasFDerivAt.snd e5
        exact e4.unique hx1
      rw [hfd0, ← hx2]
      have h5 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fun q => v (q + (s, t)) -
        (-P.T * q.1 + (d - P.T * s), P.x (-P.T * q.2 + (c - P.T * t)))) 0) ((0, 1) : ℝ × ℝ)
      have h6 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      rw [h6, mul_one] at h5
      have h7 := (norm_snd_le (fderiv ℝ (fun q => v (q + (s, t)) -
        (-P.T * q.1 + (d - P.T * s), P.x (-P.T * q.2 + (c - P.T * t)))) 0 ((0, 1) : ℝ × ℝ))).trans
          (h5.trans (h1.trans (min_le_left _ _)))
      have h8 : fderiv ℝ (fun q => v (q + (s, t)) -
        (-P.T * q.1 + (d - P.T * s), P.x (-P.T * q.2 + (c - P.T * t)))) 0 =
          fderiv ℝ (fun q => v (q + (s, t))) 0 - fderiv ℝ (fun q : ℝ × ℝ =>
            (-P.T * q.1 + (d - P.T * s), P.x (-P.T * q.2 + (c - P.T * t)))) 0 := hsub
      rw [h8] at h7
      exact h7

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem deep_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

theorem deep_upper {ι : Type*} [Finite ι] (f : ι → ℝ) : ∃ a : ℝ, 0 ≤ a ∧ ∀ i, f i ≤ a := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, le_rfl, fun i => h.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max f
    exact ⟨max 0 (f i), le_max_left _ _, fun j => (hi j).trans (le_max_right _ _)⟩

/-- One end. -/
theorem deep_end (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (P : ReebOrbit H) (hP : P.IsNondegenerate) (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (u₀ : ℂ → V 1)
    (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall z₀ r \ {z₀})) (hne₀ : ∀ w ∈ closedBall z₀ r \ {z₀}, u₀ w ≠ 0)
    (hhol₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H (J p₀)) (ball z₀ r \ {z₀}) u₀)
    (hend₀ : IsNondegenerateEnd H u₀ (cylEndAt z₀) P (-1)) :
    ∃ α : ℝ, 0 < α ∧ ∀ ε' : ℝ, 0 < ε' → ∃ S : ℝ, ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
      ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < η → ∀ (z : ℂ) (u : ℂ → V 1),
        dist z z₀ < η → ContDiffOn ℝ ∞ u (closedBall z₀ r \ {z}) →
        (∀ w ∈ closedBall z₀ r \ {z}, u w ≠ 0) →
        JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball z₀ r \ {z}) u →
        (∀ s t : ℝ, Real.exp (-(2 * π * s)) < 2 * η →
          dist (symplCoord H (u (cylEndAt z s t))) (symplCoord H (u₀ (cylEndAt z₀ s t))) < η) →
        (∀ w ∈ closedBall z₀ r, η ≤ dist w z → η ≤ dist w z₀ →
          dist (symplCoord H (u w)) (symplCoord H (u₀ w)) < η) →
        ∃ c : ℝ × ℝ, ‖c‖ < κ ∧ ∀ q : ℝ × ℝ, S ≤ q.1 →
            dist (endCoord H u z q) (endCoord H u₀ z₀ (q + c)) ≤ ε' * Real.exp (-(α * q.1)) ∧
              ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ z₀ (q' + c)) q‖ ≤
                ε' * Real.exp (-(α * q.1)) := by
  obtain ⟨μ, hμ, K, b, hb, hW⟩ := deep_W H hH J δ hcomp hsmooth p₀ hp₀ P hP
  obtain ⟨K', hLIM⟩ := exists_shift_expClose_of_expDecay_fderiv H hH P hP K μ hμ
  obtain ⟨d, c₀, bb, hbb, hA, hWW⟩ := hend₀
  obtain ⟨hsc, -⟩ := mid_symplCoord H hH (J p₀) (hcomp p₀ hp₀)
  -- the base end tends to the trivial cylinder
  have htz : TendstoZeroUnif (fun q : ℝ × ℝ => endCoord H u₀ z₀ q -
      (-P.T * q.1 + d, P.x (-P.T * q.2 + c₀))) := by
    intro ε hε
    obtain ⟨s₁, h1⟩ := hA ε hε
    obtain ⟨s₂, h2⟩ := hWW ε hε
    refine ⟨max 0 (max s₁ s₂), fun s hs t => ?_⟩
    have hs0 : 0 ≤ s := (le_max_left _ _).trans hs
    have h1' := h1 s ((le_max_left _ _).trans ((le_max_right _ _).trans hs)) t
    have h2' := h2 s ((le_max_right _ _).trans ((le_max_right _ _).trans hs)) t
    simp only [neg_mul, one_mul] at h1' h2'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h2'
    have h3 : (1:ℝ) ≤ Real.exp (bb * s) := Real.one_le_exp (by positivity)
    have h4 := (le_mul_of_one_le_left (norm_nonneg _) h3).trans h2'
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · refine le_trans (le_of_eq ?_) h1'
      congr 1
      show aCoord H (u₀ (cylEndAt z₀ s t)) - (-P.T * s + d) = _
      simp only [endA]; ring
    · refine le_trans (le_of_eq ?_) h4
      congr 1
      show proj H (u₀ (cylEndAt z₀ s t)) - P.x (-P.T * t + c₀) = _
      simp only [endW, neg_mul]
  have hlim : ∀ ε > 0, ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t : ℝ,
      dist (symplCoord H (u₀ (cylEndAt z₀ s t))) (-P.T * s + d, P.x (-P.T * t + c₀)) ≤ ε := by
    intro ε hε
    obtain ⟨s₀, h⟩ := htz ε hε
    exact ⟨s₀, fun s hs t => by rw [dist_eq_norm]; exact h s hs t⟩
  have hcontP : Continuous P.x := continuous_iff_continuousAt.2 fun τ => (P.hasDerivAt τ).continuousAt
  have hC0 := exists_dist_cylEndAt_le_of_close P.T P.T_pos d c₀ P.x hcontP P.periodic z₀ r hr
    (fun w => symplCoord H (u₀ w)) (hsc.continuousOn.comp hu₀.continuousOn hne₀) hlim
  obtain ⟨s₁, hs₁⟩ := hlim (b / 2) (by positivity)
  -- the threshold
  obtain ⟨S₀, hS₀1, hS₀2⟩ : ∃ S₀ : ℝ, s₁ ≤ S₀ ∧ Real.exp (-(2 * π * S₀)) ≤ r / 2 := by
    refine ⟨max s₁ (-Real.log (r / 2) / (2 * π)), le_max_left _ _, ?_⟩
    rw [← Real.exp_log (show 0 < r / 2 by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_exp]
    have h := le_max_right s₁ (-Real.log (r / 2) / (2 * π))
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hexpS : ∀ s > S₀, Real.exp (-(2 * π * s)) ≤ r / 2 := fun s hs =>
    (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans hS₀2
  have hball₀ : ball z₀ (r / 2) ⊆ ball z₀ r := ball_subset_ball (by linarith)
  have hW₀ := hW p₀ hp₀ (by rw [sub_self, norm_zero]; exact hb) z₀ u₀ (r / 2) d c₀ S₀ hS₀2
    (hu₀.mono (diff_subset_diff_left (hball₀.trans ball_subset_closedBall)))
    (fun w hw => hne₀ w ⟨ball_subset_closedBall (hball₀ hw.1), hw.2⟩)
    (fun w hw => hhol₀ w ⟨hball₀ hw.1, hw.2⟩)
    (fun s hs t => (hs₁ s (by linarith) t).trans (by linarith))
  refine ⟨μ / 2, by positivity, fun ε' hε' => ?_⟩
  obtain ⟨S, hS1, hS2⟩ : ∃ S : ℝ, S₀ + 1 + 1 ≤ S ∧ ∀ s ≥ S,
      K' * Real.exp (-(μ * (s - (S₀ + 1)))) ≤ ε' * Real.exp (-(μ / 2 * s)) := by
    have ht : Tendsto (fun s : ℝ => K' * Real.exp (μ * (S₀ + 1)) * Real.exp (-(μ / 2 * s))) atTop
        (𝓝 0) := by
      have : Tendsto (fun s : ℝ => Real.exp (-(μ / 2 * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
      simpa using this.const_mul (K' * Real.exp (μ * (S₀ + 1)))
    obtain ⟨S, hS⟩ := eventually_atTop.1 (ht.eventually (eventually_le_nhds hε'))
    refine ⟨max S (S₀ + 1 + 1), le_max_right _ _, fun s hs => ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (hS s ((le_max_left _ _).trans hs))
      (Real.exp_pos (-(μ / 2 * s))).le
    refine le_trans (le_of_eq ?_) h1
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  refine ⟨S, fun κ hκ => ?_⟩
  obtain ⟨η₁, hη₁, hL⟩ := hLIM κ hκ
  obtain ⟨ε₀, hε₀, hC⟩ := hC0 (min (b / 2) η₁) (lt_min (by positivity) hη₁)
  refine ⟨min ε₀ (min b (r / 2)), lt_min hε₀ (lt_min hb (by positivity)), ?_⟩
  intro η hη hηε p hp hpp z u hz hu hne hhol hnear hfar
  have hzr : dist z z₀ < r / 2 := hz.trans_le (hηε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hclose := hC η hη (hηε.trans (min_le_left _ _)) z (fun w => symplCoord H (u w)) hz
    (hsc.continuousOn.comp hu.continuousOn hne) hnear hfar
  have hballz : ball z (r / 2) ⊆ ball z₀ r := fun w hw => by
    have h1 := dist_triangle w z z₀
    have h2 := mem_ball.1 hw
    exact mem_ball.2 (by linarith)
  have hW₁ := hW p hp (hpp.trans_le (hηε.trans ((min_le_right _ _).trans (min_le_left _ _)))) z u
    (r / 2) d c₀ S₀ hS₀2
    (hu.mono (diff_subset_diff_left (hballz.trans ball_subset_closedBall)))
    (fun w hw => hne w ⟨ball_subset_closedBall (hballz hw.1), hw.2⟩)
    (fun w hw => hhol w ⟨hballz hw.1, hw.2⟩)
    (fun s hs t => by
      have h1 := hs₁ s (by linarith) t
      have h2 := (hclose s t (hexpS s hs)).trans (min_le_left _ _)
      exact (dist_triangle _ (symplCoord H (u₀ (cylEndAt z₀ s t))) _).trans
        ((add_le_add h2 h1).trans (by linarith)))
  obtain ⟨c, hc, hcq⟩ := hL (S₀ + 1) d c₀ (endCoord H u z) (endCoord H u₀ z₀) (by
      intro g hg
      rcases hg with rfl | hg
      · exact hW₁
      · rw [mem_singleton_iff] at hg; subst hg; exact hW₀) htz
    (fun s hs t => (hclose s t (hexpS s (by linarith))).trans (min_le_right _ _))
  refine ⟨c, hc, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hcq q (hS1.trans hq)
  exact ⟨h1.trans (hS2 q.1 hq), h2.trans (hS2 q.1 hq)⟩

theorem endCoord_expClose_tail_of_close_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ α : ℝ, 0 < α ∧ ∀ ε' : ℝ, 0 < ε' → ∃ S : ℝ, ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η → ∀ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) →
          (∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          ∀ z : Γ, ∃ c : ℝ × ℝ, ‖c‖ < κ ∧ ∀ q : ℝ × ℝ, S ≤ q.1 →
            dist (endCoord H u z q) (endCoord H u₀ (σ z) (q + c)) ≤ ε' * Real.exp (-(α * q.1)) ∧
              ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ (σ z) (q' + c)) q‖ ≤
                ε' * Real.exp (-(α * q.1)) := by
  classical
  obtain ⟨r₀, hr₀, hsep⟩ := exists_pos_closedBall_subset_ball_of_finset Γ₀ hu₀.1
  set r := r₀ / 4 with hr
  have hrpos : 0 < r := by positivity
  have hsub₀ : ∀ z' ∈ Γ₀, closedBall z' r \ {z'} ⊆ closedBall (0:ℂ) 1 \ Γ₀ := by
    intro z' hz' w hw
    refine ⟨ball_subset_closedBall ((hsep z' hz').1
      (closedBall_subset_closedBall (by linarith) hw.1)), fun hwΓ => ?_⟩
    have h1 := (hsep z' hz').2 w hwΓ hw.2
    have h2 := mem_closedBall.1 hw.1
    rw [dist_comm] at h2; linarith
  have hsub₀' : ∀ z' ∈ Γ₀, ball z' r \ {z'} ⊆ ball (0:ℂ) 1 \ Γ₀ := by
    intro z' hz' w hw
    exact ⟨(hsep z' hz').1 (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw.1)),
      (hsub₀ z' hz' ⟨ball_subset_closedBall hw.1, hw.2⟩).2⟩
  choose Q hQC hQe using hend₀
  have hone := fun z' : Γ₀ =>
    deep_end H hH J δ hcomp hsmooth p₀ hp₀ (Q z' z'.2) (hQ _ (hQC z' z'.2)).1 z' r hrpos u₀
      (hu₀.2.1.mono (hsub₀ z' z'.2)) (fun w hw => hu₀.2.2.1 w (hsub₀ z' z'.2 hw))
      (fun w hw => hu₀.2.2.2.1 w (hsub₀' z' z'.2 hw)) (hQe z' z'.2)
  choose α hα hone using hone
  obtain ⟨α₀, hα₀, hα₀le⟩ := deep_lower α hα
  refine ⟨α₀, hα₀, fun ε' hε' => ?_⟩
  choose S hS using fun z' => hone z' ε' hε'
  obtain ⟨S₀, hS₀, hS₀le⟩ := deep_upper S
  refine ⟨S₀, fun κ hκ => ?_⟩
  choose ε hε hfin using fun z' => hS z' κ hκ
  obtain ⟨ε₀, hε₀, hε₀le⟩ := deep_lower ε hε
  refine ⟨min ε₀ r, lt_min hε₀ hrpos, ?_⟩
  intro η hη hηε p hp Γ u hΓ hu hemb hpos hend hpp σ hσ hnear hfar z
  have hηr : η ≤ r := hηε.trans (min_le_right _ _)
  obtain ⟨hzb, hzsep⟩ := hsep (σ z) (σ z).2
  -- other punctures of `u` are far
  have hother : ∀ x ∈ Γ, x ≠ z → ∀ w ∈ closedBall ((σ z : Γ₀) : ℂ) r, 2 * r ≤ dist w x := by
    intro x hx hxz w hw
    have h1 : ((σ ⟨x, hx⟩ : Γ₀) : ℂ) ≠ σ z := fun h =>
      hxz (congrArg Subtype.val (σ.injective (Subtype.ext h)))
    have h2 := hzsep _ (σ ⟨x, hx⟩).2 h1
    have h3 := hσ ⟨x, hx⟩
    have h4 := mem_closedBall.1 hw
    have h5 := dist_triangle4 ((σ z : Γ₀) : ℂ) w x (σ ⟨x, hx⟩ : Γ₀)
    rw [dist_comm ((σ z : Γ₀) : ℂ) w] at h5
    simp only at h3
    linarith
  have hother₀ : ∀ x ∈ Γ₀, x ≠ σ z → ∀ w ∈ closedBall ((σ z : Γ₀) : ℂ) r, 2 * r ≤ dist w x := by
    intro x hx hxz w hw
    have h2 := hzsep x hx hxz
    have h4 := mem_closedBall.1 hw
    have h5 := dist_triangle ((σ z : Γ₀) : ℂ) w x
    rw [dist_comm ((σ z : Γ₀) : ℂ) w] at h5
    linarith
  have hnotΓ : ∀ w ∈ closedBall ((σ z : Γ₀) : ℂ) r, w ≠ z → w ∉ (Γ : Set ℂ) := by
    intro w hw hwz hwΓ
    have := hother w hwΓ hwz w hw
    rw [dist_self] at this; linarith
  have hcb : closedBall ((σ z : Γ₀) : ℂ) r ⊆ ball 0 1 :=
    (closedBall_subset_closedBall (by linarith)).trans hzb
  obtain ⟨c, hc, hcq⟩ := hfin (σ z) η hη (hηε.trans ((min_le_left _ _).trans (hε₀le _))) p hp hpp z u
    (hσ z)
    (hu.2.1.mono fun w hw => ⟨ball_subset_closedBall (hcb hw.1), hnotΓ w hw.1 hw.2⟩)
    (fun w hw => hu.2.2.1 w ⟨ball_subset_closedBall (hcb hw.1), hnotΓ w hw.1 hw.2⟩)
    (fun w hw => hu.2.2.2.1 w ⟨hcb (ball_subset_closedBall hw.1),
      hnotΓ w (ball_subset_closedBall hw.1) hw.2⟩)
    (fun s t h => hnear z s t h)
    (fun w hw h1 h2 => hfar w (ball_subset_closedBall (hcb hw)) fun x hx => by
      rcases Finset.mem_union.1 hx with hx | hx
      · by_cases hxz : x = z
        · rw [hxz]; exact h1
        · have := hother x hx hxz w hw; linarith
      · by_cases hxz : x = σ z
        · rw [hxz]; exact h2
        · have := hother₀ x hx hxz w hw; linarith)
  refine ⟨c, hc, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hcq q ((hS₀le _).trans hq)
  have hq0 : 0 ≤ q.1 := hS₀.trans hq
  have hle : ε' * Real.exp (-(α (σ z) * q.1)) ≤ ε' * Real.exp (-(α₀ * q.1)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε'.le
    have := mul_le_mul_of_nonneg_right (hα₀le (σ z)) hq0
    linarith
  exact ⟨h1.trans hle, h2.trans hle⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ α : ℝ, 0 < α ∧ ∀ ε' : ℝ, 0 < ε' → ∃ S : ℝ, ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η → ∀ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) →
          (∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          ∀ z : Γ, ∃ c : ℝ × ℝ, ‖c‖ < κ ∧ ∀ q : ℝ × ℝ, S ≤ q.1 →
            dist (endCoord H u z q) (endCoord H u₀ (σ z) (q + c)) ≤ ε' * Real.exp (-(α * q.1)) ∧
              ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ (σ z) (q' + c)) q‖ ≤
                ε' * Real.exp (-(α * q.1)) :=
  FiniteEnergyPlane.endCoord_expClose_tail_of_close_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
