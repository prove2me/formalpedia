-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_ode_positive_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:55:52.066876+00:00
-- url     : https://prove2.me/submissions/badde015-b7cc-4f5a-b7c4-34858c95f718

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Grey_branching_derivative_at_positive_parameter
import Theorems.hex_ad.hex_d5.Thm_Kyprianou_Ch10_Grey_positive_branching_derivative_continuous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue

open Set
open Kyprianou.Ch10
set_option autoImplicit false

/-- Compact positive-range ODE uniqueness. Inspired by PaperLib,
BranchingMechanism/CumulantSemigroup.lean (Google DeepMind, Apache-2.0),
commit 91adefe6461210c45db016e24d90cbff62062886. This proof uses
Mathlib's generic Grönwall inequality rather than porting the source proof. -/
private theorem positive_scalar_flow_uniqueness
    (f f' y z : ℝ → ℝ)
    (hf : ∀ x > 0, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Ioi 0))
    (h0 : y 0 = z 0)
    (hy : ∀ t ≥ 0, 0 < y t ∧ HasDerivWithinAt y (-(f (y t))) (Ici 0) t)
    (hz : ∀ t ≥ 0, 0 < z t ∧ HasDerivWithinAt z (-(f (z t))) (Ici 0) t)
    (T : ℝ) (hT : 0 ≤ T) : y T = z T := by
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht =>
    (hy t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht =>
    (hz t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  have hne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨a,ha,hya⟩ := isCompact_Icc.exists_isMinOn hne hyc
  obtain ⟨b,hb,hza⟩ := isCompact_Icc.exists_isMinOn hne hzc
  obtain ⟨c,hc,hyb⟩ := isCompact_Icc.exists_isMaxOn hne hyc
  obtain ⟨d,hd,hzb⟩ := isCompact_Icc.exists_isMaxOn hne hzc
  let l := min (y a) (z b)
  let r := max (y c) (z d)
  have hl : 0 < l := lt_min (hy a ha.1).1 (hz b hb.1).1
  have hsub : Icc l r ⊆ Ioi 0 := fun _ hx => hl.trans_le hx.1
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf'.mono hsub)
  have hY (t : ℝ) (ht : t ∈ Icc 0 T) : y t ∈ Icc l r :=
    ⟨(min_le_left _ _).trans (hya ht), (hyb ht).trans (le_max_left _ _)⟩
  have hZ (t : ℝ) (ht : t ∈ Icc 0 T) : z t ∈ Icc l r :=
    ⟨(min_le_right _ _).trans (hza ht), (hzb ht).trans (le_max_right _ _)⟩
  have hDiff (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => y s - z s) (-(f (y t)) - -(f (z t))) (Ici t) t :=
    ((hy t ht.1).2.sub (hz t ht.1).2).mono (Ici_subset_Ici.mpr ht.1)
  have hNorm (t : ℝ) (ht : t ∈ Ico 0 T) :
      ‖-(f (y t)) - -(f (z t))‖ ≤ K * ‖y t - z t‖ := by
    have htc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (s := Icc l r) (C := K)
      (fun x hx => (hf x (hl.trans_le hx.1)).hasDerivWithinAt)
      hK (convex_Icc _ _) (hZ t htc) (hY t htc)
    rw [show -(f (y t)) - -(f (z t)) = -(f (y t) - f (z t)) by ring, norm_neg]
    exact hLip
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hyc.sub hzc) hDiff (sub_eq_zero.mpr h0) hNorm T ⟨hT, le_rfl⟩)
open Kyprianou.Ch10
theorem solution
    (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T)
    (u v : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hv : Mechanism.HasCumulantODE v T) (θ : Time)
    (hpu : ∀ s ≥ 0, 0 < u s θ) (hpv : ∀ s ≥ 0, 0 < v s θ)
    (t : ℝ) (ht : 0 ≤ t) :
    u t θ = v t θ := by
  let f := fun z : ℝ => Mechanism.psi T z.toNNReal
  have hC := Kyprianou.Ch10.Grey.positive_branching_derivative_continuous T hM
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt f (deriv f s) s := by
    have he := (Kyprianou.Ch10.Grey.branching_derivative_at_positive_parameter T hM
      (Real.toNNReal s) (Real.toNNReal_pos.mpr hs)).2
    have hr : ((Real.toNNReal s : Time) : ℝ) = s := Real.coe_toNNReal _ hs.le
    change HasDerivAt f _ _ at he
    rw [hr] at he
    rw [he.deriv]
    exact he
  exact positive_scalar_flow_uniqueness f (deriv f) (fun s => u s θ) (fun s => v s θ) hD hC
    ((hu.1 θ).trans (hv.1 θ).symm)
    (fun s hs => ⟨hpu s hs, (hu.2 s hs θ).2⟩)
    (fun s hs => ⟨hpv s hs, (hv.2 s hs θ).2⟩) t ht
