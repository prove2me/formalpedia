-- Prove2me | solution 1 for GlobalTheory.InterpLimit.iteratedFDeriv_frac_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:21:02.545908+00:00
-- url     : https://prove2.me/submissions/83dfc198-62f9-4186-a2b1-10436490546f

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_1f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBoundStatement
import Definitions.hex_e4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimit
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_bc.hex_2f.Thm_GlobalTheory_T_iterated_fderiv_parametric_uniform_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpLimit
namespace GlobalTheory.InterpLimit
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W K : Set E} {w : E → ℝ} {g : E → ℂ}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (hw : ContDiffOn ℝ ∞ w W)
    (hw0 : ∀ x ∈ W, 0 ≤ w x) (hg : ContDiffOn ℝ ∞ g W) (k : ℕ) :
    ∃ M : ℝ, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (fun y => ((ε * w y / (1 + ε * w y) : ℝ) : ℂ) * g y) x‖ ≤ ε * M := by
  set S : Set (ℝ × E) := Prod.snd ⁻¹' W ∩ (fun p : ℝ × E => 1 + p.1 * w p.2) ⁻¹' Ioi 0 with hSdef
  have hcont : ContinuousOn (fun p : ℝ × E => 1 + p.1 * w p.2) (Prod.snd ⁻¹' W) :=
    continuousOn_const.add (continuousOn_fst.mul (hw.continuousOn.comp continuousOn_snd fun p hp => hp))
  have hS : IsOpen S := hcont.isOpen_inter_preimage (hW.preimage continuous_snd) isOpen_Ioi
  let Φ : ℝ × E → ℂ := fun p => (w p.2 / (1 + p.1 * w p.2)) • g p.2
  have hΦ : ContDiffOn ℝ ∞ Φ S := by
    have hw' : ContDiffOn ℝ ∞ (fun p : ℝ × E => w p.2) S :=
      hw.comp contDiffOn_snd (fun p hp => hp.1)
    have hg' : ContDiffOn ℝ ∞ (fun p : ℝ × E => g p.2) S :=
      hg.comp contDiffOn_snd (fun p hp => hp.1)
    refine (hw'.div (contDiffOn_const.add (contDiffOn_fst.mul hw')) ?_).smul hg'
    intro p hp
    exact ne_of_gt hp.2
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ S := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    refine ⟨hKW hx, ?_⟩
    show 0 < 1 + ε * w x
    have := mul_nonneg hε.1 (hw0 x (hKW hx))
    linarith
  obtain ⟨M, hM⟩ := GlobalTheory.T.iterated_fderiv_parametric_uniform_bound hS hΦ isCompact_Icc hK hsub k
  refine ⟨M, fun ε hε x hx => ?_⟩
  have hfun : (fun y => ((ε * w y / (1 + ε * w y) : ℝ) : ℂ) * g y) = ε • fun y => Φ (ε, y) := by
    funext y
    simp only [Φ, Pi.smul_apply, smul_smul, Complex.real_smul, mul_div_assoc]
    push_cast
    ring
  have hat : ContDiffAt ℝ k (fun y => Φ (ε, y)) x :=
    ((hΦ.contDiffAt (hS.mem_nhds (hsub ⟨hε, hx⟩))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)
  rw [hfun, iteratedFDeriv_const_smul_apply hat, norm_smul, Real.norm_of_nonneg hε.1]
  exact mul_le_mul_of_nonneg_left (hM ε hε x hx) hε.1
end GlobalTheory.InterpLimit
