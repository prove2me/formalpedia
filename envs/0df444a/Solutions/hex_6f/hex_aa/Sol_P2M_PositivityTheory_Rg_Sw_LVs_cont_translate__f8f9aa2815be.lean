-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_LVs_cont_translate__f8f9aa2815be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:07:50.561904+00:00
-- url     : https://prove2.me/submissions/6bbfdf36-1f06-4625-9253-2d52fe0d0d96

import Mathlib
import Definitions.hex_aa.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ScalarSectionCompactBlockInvariant
import Definitions.hex_b2.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ContDiffOnSecondCayleyBlockEntries
import Theorems.hex_9c.hex_7c.Thm_PositivityTheory_Rg_Sw_LVs_continuous_mulLc
import Theorems.hex_aa.hex_55.Thm_P2M_PositivityTheory_Rg_Sw_LVs_left_mul__d94abcf56e15

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
open PositivityTheory.Rg.Sw
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PositivityTheory.Rg.Sw.LVs
theorem _root_.solution (F : M2 n → ℂ) (U : Set (M2 n)) (hU : IsOpen U) (hF : ContDiffOn ℂ ∞ F U)
    (Kg : Type) [TopologicalSpace Kg] (ι : Kg → M2 n) (hι : Continuous ι) (c : Kg → ℂ) (hc : Continuous c) (N : ℕ) :
    ContinuousOn (fun y : Kg × M2 n => iteratedFDeriv ℂ N (fun x => F (ι y.1 * x) * c y.1) y.2)
      (Set.univ ×ˢ {x | ∀ k, ι k * x ∈ U}) := by
  set Φ := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ (fun _ : Fin N => M2 n)
    (fun _ : Fin N => M2 n) ℂ with hΦ
  have h1 : ContinuousOn (iteratedFDeriv ℂ N F) U :=
    (hF.continuousOn_iteratedFDerivWithin (m := N) (by exact_mod_cast le_top) hU.uniqueDiffOn).congr
      (fun y hy => (iteratedFDerivWithin_of_isOpen N hU hy).symm)
  have hA : ContinuousOn (fun y : Kg × M2 n => iteratedFDeriv ℂ N F (ι y.1 * y.2))
      (Set.univ ×ˢ {x | ∀ k, ι k * x ∈ U}) :=
    h1.comp ((hι.comp continuous_fst).mul continuous_snd).continuousOn (fun y hy => hy.2 y.1)
  have hL : Continuous (fun y : Kg × M2 n => Φ (fun _ => mulLc (ι y.1))) :=
    Φ.cont.comp (continuous_pi fun _ => continuous_mulLc.comp (hι.comp continuous_fst))
  refine (((hc.comp continuous_fst).continuousOn).smul (hL.continuousOn.clm_apply hA)).congr ?_
  intro y hy
  have hyU : ι y.1 * y.2 ∈ U := hy.2 y.1
  have hcd : ContDiffAt ℂ N (fun x => F (ι y.1 * x)) y.2 :=
    ((hF.contDiffAt (hU.mem_nhds hyU)).comp y.2 (mulLc (ι y.1)).contDiff.contDiffAt).of_le
      (by exact_mod_cast le_top)
  have e : (fun x => F (ι y.1 * x) * c y.1) = c y.1 • (fun x => F (ι y.1 * x)) := by
    funext x; simp [smul_eq_mul, mul_comm]
  ext v
  simp only [Function.comp_apply]
  rw [e, iteratedFDeriv_const_smul_apply hcd, _root_.smul_apply, smul_eq_mul,
    left_mul' F U hU hF (ι y.1) y.2 hyU N v]
  rfl
end PositivityTheory.Rg.Sw.LVs
