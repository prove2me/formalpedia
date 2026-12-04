-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G8.translad_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:17:37.436515+00:00
-- url     : https://prove2.me/submissions/afab511a-13b7-4acf-829b-a7e3c82809b4

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_3a.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PTranslAd
import Theorems.hex_ed.hex_2c.Thm_PositivityTheory_Rg_BcB_G8_translad_thetaR_thetaR
import Theorems.hex_3e.hex_ad.Thm_PositivityTheory_Rg_BcB_G8_thetaGL_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
namespace PositivityTheory.Rg.BcB.G8
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (u : GL (Fin n) E)
    (hu : IsTransl u) : u⁻¹ * PhiU n E ∈ Subgroup.center (GL (Fin n) E) := by
  have hcc : ∀ x, conjE E (conjE E x) = x := fun x => IsCMField.complexConj_apply_apply (K := E) x
  refine Subgroup.mem_center_iff.mpr fun h => ?_
  have h2 : thetaE E n (thetaE E n h) = h := translad_thetaR_thetaR (conjE E) hcc n h
  have h1 := hu.1 (thetaE E n h)
  rw [h2] at h1
  have h3 : thE E n (thetaE E n h) = PhiU n E * h * (PhiU n E)⁻¹ := by
    rw [show thE E n (thetaE E n h) = thetaGL n (conjE E) (thetaE E n h) from rfl, thetaGL_eq]
    exact congrArg (fun x => PhiU n E * x * (PhiU n E)⁻¹) h2
  rw [h3] at h1
  calc h * (u⁻¹ * PhiU n E) = u⁻¹ * (u * h * u⁻¹) * PhiU n E := by group
    _ = u⁻¹ * (PhiU n E * h * (PhiU n E)⁻¹) * PhiU n E := by rw [h1]
    _ = u⁻¹ * PhiU n E * h := by group
end PositivityTheory.Rg.BcB.G8
