-- Prove2me | solution 1 for GlobalTheory.SeeSaw.LiftSum.prod_det_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T06:40:23.552709+00:00
-- url     : https://prove2.me/submissions/67b833ba-01e6-4e4b-aa49-1900093ad833

import Mathlib
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactGinfCOfOntoUni
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Definitions.hex_f4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawScalarFormsLawsOnClassDataStatement
import Definitions.hex_f6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteElementsActFockVectorsThroughDatumStatement
import Definitions.hex_58.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftsAllChartsEqClassSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LiftSum
variable {D : D7}
namespace GlobalTheory.SeeSaw.LiftSum
theorem _root_.solution {ι : Type} [Fintype ι] {a : ℕ} (u y : ι → Matrix (Fin a) (Fin a) ℂ) (hu : ∀ τ, (u τ).det ≠ 0) (s : ι → ℤ)
    (d : ι → ℂ) : (∏ τ, (u τ).det ^ s τ * d τ) * ∏ τ, (u τ * y τ).det ^ (-s τ) = (∏ τ, d τ) * ∏ τ, (y τ).det ^ (-s τ) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Matrix.det_mul, mul_zpow, _root_.zpow_neg (u τ).det]
  have := zpow_ne_zero (s τ) (hu τ)
  field_simp
end GlobalTheory.SeeSaw.LiftSum
