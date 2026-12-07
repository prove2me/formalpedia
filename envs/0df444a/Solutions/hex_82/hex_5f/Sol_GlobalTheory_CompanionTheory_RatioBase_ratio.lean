-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:49:30.924409+00:00
-- url     : https://prove2.me/submissions/f8f4ab65-54c9-4e90-8b04-7098d67dbdc9

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_CompanionTheory_RatioBase_euler
import Theorems.hex_c0.hex_00.Thm_GlobalTheory_CompanionTheory_RatioBase_measurable_pure_found
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution : Ratio := by
  intro F _ _ S G g e hG hG0 hg0 hg he
  refine ⟨?_, fun s hs hfin => euler hG hG0 hg hg0 he hs hfin⟩
  have h : (measAF : MeasurableSpace (AF F)) = GroundTheory.Global.measurableSpace_adeleRing F :=
    (GroundTheory.Global.borelSpace_adeleRing F).measurable_eq.symm
  rw [h]
  exact measurable_pure_found hG hg he
end GlobalTheory.CompanionTheory.RatioBase
