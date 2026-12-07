-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.finite_mulSupport_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:40.99216+00:00
-- url     : https://prove2.me/submissions/13a45978-a448-4080-ae45-3077d3788acf

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_a4.hex_32.Thm_GlobalTheory_CompanionTheory_RatioBase_eventually_val_eq_one
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective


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
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution {w : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ} (hw : Good w) (a : (AF F)ˣ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (Function.mulSupport fun x : Off S => w x.1 ((a : AF F).2 x.1)).Finite := by
  have h := eventually_cofinite.1 (eventually_val_eq_one a)
  refine (h.preimage (Subtype.val_injective.injOn)).subset fun x hx => ?_
  intro h1
  exact hx ((hw x.1).2.1 _ h1)
end GlobalTheory.CompanionTheory.RatioBase
