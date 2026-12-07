-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.eventually_pure_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:01:01.317488+00:00
-- url     : https://prove2.me/submissions/d3c2375d-8774-4af2-857c-6b949486a06c

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_fc.hex_b1.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_unit
import Theorems.hex_a4.hex_32.Thm_GlobalTheory_CompanionTheory_RatioBase_eventually_val_eq_one
import Theorems.hex_d6.hex_40.Thm_GlobalTheory_CompanionTheory_RatioBase_wT_mem
import Theorems.hex_77.hex_15.Thm_GlobalTheory_CompanionTheory_RatioBase_wT_not
import Theorems.hex_3d.hex_d3.Thm_GlobalTheory_CompanionTheory_RatioBase_pure_congr
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
  {e : HeightOneSpectrum (𝓞 F) → ℝ}
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution (he : ∀ v, e v = 1 ∨ e v = -1) (a : (AF F)ˣ) :
    ∀ᶠ T : Finset (Off S) in atTop, PositivityTheory.Rg.Base1.pure S G g (wT e S T) a = PositivityTheory.Rg.Base1.pure S G g (fun v => rv v (e v)) a := by
  have h := eventually_cofinite.1 (eventually_val_eq_one a)
  have h' : {x : Off S | ¬ Valued.v ((a : AF F).2 x.1) = 1}.Finite := h.preimage Subtype.val_injective.injOn
  filter_upwards [eventually_ge_atTop h'.toFinset] with T hT
  refine pure_congr a fun x => ?_
  by_cases hx : x ∈ T
  · rw [wT_mem hx]
  · have hv : Valued.v ((a : AF F).2 x.1) = 1 := by
      by_contra hc
      exact hx (hT (h'.mem_toFinset.2 hc))
    rw [wT_not hx, rv_unit _ hv, rv_unit _ hv]
end GlobalTheory.CompanionTheory.RatioBase
