-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.ext_word_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:46:39.506716+00:00
-- url     : https://prove2.me/submissions/e01a79a3-b441-48f5-881c-7cf9b130d1cc

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_c0.hex_c2.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_rep_weight_shift
import Theorems.hex_9c.hex_4d.Thm_Formalism_MainNotions_G_GLWeightTheory_raising_functional_add_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) {mu : Fin n → ℤ} {w : V} (hw : IsHWV E mu w)
    {u : Module.End K V} (hu : u ∈ loweringMonoid E) :
    ∃ ν, raisingFunctional ν ≤ raisingFunctional mu ∧ u w ∈ weightSp E ν := by
  unfold loweringMonoid at hu
  induction hu using Submonoid.closure_induction_left with
  | one => exact ⟨mu, le_rfl, hw.2.1⟩
  | mul_left g hg y _ ih =>
    obtain ⟨c, d, hcd, rfl⟩ := hg
    obtain ⟨ν, hν, hy⟩ := ih
    refine ⟨ν + rootW c d, ?_, gl_rep_weight_shift hE hy c d⟩
    rw [raising_functional_add_root]
    have : (d.val : ℤ) < (c.val : ℤ) := by exact_mod_cast hcd
    omega
end Formalism.MainNotions.G.CountingStatementReduction
