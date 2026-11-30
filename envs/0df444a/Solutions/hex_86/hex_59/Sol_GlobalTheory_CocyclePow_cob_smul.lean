-- Prove2me | solution 1 for GlobalTheory.CocyclePow.cob_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:18:33.943237+00:00
-- url     : https://prove2.me/submissions/bb5cd00b-aba3-4ddc-a627-ad67426e6a77

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximal
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_67.hex_81.Thm_GlobalTheory_RowVal_EndCalc_formalAdd_constantCoeff
import Theorems.hex_d1.hex_90.Thm_GlobalTheory_RowVal_EndCalc_gp_cc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowVal GlobalTheory.RowVal.EndCalc ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
open GlobalTheory GlobalTheory.CocyclePow
open MvPowerSeries
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.CocyclePow
theorem _root_.solution (H : RLaw X V) (c : C) (b : MvPowerSeries κ C) : cob X (c • b) = c • cob X b := by
  unfold cob
  rw [subst_smul (hasSubst_of_constantCoeff_zero (formalAdd_constantCoeff H (gp_cc 0) (gp_cc 1))),
    subst_smul (hasSubst_of_constantCoeff_zero (gp_cc 0)), subst_smul (hasSubst_of_constantCoeff_zero (gp_cc 1)),
    smul_sub, smul_sub]
end GlobalTheory.CocyclePow
