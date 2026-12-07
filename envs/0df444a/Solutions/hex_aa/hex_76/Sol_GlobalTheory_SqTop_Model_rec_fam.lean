-- Prove2me | solution 1 for GlobalTheory.SqTop.Model.rec_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:03.513408+00:00
-- url     : https://prove2.me/submissions/ca1aef05-c1b6-4a53-a10d-e7b596fa7f05

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SetAtOfSizeAt
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Theorems.hex_76.hex_17.Thm_GlobalTheory_SqTop_Model_rec_iff
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_BigTop_Fun_SetAtModel_sizeRows_fam
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SqTop.Model
theorem _root_.solution {eps : ℝ} (he : 0 < eps) (Fm : FamP eps) (h : GlobalTheory.BigTop.FamHyp Fm) :
    ∃ x₀ : ℝ, ∀ x (hx : Fm.x1 < x), x₀ ≤ x → ∀ i, GlobalTheory.BigTop.Pt Fm x hx i → Rec (Fm.L x i) := by
  obtain ⟨x₀, H⟩ := GlobalTheory.BigTop.Fun.SetAtModel.sizeRows_fam he Fm h
  exact ⟨x₀, fun x hx h0 i p => (rec_iff _).2 ⟨H x hx h0 i, p.host⟩⟩
end GlobalTheory.SqTop.Model
