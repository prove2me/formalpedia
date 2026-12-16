-- Prove2me | solution 1 for GlobalTheory.TranslatesDet.ssAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:21:19.79748+00:00
-- url     : https://prove2.me/submissions/423fdb9f-c351-4e27-b56f-814deff00793

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_37.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBalancedFrameCMUnitaryProofStatement
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormNonzeroAtOneLiftStatement
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
import Definitions.hex_15.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslates
import Theorems.hex_89.hex_03.Thm_Formalism_FourierDecayAlt_P_PBC_bdd_add
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_d4.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_add
import Theorems.hex_a2.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_add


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
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open scoped Matrix
open GlobalTheory GlobalTheory.TranslatesDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {U C : Type} [Group U] [MulAction U C] (M : TwoLevels E r U C)
namespace GlobalTheory.TranslatesDet
theorem _root_.solution {la : Wt M.Ψ r} {F G : C → Frame M.Ψ r → ℂ} (hF : F ∈ M.SS la) (hG : G ∈ M.SS la) :
    F + G ∈ M.SS la := by
  intro c
  have h := hF c
  have h' := hG c
  have e : (fun y => (F + G) c (castFrame (M.comp_Ψ c) y)) =
      (fun y => F c (castFrame (M.comp_Ψ c) y)) + (fun y => G c (castFrame (M.comp_Ψ c) y)) := rfl
  rw [e]
  exact ⟨BoundedSectionAlgebra.bdd_add _ h.1 h'.1, fun ξ hξ x hx => by
    rw [BoundedSectionAlgebra.fj_add _ h.1 h'.1 hξ hx, h.2 ξ hξ x hx, h'.2 ξ hξ x hx, add_zero]⟩
end GlobalTheory.TranslatesDet
