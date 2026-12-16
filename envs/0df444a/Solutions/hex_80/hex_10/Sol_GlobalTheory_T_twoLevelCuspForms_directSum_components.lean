-- Prove2me | solution 1 for GlobalTheory.T.twoLevelCuspForms_directSum_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:40.069195+00:00
-- url     : https://prove2.me/submissions/6eb38e96-408d-4e77-8358-f0e3e3a924c6

import Mathlib
import Definitions.hex_8f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsDirectSumComponents
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsDirectSumComponentsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_3a.hex_0f.Thm_GlobalTheory_ShareOn_cusp_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (U C : Type) [Group U] [Finite C] [DecidableEq C] [MulAction U C] (M : TwoLevels E r U C) (ka : Wt M.Ψ r) (ρ : Representation ℂ U (M.cusp ka)), IsPullRep M ka ρ → ∃ A : C → Submodule ℂ (M.cusp ka), DirectSum.IsInternal A ∧ ∀ (h : U) (c : C), ∀ v ∈ A c, ρ h v ∈ A (h • c) := by
  first | exact @GlobalTheory.ShareOn.cusp_decomp | exact GlobalTheory.ShareOn.cusp_decomp | (intros; apply GlobalTheory.ShareOn.cusp_decomp <;> assumption)
end _root_.GlobalTheory.T
