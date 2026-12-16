-- Prove2me | solution 2 for GlobalTheory.ShareRanks.li_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:27:17.812997+00:00
-- url     : https://prove2.me/submissions/06348e0a-1ba1-4b56-aa34-b34caece6d04

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_b3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyRealDegreeAndChartDimensionEq
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslatesStatement
import Definitions.hex_94.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerRankCuspFormsDetWeightOneComponentStatement
import Definitions.hex_59.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroBoundedSectionShiftedWeightStatement
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIndependentBoundedSectionsShiftedWeightLeStatement
import Definitions.hex_7a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoBinomialRatioBoundsStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainCuspFormRanksShiftedWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareRanks
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem _root_.solution {α : Type} {D : Set α} {m : ℕ} (f : Fin m → α → ℂ) :
    LinearIndependent ℂ (fun q (x : D) => f q x.1) ↔
      ∀ u : Fin m → ℂ, (∀ x ∈ D, ∑ q, u q * f q x = 0) → u = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h u hu
    funext q
    apply h u
    funext x
    simpa [Finset.sum_apply] using hu x.1 x.2
  · intro h u hu q
    have := h u (fun x hx => by
      have := congrFun hu ⟨x, hx⟩
      simpa [Finset.sum_apply] using this)
    exact congrFun this q
