-- Prove2me | solution 1 for GlobalTheory.T.polynomialC_holInvariant_mem_nonZeroDivisors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:00.45332+00:00
-- url     : https://prove2.me/submissions/c878a4a4-82f9-4c7e-b057-dfd2b4450eb2

import Mathlib
import Definitions.hex_9a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialCHolInvariantMemNonZeroDivisors
import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemDomOfIsom
import Definitions.hex_76.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialCHolInvariantMemNonZeroDivisorsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_7f.hex_83.Thm_GlobalTheory_CuspEmb_C_mem_nonZeroDivisors
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn GlobalTheory.CuspEmb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (U C : Type) [Group U] [MulAction U C] (M : TwoLevels E r U C) (D : HA M), (∀ c, ∃ x : M.dom, (D : C → M.dom → ℂ) c x ≠ 0) → Polynomial.C D ∈ nonZeroDivisors (Polynomial (HA M)) := by
  first | exact @GlobalTheory.CuspEmb.C_mem_nonZeroDivisors | exact GlobalTheory.CuspEmb.C_mem_nonZeroDivisors | (intros; apply GlobalTheory.CuspEmb.C_mem_nonZeroDivisors <;> assumption)
end _root_.GlobalTheory.T
