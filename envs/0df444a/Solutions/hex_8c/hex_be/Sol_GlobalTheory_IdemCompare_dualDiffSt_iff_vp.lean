-- Prove2me | solution 1 for GlobalTheory.IdemCompare.dualDiffSt_iff_vp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:08:11.230984+00:00
-- url     : https://prove2.me/submissions/1a7e8902-3a5f-4e27-b1d2-ef028cbad068

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_2b.hex_4e.Thm_GlobalTheory_IdemCompare_dualDiffSt_iff
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_IdemCompare_differentClaim_iff_vp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.IdemCompare
theorem _root_.solution :
    DualDiffSt ↔ ∀ (E : Type) [Field E] [NumberField E] (C : Type) [Field C] [CharZero C]
      [IsAlgClosed C] (ι : Type) [Fintype ι] (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C),
      DifferentClaim_vp b τ := by
  simp only [dualDiffSt_iff, differentClaim_iff_vp]
end GlobalTheory.IdemCompare
