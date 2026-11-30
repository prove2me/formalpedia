-- Prove2me | solution 1 for GlobalTheory.GaussVal.val_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:27:08.268243+00:00
-- url     : https://prove2.me/submissions/f2ce68f4-7dd6-4a7c-b79a-89384133fe43

import Mathlib
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_37.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisation
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open GlobalTheory GlobalTheory.GaussVal
namespace GlobalTheory.GaussVal
theorem _root_.solution {A U Γ : Type} [CommRing A] [Field U] [LinearOrderedCommGroupWithZero Γ] (v : Valuation U Γ)
    (g : A →+* U) (h1 : ∀ a, v (g a) ≤ 1) {a : A} (ha : IsUnit a) : v (g a) = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  refine le_antisymm (h1 a) ?_
  have h3 : v (g a) * v (g b) = 1 := by rw [← map_mul, ← map_mul, hb, map_one, map_one]
  exact h3.symm.le.trans (mul_le_of_le_one_right' (h1 b))
end GlobalTheory.GaussVal
