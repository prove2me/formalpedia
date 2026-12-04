-- Prove2me | solution 1 for GlobalTheory.CharValCompare.val_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:23:02.123178+00:00
-- url     : https://prove2.me/submissions/4b670502-c304-43f9-b668-afab3fc12266

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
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
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Ker GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
omit [StarRing E]
namespace GlobalTheory.CharValCompare
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a : E} (h0 : a ≠ 0) :
    P.valuation E a = 1 ↔ IntAt P a ∧ IntAt P a⁻¹ := by
  rw [intAt_iff, intAt_iff, map_inv₀]
  have h1 : 0 < P.valuation E a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  rw [inv_le_one₀ h1]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
end GlobalTheory.CharValCompare
