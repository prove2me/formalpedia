-- Prove2me | solution 1 for GlobalTheory.T.existsUnique_weight_definiteUnitary_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:58:39.958488+00:00
-- url     : https://prove2.me/submissions/a3e9f95b-04fa-4af4-b828-4a3760cc9dbd

import Mathlib
import Definitions.hex_f2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAt
import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_55.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAtStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_45.hex_47.Thm_GlobalTheory_DefU_AU_existsUnique_hasWt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : AU E n) (τ : E →+* ℂ), ∃! lam : DomWeight n, π.HasWt τ lam := by
  first | exact @GlobalTheory.DefU.AU.existsUnique_hasWt | exact GlobalTheory.DefU.AU.existsUnique_hasWt | (intros; apply GlobalTheory.DefU.AU.existsUnique_hasWt <;> assumption)
end _root_.GlobalTheory.T
