-- Prove2me | solution 2 for GlobalTheory.Per.frobenius_eq_mul_solvable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:56:11.785502+00:00
-- url     : https://prove2.me/submissions/70673bde-bb64-4695-be56-aae00b60782a

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_54.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfUnitFrobeniusEqMul
import Theorems.hex_db.hex_ad.Thm_GlobalTheory_Per_LangUnit_lang_unit
import Theorems.hex_f6.hex_93.Thm_GlobalTheory_Per_OCb_exists_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.Per
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace GlobalTheory.Per
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (ω : (Ainf l)ˣ), ∃ η : (Ainf l)ˣ, WittVector.frobenius (η : Ainf l) = ω * η := by
  intro l _ ω
  obtain ⟨η, ⟨u, rfl⟩, h⟩ := GlobalTheory.Per.LangUnit.lang_unit (p := l) (k := OCb l)
    (OCb_exists_root l) (ω : Ainf l) ω.isUnit
  exact ⟨u, h⟩
end GlobalTheory.Per
