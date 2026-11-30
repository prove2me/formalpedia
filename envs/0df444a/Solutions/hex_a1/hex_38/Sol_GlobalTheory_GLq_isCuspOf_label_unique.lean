-- Prove2me | solution 1 for GlobalTheory.GLq.isCuspOf_label_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:57:03.766169+00:00
-- url     : https://prove2.me/submissions/86c750f7-6799-4e1f-b05b-e13a35b2d536

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeCardMulCardSupport
import Definitions.hex_f0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardProperSubfieldElementsLt
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIrreducibleCharpolyMemRootsBar
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLn
import Theorems.hex_0a.hex_de.Thm_GlobalTheory_GLq_LabelUnique_label_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq
namespace GlobalTheory.GLq
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (L : LabelDatum g), 5 ≤ g → ∀ (d : ℕ)
    (P P' : (ZMod g)[X]) (χ χ' : Gn g d → ℂ), IsCuspOf L P χ →
      (IsCuspOf L P' χ → P = P') ∧ (Green → IsCuspOf L P χ' → χ = χ') := by
  intro g _ L hg d P P' χ χ' h
  refine ⟨fun h' => LabelUnique.label_eq L hg d P P' χ h h', fun hG h' => ?_⟩
  obtain ⟨τ, hτ, -, hall⟩ := hG g L d h.2.1.1
  obtain ⟨Q, hQ, rfl⟩ := hall χ h.2.1
  obtain ⟨Q', hQ', rfl⟩ := hall χ' h'.2.1
  have e1 := LabelUnique.label_eq L hg d P Q _ h (hτ Q hQ).1
  have e2 := LabelUnique.label_eq L hg d P Q' _ h' (hτ Q' hQ').1
  rw [← e1, ← e2]
end GlobalTheory.GLq
