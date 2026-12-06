-- Prove2me | solution 1 for GlobalTheory.BesselChar.JointSplit.unip_iff_of_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:48:05.363908+00:00
-- url     : https://prove2.me/submissions/a0146a7e-8f51-410b-8dfa-971c26d4d133

import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_a8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentMatrixIffJointlyBijectivePair
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_BesselChar_JointSplit_fwd
import Theorems.hex_07.hex_83.Thm_GlobalTheory_BesselChar_JointSplit_bwd
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.BesselChar GlobalTheory.BesselChar.JointSplit
variable {A R₁ R₂ : Type} [CommRing A] [CommRing R₁] [CommRing R₂]
namespace GlobalTheory.BesselChar.JointSplit
theorem _root_.solution : ∀ {A R₁ R₂ : Type} [CommRing A] [CommRing R₁] [CommRing R₂] (f : A →+* R₁) (g : A →+* R₂), (∀ y, f y = 0 → g y = 0 → y = 0) → (∀ a b, ∃ y, f y = a ∧ g y = b) → ∀ {n ρ : ℕ} (E : Matrix (Fin n) (Fin ρ) A) (K : Matrix (Fin ρ) (Fin n) A) (M : Matrix (Fin n) (Fin n) A), GlobalTheory.BesselChar.Unip E K M ↔ GlobalTheory.BesselChar.Unip (E.map f) (K.map f) (M.map f) ∧ GlobalTheory.BesselChar.Unip (E.map g) (K.map g) (M.map g) := by
  intro A R₁ R₂ _ _ _ f g hinj hsurj n ρ E K M
  refine ⟨fun h => ⟨fwd f g hinj hsurj E K M h, fwd g f (fun y hg hf => hinj y hf hg)
    (fun a b => (hsurj b a).imp fun _ h => h.symm) E K M h⟩, fun h => bwd f g hinj hsurj E K M h.1 h.2⟩
end GlobalTheory.BesselChar.JointSplit
