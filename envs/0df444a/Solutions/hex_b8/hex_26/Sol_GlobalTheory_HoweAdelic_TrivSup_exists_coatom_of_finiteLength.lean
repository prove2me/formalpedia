-- Prove2me | solution 1 for GlobalTheory.HoweAdelic.TrivSup.exists_coatom_of_finiteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:04.103015+00:00
-- url     : https://prove2.me/submissions/28eac9fa-66a3-4379-8d23-29f0654ef39c

import Mathlib
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSB
import Definitions.hex_37.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoatomOfFiniteLength
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.HoweAdelic
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweAdelic GlobalTheory.HoweAdelic.TrivSup
namespace GlobalTheory.HoweAdelic.TrivSup
theorem _root_.solution {H T : Type} [Group H] [AddCommGroup T] [Module ℂ T] (Θ : Representation ℂ H T)
    (hf : IsFiniteLength (MonoidAlgebra ℂ H) Θ.asModule) (S : Subrepresentation Θ) (hS : S ≠ ⊤) :
    ∃ C : Subrepresentation Θ, IsCoatom C ∧ S ≤ C := by
  obtain ⟨hN, -⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hf
  have : IsCoatomic (Submodule (MonoidAlgebra ℂ H) Θ.asModule) := inferInstance
  have hc : IsCoatomic (Subrepresentation Θ) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := Θ)).isCoatomic_iff.2 this
  obtain h | ⟨C, hC, hle⟩ := hc.eq_top_or_exists_le_coatom S
  · exact absurd h hS
  · exact ⟨C, hC, hle⟩
end GlobalTheory.HoweAdelic.TrivSup
