-- Prove2me | solution 1 for GlobalTheory.AdaptedExists.rkK_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:03:17.684387+00:00
-- url     : https://prove2.me/submissions/59eb3f6b-301a-4e6e-a172-2a184f7233d9

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_AdaptedExists_exists_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
variable {E : Type} [Field E] {n : ℕ}
variable [NumberField E]
namespace GlobalTheory.AdaptedExists
theorem _root_.solution {A S : Submodule (𝓞 E) (Fin n → E)} (h : A ⊓ S = ⊥) :
    Formalism.HN.rkK (A ⊔ S) = Formalism.HN.rkK S + Formalism.HN.rkK A := by
  have h1 : Submodule.span E (A : Set (Fin n → E)) ⊓ Submodule.span E (S : Set (Fin n → E)) = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨c, hc, hA⟩ := exists_smul_mem hx.1
    obtain ⟨d, hd, hS⟩ := exists_smul_mem hx.2
    have : (c * d) • x ∈ A ⊓ S := ⟨by rw [mul_comm, mul_smul]; exact A.smul_mem _ hA,
      by rw [mul_smul]; exact S.smul_mem _ hS⟩
    rw [h, Submodule.mem_bot, smul_eq_zero] at this
    exact this.resolve_left (mul_ne_zero hc hd)
  have h2 : Submodule.span E ((A ⊔ S : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E)) =
      Submodule.span E (A : Set (Fin n → E)) ⊔ Submodule.span E (S : Set (Fin n → E)) := by
    refine le_antisymm (Submodule.span_le.2 fun x hx => ?_)
      (sup_le (Submodule.span_mono (le_sup_left : A ≤ A ⊔ S)) (Submodule.span_mono (le_sup_right : S ≤ A ⊔ S)))
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    exact Submodule.add_mem_sup (Submodule.subset_span hy) (Submodule.subset_span hz)
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span E (A : Set (Fin n → E)))
    (Submodule.span E (S : Set (Fin n → E)))
  rw [h1, finrank_bot, ← h2] at this
  unfold Formalism.HN.rkK
  omega
end GlobalTheory.AdaptedExists
