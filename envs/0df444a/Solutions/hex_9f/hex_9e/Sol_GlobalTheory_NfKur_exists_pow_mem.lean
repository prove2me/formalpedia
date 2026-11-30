-- Prove2me | solution 1 for GlobalTheory.NfKur.exists_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:14:38.861829+00:00
-- url     : https://prove2.me/submissions/cb92d737-da58-4eac-9786-a961b5928846

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_50.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterionStatement
import Definitions.hex_9f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedEmbeddingValues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM NumberField
noncomputable section
open GlobalTheory GlobalTheory.NfKur
variable {M : Type} [Field M] [NumberField M] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.NfKur
theorem _root_.solution (P : Ideal (𝓞 M)) [hP : P.IsPrime] (h0 : P ≠ ⊥) (hl : (l : 𝓞 M) ∈ P) :
    ∃ N : ℕ, 0 < N ∧ ∀ s n : 𝓞 M, s ∉ P → n ^ (l ^ N) - s ^ (l ^ N - 1) * n ∈ P := by
  classical
  haveI : P.IsMaximal := hP.isMaximal h0
  letI : Field (𝓞 M ⧸ P) := Ideal.Quotient.field P
  haveI : Finite (𝓞 M ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P h0
  letI : Fintype (𝓞 M ⧸ P) := Fintype.ofFinite _
  have hl0 : (l : 𝓞 M ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]; exact hl
  haveI : CharP (𝓞 M ⧸ P) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 hl0
  obtain ⟨N, -, hN⟩ := FiniteField.card (𝓞 M ⧸ P) l
  refine ⟨N, N.pos, fun s n hs => ?_⟩
  have hs0 : Ideal.Quotient.mk P s ≠ 0 := fun h => hs (Ideal.Quotient.eq_zero_iff_mem.1 h)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, map_pow, ← hN, FiniteField.pow_card,
    FiniteField.pow_card_sub_one_eq_one _ hs0, one_mul, sub_self]
end GlobalTheory.NfKur
