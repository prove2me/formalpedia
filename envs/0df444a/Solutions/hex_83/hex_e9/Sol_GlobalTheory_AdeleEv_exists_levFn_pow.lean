-- Prove2me | solution 1 for GlobalTheory.AdeleEv.exists_levFn_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:01:55.700431+00:00
-- url     : https://prove2.me/submissions/323fa6c4-a088-4a97-b6c0-6f8407737259

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Formalism.L2.DIV
open GlobalTheory GlobalTheory.AdeleEv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.AdeleEv
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} {LL : Type} [CommRing LL]
    (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (D : LevDat E LL n) : ∃ M : ℕ, 0 < M ∧ ∀ x, levFn β D x ^ M = 1 := by
  classical
  haveI : ∀ PP : Pl E, Finite (kP PP) := fun PP => Ideal.finiteQuotientOfFreeOfNeBot _ PP.ne_bot
  have key : ∀ {G : Type} [Group G] (f : G →* LLˣ) (g : G) (M : ℕ), Nat.card G ∣ M → f g ^ M = 1 := by
    rintro G _ f g _ ⟨c, rfl⟩
    rw [← map_pow, pow_mul, pow_card_eq_one', one_pow, map_one]
  have hP : ∀ PP ∈ D.Pg ∪ D.Q, Nat.card (kP PP)ˣ ∣ Nat.card D.P.H * ∏ PP ∈ D.Pg ∪ D.Q, Nat.card (kP PP)ˣ := fun PP h =>
    (Finset.dvd_prod_of_mem (fun PP : Pl E => Nat.card (kP PP)ˣ) h).mul_left _
  refine ⟨Nat.card D.P.H * ∏ PP ∈ D.Pg ∪ D.Q, Nat.card (kP PP)ˣ,
    Nat.mul_pos Nat.card_pos (Finset.prod_pos fun _ _ => Nat.card_pos), fun x => ?_⟩
  have hH : Nat.card D.P.H ∣ Nat.card D.P.H * ∏ PP ∈ D.Pg ∪ D.Q, Nat.card (kP PP)ˣ := dvd_mul_right _ _
  generalize Nat.card D.P.H * ∏ PP ∈ D.Pg ∪ D.Q, Nat.card (kP PP)ˣ = M at hP hH
  unfold levFn
  rw [mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, Finset.prod_eq_one, Finset.prod_eq_one, mul_one, mul_one]
  · unfold ext1
    split_ifs
    · exact key _ _ _ hH
    · exact one_pow _
  · exact fun PP h => key _ _ _ (hP PP (Finset.mem_union_right _ h))
  · intro PP h
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun c _ => key _ _ _ (hP PP (Finset.mem_union_left _ h))
end GlobalTheory.AdeleEv
