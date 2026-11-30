-- Prove2me | solution 1 for GlobalTheory.Shin.DescentAll.mem_zpowers_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:16:14.505351+00:00
-- url     : https://prove2.me/submissions/36f1a785-5b39-4ef8-9b32-326e5cb1795e

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegulStatement
import Definitions.hex_3c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListPropertiesStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnitStatement
import Definitions.hex_70.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraIsotypicPartStatement
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInCharacterIsotypicPartSelfStatement
import Definitions.hex_28.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftHarishChandraInductionEqTwistedStatement
import Definitions.hex_a1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsCuspDivisibleDegree
import Definitions.hex_0f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsCuspOfDegreeNotDvd
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAllPreservesDegreeAndRegularity
import Definitions.hex_ec.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGermBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.DescentAll
namespace GlobalTheory.Shin.DescentAll
theorem _root_.solution {F F' : Type} [Field F] [Field F'] [Algebra F F'] [Finite F']
    (s : F' ≃ₐ[F] F') (hl : (Module.finrank F F').Prime) (hs : s ≠ 1) :
    ∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s := by
  haveI : Finite F := Finite.of_injective _ (algebraMap F F').injective
  haveI : Fintype F := Fintype.ofFinite F
  haveI : Fintype F' := Fintype.ofFinite F'
  haveI : FiniteDimensional F F' := Module.Finite.of_finite
  haveI : IsGalois F F' := inferInstance
  haveI : Fact (Module.finrank F F').Prime := ⟨hl⟩
  have hc : Nat.card (F' ≃ₐ[F] F') = Module.finrank F F' := IsGalois.card_aut_eq_finrank F F'
  intro t
  rw [zpowers_eq_top_of_prime_card hc hs]
  exact Subgroup.mem_top t
end GlobalTheory.Shin.DescentAll
