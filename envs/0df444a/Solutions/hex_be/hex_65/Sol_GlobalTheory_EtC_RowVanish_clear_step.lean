-- Prove2me | solution 1 for GlobalTheory.EtC.RowVanish.clear_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:02:07.646997+00:00
-- url     : https://prove2.me/submissions/a5908324-2641-4e9a-aca8-a316f1e3130e

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPos
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RowVanish
open GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
variable {R : Type} [CommRing R] {F : Shv R}
namespace GlobalTheory.EtC.RowVanish
theorem _root_.solution {K L : Cx R} {n : ℤ} (z : Cocycle K L n) (k : ℕ)
    (hv : ∀ p q (hpq : p + n = q), -(k : ℤ) < p → z.1.v p q hpq = 0) (γ : Cochain K L (n - 1))
    (h1 : ∀ p q (hpq : p + n = q), -(k : ℤ) < p → (δ (n - 1) n γ).v p q hpq = 0)
    (h2 : ∀ q (hpq : -(k : ℤ) + n = q), (δ (n - 1) n γ).v (-(k : ℤ)) q hpq = z.1.v (-(k : ℤ)) q hpq) :
    ∃ z' : Cocycle K L n, CohomologyClass.mk z' = CohomologyClass.mk z ∧
      ∀ p q (hpq : p + n = q), -((k + 1 : ℕ) : ℤ) < p → z'.1.v p q hpq = 0 := by
  let c : Cocycle K L n := Cocycle.mk (δ (n - 1) n γ) (n + 1) (by omega) (δ_δ _ _ _ _)
  refine ⟨z - c, ?_, ?_⟩
  · rw [CohomologyClass.mk_sub, sub_eq_self, CohomologyClass.mk_eq_zero_iff,
      mem_coboundaries_iff _ (n - 1) (by omega)]
    exact ⟨γ, rfl⟩
  · intro p q hpq hp
    rw [Cocycle.coe_sub, Cochain.sub_v]
    change z.1.v p q hpq - (δ (n - 1) n γ).v p q hpq = 0
    rcases lt_or_eq_of_le (show -(k : ℤ) ≤ p by omega) with h | h
    · rw [hv p q hpq h, h1 p q hpq h, sub_zero]
    · subst h
      rw [h2, sub_self]
end GlobalTheory.EtC.RowVanish
