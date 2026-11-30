-- Prove2me | solution 1 for UpperTheory.V.Chr.H0_local_card_bounded_of_cls_ker_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:09:06.15543+00:00
-- url     : https://prove2.me/submissions/b3def1c5-1c6f-4116-a9d8-2f3751767cbc

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_c5.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_H0Nu
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_f1.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_NuLeBound
import Definitions.hex_2d.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_H0LocalCardBoundedOfClsKerLeKer
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f5.hex_08.Thm_UpperTheory_V_Chr_clsOnto
import Theorems.hex_af.hex_ea.Thm_UpperTheory_V_Chr_h0Nu
import Theorems.hex_bd.hex_bf.Thm_UpperTheory_V_Chr_placesQ
import Theorems.hex_5c.hex_fd.Thm_UpperTheory_V_LDataCardLeFinrank_nuLeBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
namespace UpperTheory.V.Chr
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (N : ℕ) [NeZero N] (e : ℕ) (ψ : G ℚ Ω →* Oˣ), e ≠ 0 → (cls ℚ Ω N).ker ≤ ψ.ker →
          (∀ (A : ValuationSubring Ω) (U : Subgroup (G ℚ Ω)), A.valuation (l : Ω) < 1 → Ine (F := ℚ) A ≤ U →
            h0 l e ψ U ≤ (LDataCardLeFinrank.nuBound l N e : ℕ∞) * eO l O) ∧ h0 l e ψ ⊤ ≤ (LDataCardLeFinrank.nuBound l N e : ℕ∞) * eO l O := by
  intro Ω _ _ _ l hl O _ _ _ _ _ N _ e ψ he hψ
  have key : ∀ (A : ValuationSubring Ω) (U : Subgroup (G ℚ Ω)), A.valuation (l : Ω) < 1 → Ine (F := ℚ) A ≤ U →
      h0 l e ψ U ≤ (LDataCardLeFinrank.nuBound l N e : ℕ∞) * eO l O := by
    intro A U hA hU
    have h1 := (h0Nu ℚ Ω l O e ψ U).1 (Ine (F := ℚ) A ⊓ (cls ℚ Ω N).ker) (inf_le_left.trans hU)
    have h2 := (h0Nu ℚ Ω l O e ψ (Ine (F := ℚ) A ⊓ (cls ℚ Ω N).ker)).2 (inf_le_right.trans hψ)
    have h3 := LDataCardLeFinrank.nuLeBound l N e _ ((clsOnto Ω N).2 l A hA) he
    exact h1.trans (h2.trans (mul_le_mul_left h3 _))
  obtain ⟨A, hA⟩ := (placesQ Ω).1 l hl.out
  exact ⟨key, key A ⊤ hA le_top⟩
end UpperTheory.V.Chr
