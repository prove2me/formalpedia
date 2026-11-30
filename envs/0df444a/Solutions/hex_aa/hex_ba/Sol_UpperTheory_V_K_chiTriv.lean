-- Prove2me | solution 1 for UpperTheory.V.K.chiTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:55:51.031131+00:00
-- url     : https://prove2.me/submissions/0b043e3d-1235-497d-9b40-1e7a9616a80d

import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ChiTriv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_94.hex_c8.Thm_GlobalTheory_TateLimit_redChar_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology GlobalTheory.TateLimit UpperTheory.V UpperTheory.V.Kum UpperTheory.V.K
namespace UpperTheory.V.K
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (D : LData L Ω l), HasMuQ l L → ∀ g, redChar D.chi 1 g = 1 := by
  intro l hl L Ω _ _ _ _ _ D hμ g
  obtain ⟨ζ, hζ⟩ : ∃ ζ : L, IsPrimitiveRoot ζ (l ^ 1) := by
    obtain ⟨ζ, hζ⟩ := hμ
    rw [pow_one]
    by_cases h2 : l = 2
    · rw [if_pos h2] at hζ
      exact ⟨ζ ^ 2, hζ.pow (by norm_num) (by rw [h2])⟩
    · rw [if_neg h2] at hζ
      exact ⟨ζ, hζ⟩
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  haveI : NeZero l := ⟨hl.out.ne_zero⟩
  haveI hE : ∀ i, HasEnoughRootsOfUnity Ω (l ^ i) := fun i => inferInstance
  have hζ' : IsPrimitiveRoot (algebraMap L Ω ζ) (l ^ 1) := hζ.map_of_injective (algebraMap L Ω).injective
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have hc : D.chi (QuotientGroup.mk g) = cyclotomicCharacter Ω l g.toRingEquiv := DFunLike.congr_fun D.hchi g
  apply Units.ext
  rw [redChar_coe, hc, Units.val_one, cyclotomicCharacter.toZModPow]
  refine (modularCyclotomicCharacter.unique Ω _ _ fun t ht => ?_).symm
  have ht' : (t : Ω) ^ l ^ 1 = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ ht', pow_one]
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one ht'
  rw [← hi, ← map_pow]
  exact g.commutes _
end UpperTheory.V.K
