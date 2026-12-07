-- Prove2me | solution 1 for UpperTheory.V.Two.levelRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:32.836463+00:00
-- url     : https://prove2.me/submissions/7a6a9e13-a1ec-485d-8a12-dfb30ef77070

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_44.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CardClDual
import Definitions.hex_ae.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullOnto
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_49.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevelRk
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_17.hex_7d.Thm_UpperTheory_V_Kum_fnCyc
import Theorems.hex_16.hex_8d.Thm_UpperTheory_V_Kum_galOfCyc
import Theorems.hex_dd.hex_8a.Thm_UpperTheory_V_Kum_pullOnto
import Theorems.hex_45.hex_14.Thm_UpperTheory_V_Two_cardClDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise
namespace UpperTheory.V.Two
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (n r : ℕ), 2 ≤ n → Nat.card (ClassGroup (𝓞 (Fn F Ω l n)) ⧸ (powMonoidHom l : ClassGroup (𝓞 (Fn F Ω l n)) →* ClassGroup (𝓞 (Fn F Ω l n))).range) ≤ l ^ r → XRk l 1 (Un F Ω l n) r := by
  intro F Ω _ _ _ _ _ l _ n r hn hc
  haveI := (fnCyc F Ω l n).1
  have htop : galOf F F Ω = ⊤ := by
    refine eq_top_iff.2 fun σ _ => ?_
    intro x
    exact σ.commutes x
  have hU : Un F Ω l n = galOf F (Fn F Ω l n) Ω := by
    unfold Un
    rw [galOfCyc F Ω l n F (Fn F Ω l n), htop]
  have hmap := pullOnto F Ω (Fn F Ω l n) (Un F Ω l n) hU.le 1 (ZMod l) (ZMod l) one_ne_zero hU.ge
    (Or.inl ((fnCyc F Ω l n).2.2 hn))
  obtain ⟨hfin, hcard⟩ := cardClDual (Fn F Ω l n) l 1
  unfold XRk CardLe
  rw [← hmap]
  have hsurj := LinearMap.submoduleMap_surjective (clPull (Fn F Ω l n) hU.le (ZMod l) (ZMod l)) (ClDual (Fn F Ω l n) 1 (ZMod l) (ZMod l))
  exact ⟨Finite.of_surjective _ hsurj, (Nat.card_le_card_of_surjective _ hsurj).trans (hcard.trans hc)⟩
end UpperTheory.V.Two
