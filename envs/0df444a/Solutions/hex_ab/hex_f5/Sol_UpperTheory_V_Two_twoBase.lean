-- Prove2me | solution 1 for UpperTheory.V.Two.twoBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:34.588078+00:00
-- url     : https://prove2.me/submissions/71af6d01-75ce-4e39-a167-0136fca08c76

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_3f.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevUAnti
import Definitions.hex_49.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevelRk
import Definitions.hex_06.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbExists
import Definitions.hex_b9.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbProps
import Definitions.hex_d2.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbField
import Definitions.hex_13.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_RkTransport
import Definitions.hex_69.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GenOfRk
import Definitions.hex_b7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CharStep
import Definitions.hex_cc.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_OrbTwo
import Definitions.hex_56.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneTwo
import Definitions.hex_4d.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_QuadStep
import Definitions.hex_91.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_HasMuQ
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbBasic
import Definitions.hex_6f.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_DegBasic
import Definitions.hex_25.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LayerFn
import Definitions.hex_d9.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CompIndex
import Definitions.hex_92.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ShaTwo
import Definitions.hex_90.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IsAlgClosureRat
import Theorems.hex_33.hex_e6.Thm_UpperTheory_V_Two_isAlgClosure_rat
import Theorems.hex_c3.hex_e1.Thm_CompanionTheory_PlaceDict_lift
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_17.hex_7d.Thm_UpperTheory_V_Kum_fnCyc
import Theorems.hex_16.hex_8d.Thm_UpperTheory_V_Kum_galOfCyc
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_c5.hex_d2.Thm_UpperTheory_V_Two_abField
import Theorems.hex_4b.hex_15.Thm_UpperTheory_V_Two_abProps
import Theorems.hex_b1.hex_6f.Thm_UpperTheory_V_Two_compIndex
import Theorems.hex_93.hex_93.Thm_UpperTheory_V_Two_degBasic
import Theorems.hex_50.hex_ce.Thm_UpperTheory_V_Two_hasMuQ
import Theorems.hex_28.hex_0f.Thm_UpperTheory_V_Two_layerFn
import Theorems.hex_37.hex_73.Thm_UpperTheory_V_Two_modulus_adjoinISqrtNegPrimes
import Theorems.hex_bc.hex_56.Thm_UpperTheory_V_Two_shaTwo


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
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Two
namespace UpperTheory.V.Two
theorem _root_.solution (M : AbF) (q d : ℕ) (hp : PrimePair M.m q d) (L : Type) [Field L] [NumberField L]
    (hL : IsAbField (base2 M q d) L) : Win.TwoBase M q d L := by
  obtain ⟨hq, -, hd, -, -⟩ := hp
  obtain ⟨-, h1, h2⟩ := abProps _ L hL
  have hμ := hasMuQ.2.2 M q d L hL
  refine ⟨hμ, h1 ▸ degBasic.2.2.2 M q d hq hd, ?_, fun e _ E _ _ hE => ?_⟩
  · rwa [modulus_adjoinISqrtNegPrimes M hq.pos hd.pos, mul_comm M.m 4] at h2
  · haveI := isAlgClosure_rat L (AlgebraicClosure L)
    letI : Algebra E (AlgebraicClosure L) := (IsAlgClosed.lift : E →ₐ[ℚ] AlgebraicClosure L).toRingHom.toAlgebra
    obtain ⟨ζ, hζ⟩ := hμ
    obtain ⟨m, hm, hlay⟩ := layerFn L (AlgebraicClosure L) 2 (e + 2) ⟨ζ ^ 2, hζ.pow (by norm_num) (by norm_num)⟩
    haveI := (fnCyc L (AlgebraicClosure L) 2 (e + 2)).1
    have e1 := galOfCyc ℚ (AlgebraicClosure L) 2 (e + 2) L (Fn L (AlgebraicClosure L) 2 (e + 2))
    rw [abField _ _ L hL] at e1
    obtain ⟨a, b⟩ := compIndex (AlgebraicClosure L) M e q d E hq hd hE
    exact ⟨m, Fn L (AlgebraicClosure L) 2 (e + 2), inferInstance, inferInstance, inferInstance, hlay, hm,
      fun k _ => shaTwo (AlgebraicClosure L) E _ k (e1 ▸ a) (e1 ▸ b)⟩
end UpperTheory.V.Two
