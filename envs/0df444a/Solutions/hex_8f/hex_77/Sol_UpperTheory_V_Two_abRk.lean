-- Prove2me | solution 1 for UpperTheory.V.Two.abRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:30:23.339953+00:00
-- url     : https://prove2.me/submissions/fea9ff6a-97af-4650-a311-b2a6e038238e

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
import Theorems.hex_d3.hex_35.Thm_UpperTheory_V_Two_fwRk
import Theorems.hex_c3.hex_e1.Thm_CompanionTheory_PlaceDict_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_73.hex_d8.Thm_UpperTheory_V_Two_abExists
import Theorems.hex_c5.hex_d2.Thm_UpperTheory_V_Two_abField
import Theorems.hex_4b.hex_15.Thm_UpperTheory_V_Two_abProps
import Theorems.hex_bf.hex_04.Thm_UpperTheory_V_Two_rkTransport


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
theorem _root_.solution (hFW : Published.FerreroWashington) (l : ℕ) [Fact l.Prime] (A : AbF)
    (hμ : ∀ (L : Type) [Field L] [NumberField L], IsAbField A L → HasMuQ l L) :
    ∃ r, ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω], XRk l 1 (cycU l (abU Ω A)) r := by
  obtain ⟨K, _, _, hK⟩ := abExists A
  haveI := (abProps A K hK).1
  obtain ⟨r, hr⟩ := fwRk hFW l K (hμ K hK)
  refine ⟨r, fun Ω _ _ _ => ?_⟩
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  letI : Algebra K Ω := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom.toAlgebra
  haveI : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  rw [← abField Ω A K hK]
  exact (rkTransport ℚ Ω K l 1 r).1 (hr Ω)
end UpperTheory.V.Two
