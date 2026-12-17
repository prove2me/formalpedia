-- Prove2me | solution 1 for UpperTheory.Gal.G1.gen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:32:51.86351+00:00
-- url     : https://prove2.me/submissions/b68cf768-c60d-4047-a6e4-cd297ed8b0d4

import Mathlib
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_AuxiliaryInertOddPrime
import Definitions.hex_7e.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PrimeProj
import Definitions.hex_6f.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_DatExOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c0.hex_ad.Thm_GlobalTheory_ZH_RatModel_Lat_Frame_div_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.Gal.W2.Seed UpperTheory.Gal.Int.Geo GlobalTheory.CongL
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G1
namespace UpperTheory.Gal.G1
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (A : Arith E) (x : E) (f : ℚ) (hf : f ≠ 0)
    (h : 2 * (A.ω : E) - (A.tr : E) = (f : E) * x) : Pl.Gen A x := by
  have hf' : (f : E) ≠ 0 := by exact_mod_cast hf
  constructor
  · have e : (A.ω : E) = ((A.tr : E) + (f : E) * x) / 2 := by rw [← h]; ring
    rw [e]
    exact div_mem (add_mem (intCast_mem _ _) (mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ x)))
      (ofNat_mem _ 2)
  · have e : x = (2 * (A.ω : E) - (A.tr : E)) / (f : E) := by rw [h]; field_simp
    rw [e]
    exact div_mem (sub_mem (mul_mem (ofNat_mem _ 2) (IntermediateField.mem_adjoin_simple_self ℚ _)) (intCast_mem _ _))
      (SubfieldClass.ratCast_mem _ _)
end UpperTheory.Gal.G1
