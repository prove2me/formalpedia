-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyMap_cupPairing_zmodMul___f1b5b5f9fb75
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:18:47.03779+00:00
-- url     : https://prove2.me/submissions/7ea6ff4b-9ff1-443f-b3c0-69a37f34da0a

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
import Theorems.hex_bd.hex_60.Thm_P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___c5374ac31e72
import Theorems.hex_bc.hex_f1.Thm_P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___d651c53dd9c7
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_0d.hex_c9.Thm_GroundTheory_ProfCoh_cohomologyMap_cupPairing
import Theorems.hex_01.hex_7d.Thm_P2M_GroundTheory_ProfCoh_cupPairing___eq_8281a086232c
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K))
    (x : cohomology (zmodRep.{0} W n) 1)
    (y : cohomology (Rep.res W.subtype (galUnits.{0} K Ksep)) 0) :
    (cohomologyMap (kummerSeqOpen (K := K) (Ksep := Ksep) n W).f 2).hom
        (cupPairing (zmodMulPairing n (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n))
          (nsmul_res_galRootsOfUnity_eq_zero hn W)) (show 1 + 1 = 2 from rfl) x
          ((δ (kummerSeqOpen_shortExact hn W) 0 1 rfl).hom y)) =
      cupPairing (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep))) (show 2 + 0 = 2 from rfl)
        ((δ (bockSeq_shortExact W n (ne_zero_of_natCast_ne_zero' hn)) 1 2 rfl).hom x) y := by
  have h := cupPairing_δ_eq (S := bockSeq W n) (T := kummerSeqOpen (K := K) (Ksep := Ksep) n W)
    (p := 1) (p' := 2) (q := 0) (q' := 1) (n := 2)
    (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep)))
    (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep)))
    (zmodMulPairing n (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n))
      (nsmul_res_galRootsOfUnity_eq_zero hn W) ≫ (kummerSeqOpen (K := K) (Ksep := Ksep) n W).f)
    (bockSeq_kummerSeqOpen_compat₁₂ W) (bockSeq_kummerSeqOpen_compat₂₃ hn W)
    (bockSeq_shortExact W n (ne_zero_of_natCast_ne_zero' hn)) (kummerSeqOpen_shortExact hn W)
    rfl rfl rfl rfl x y
  have h1 : ((-1 : ULift.{0} ℤ) ^ (1 + 1)) = 1 := by norm_num
  rw [h1] at h
  exact (cohomologyMap_cupPairing _ _ _ _ _).trans (h.trans (@one_smul _ _ _
    (cohomology (Rep.res W.subtype (galUnits.{0} K Ksep)) 2).isModule.toMulAction _)).symm
end GroundTheory.ProfCoh
