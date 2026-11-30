-- Prove2me | solution 1 for GlobalTheory.RatIsoFrame.rmap_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:10:43.951153+00:00
-- url     : https://prove2.me/submissions/78e6af4b-0934-4006-a937-1d1b4acf5dd9

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent
import Theorems.hex_d8.hex_8b.Thm_GlobalTheory_RatIsoFrame_bl_apply
import Theorems.hex_7c.hex_2c.Thm_GlobalTheory_RatIsoFrame_crd_apply
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_RatIsoFrame_herm0
import Theorems.hex_80.hex_f7.Thm_GlobalTheory_RatIsoFrame_gram
import Theorems.hex_1f.hex_5e.Thm_GlobalTheory_RatIsoFrame_zz_eq
import Theorems.hex_65.hex_96.Thm_GlobalTheory_RatIsoFrame_nil_perp
import Theorems.hex_3c.hex_ee.Thm_GlobalTheory_RatIsoFrame_nil_isom
import Theorems.hex_1b.hex_85.Thm_GlobalTheory_RatIsoFrame_rem_all
import Theorems.hex_68.hex_62.Thm_GlobalTheory_RatIsoFrame_rmap_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


attribute [local simp] GlobalTheory.RatIsoFrame.bl_apply

set_option autoImplicit false
open Matrix
noncomputable section
open scoped BigOperators
open GlobalTheory GlobalTheory.RatIsoFrame
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (H : Formalism.HermitianLatticeCounting.S6.HermSpace K V) {r : ℕ}
namespace GlobalTheory.RatIsoFrame
theorem _root_.solution (e f e' f' : Fin r → V) (z z' : V) (hee : ∀ a b, H.B (e a) (e b) = 0) (hff : ∀ a b, H.B (f a) (f b) = 0)
    (hef : ∀ a b, H.B (e a) (f b) = if a = b then 1 else 0)
    (hez : ∀ a, H.B (e a) z = 0) (hfz : ∀ a, H.B (f a) z = 0) (hzz : H.B z z ≠ 0) (he'e : ∀ a b, H.B (e' a) (e' b) = 0) (hf'f : ∀ a b, H.B (f' a) (f' b) = 0)
    (he'f : ∀ a b, H.B (e' a) (f' b) = if a = b then 1 else 0)
    (he'z : ∀ a, H.B (e' a) z' = 0) (hf'z : ∀ a, H.B (f' a) z' = 0)
    (hsp : ∀ a, e a ∈ Submodule.span K (Set.range e')) (hzd : z' - z ∈ Submodule.span K (Set.range e))
    (v v' : V) : H.B (rmap H e f z e' f' z' v) (rmap H e f z e' f' z' v') = H.B v v' := by
  have hzz' : H.B z' z' = H.B z z := zz_eq H e z z' hee hez hzd
  have hzz'0 : H.B z' z' ≠ 0 := hzz' ▸ hzz
  obtain ⟨a1, a2, a3, a4, a5⟩ := rem_all H e f e' f' z z' he'e hf'f he'f he'z hf'z hzz'0 hsp hzd v
  obtain ⟨b1, b2, b3, b4, b5⟩ := rem_all H e f e' f' z z' he'e hf'f he'f he'z hf'z hzz'0 hsp hzd v'
  have hv : H.B v v' = H.B (crd H e' f' z' e' f' z' v + (v - crd H e' f' z' e' f' z' v)) (crd H e' f' z' e' f' z' v' + (v' - crd H e' f' z' e' f' z' v')) := by
    simp only [add_sub_cancel]
  rw [hv, rmap_apply, rmap_apply]
  generalize v - crd H e' f' z' e' f' z' v = w at a1 a2 a3 a4 a5 ⊢
  generalize v' - crd H e' f' z' e' f' z' v' = w' at b1 b2 b3 b4 b5 ⊢
  obtain ⟨n1, n2, n3⟩ := nil_perp H e f z hee hff hef hez hfz _ a4
  obtain ⟨m1, m2, m3⟩ := nil_perp H e f z hee hff hef hez hfz _ b4
  have b1' : ∀ a, H.B (e' a) w' = 0 := fun a => herm0 H (b1 a)
  have b2' : ∀ a, H.B (f' a) w' = 0 := fun a => herm0 H (b2 a)
  have b3' : H.B z' w' = 0 := herm0 H b3
  have m1' : ∀ a, H.B (e a) (nil H e f w') = 0 := fun a => herm0 H (m1 a)
  have m2' : ∀ a, H.B (f a) (nil H e f w') = 0 := fun a => herm0 H (m2 a)
  have m3' : H.B z (nil H e f w') = 0 := herm0 H (m3.trans b5)
  have hA : H.B (crd H e' f' z' e f z v) (crd H e' f' z' e f z v') = H.B (crd H e' f' z' e' f' z' v) (crd H e' f' z' e' f' z' v') := by
    rw [crd_apply, crd_apply, crd_apply, crd_apply, gram H e f z hee hff hef hez hfz,
      gram H e' f' z' he'e hf'f he'f he'z hf'z, hzz']
  have c1 : H.B (crd H e' f' z' e f z v) (nil H e f w') = 0 := by
    rw [crd_apply]; simp only [map_add, map_sub, map_neg, map_sum, map_smul, map_smulₛₗ, map_zero, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_zero, mul_ite, ite_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, starRingEnd_apply, star_zero, star_one, m1', m2', m3']
  have c2 : H.B (nil H e f w) (crd H e' f' z' e f z v') = 0 := by
    rw [crd_apply]; simp only [map_add, map_sub, map_neg, map_sum, map_smul, map_smulₛₗ, map_zero, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_zero, mul_ite, ite_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, starRingEnd_apply, star_zero, star_one, n1, n2, n3, a5]
  have c3 : H.B (crd H e' f' z' e' f' z' v) w' = 0 := by
    rw [crd_apply]; simp only [map_add, map_sub, map_neg, map_sum, map_smul, map_smulₛₗ, map_zero, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_zero, mul_ite, ite_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, starRingEnd_apply, star_zero, star_one, b1', b2', b3']
  have c4 : H.B w (crd H e' f' z' e' f' z' v') = 0 := by
    rw [crd_apply]; simp only [map_add, map_sub, map_neg, map_sum, map_smul, map_smulₛₗ, map_zero, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_zero, mul_ite, ite_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, starRingEnd_apply, star_zero, star_one, a1, a2, a3]
  simp only [map_add, LinearMap.add_apply]
  rw [hA, c1, c2, c3, c4, nil_isom H e f hee _ _ a4 b4]
end GlobalTheory.RatIsoFrame
