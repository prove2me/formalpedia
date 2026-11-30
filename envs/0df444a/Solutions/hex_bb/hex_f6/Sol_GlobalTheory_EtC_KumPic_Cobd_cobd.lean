-- Prove2me | solution 1 for GlobalTheory.EtC.KumPic.Cobd.cobd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T01:34:47.936235+00:00
-- url     : https://prove2.me/submissions/21efc72d-fb2d-4a6e-b9f1-485306304026

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwZ
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_86.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSecOfSubsingleton
import Definitions.hex_38.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneralLinearGroupDetMapFinOne
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_a5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerCocycleSubChernClassCoboundary
import Theorems.hex_65.hex_e5.Thm_GlobalTheory_EtC_KumPic_Cobd_res_id
import Theorems.hex_42.hex_6b.Thm_GlobalTheory_EtC_KumPic_Cobd_res_res
import Theorems.hex_ce.hex_9d.Thm_GlobalTheory_EtC_KumPic_Cobd_umap_id
import Theorems.hex_67.hex_3a.Thm_GlobalTheory_EtC_KumPic_Cobd_umap_comp
import Theorems.hex_e1.hex_08.Thm_GlobalTheory_EtC_KumPic_Cobd_ev_sub
import Theorems.hex_72.hex_70.Thm_GlobalTheory_EtC_KumPic_Cobd_ev_comp
import Theorems.hex_e0.hex_4d.Thm_GlobalTheory_EtC_KumPic_Cobd_sglZ
import Theorems.hex_19.hex_3e.Thm_GlobalTheory_EtC_KumPic_Cobd_face_two
import Theorems.hex_5d.hex_9a.Thm_GlobalTheory_EtC_KumPic_Cobd_face_zero
import Theorems.hex_9f.hex_e5.Thm_GlobalTheory_EtC_KumPic_Cobd_mkiff
import Theorems.hex_51.hex_67.Thm_GlobalTheory_EtC_KumPic_Cobd_sep_zero
import Theorems.hex_7d.hex_70.Thm_GlobalTheory_EtC_KumPic_Cobd_loc_mono
import Theorems.hex_4f.hex_d8.Thm_GlobalTheory_EtC_KumPic_Cobd_isUnit_of_sx
import Theorems.hex_40.hex_ed.Thm_GlobalTheory_EtC_KumPic_Cobd_eta_unique
import Theorems.hex_4d.hex_0f.Thm_GlobalTheory_EtC_KumPic_Cobd_thF_zero
import Theorems.hex_83.hex_42.Thm_GlobalTheory_EtC_KumPic_Cobd_thF_one
import Theorems.hex_97.hex_36.Thm_GlobalTheory_EtC_KumPic_Cobd_thF_nat
import Theorems.hex_ce.hex_b1.Thm_P2M_GlobalTheory_EtC_KumPic_Cobd_thF_one__8ba84e58a8dd
import Theorems.hex_94.hex_1a.Thm_P2M_GlobalTheory_EtC_KumPic_Cobd_thF_two__7a914a97bca9
import Theorems.hex_0a.hex_20.Thm_GlobalTheory_EtC_KumPic_Cobd_smap_sub
import Theorems.hex_d2.hex_f1.Thm_GlobalTheory_EtC_ClsSpec_ev_zero
import Theorems.hex_f5.hex_11.Thm_GlobalTheory_EtC_ClsSpec_lineUnit_face
import Theorems.hex_17.hex_45.Thm_GlobalTheory_EtC_ClsSpec_lineUnit_res
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_e6.hex_55.Thm_GlobalTheory_EtC_ClsSpec_res_id
import Theorems.hex_a6.hex_19.Thm_GlobalTheory_EtC_ClsSpec_smap_sub
import Theorems.hex_1c.hex_e7.Thm_GlobalTheory_EtC_ClsSpec_umap_comp
import Theorems.hex_55.hex_eb.Thm_GlobalTheory_EtC_CupSpec_ev_exists
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res
import Theorems.hex_d3.hex_13.Thm_GlobalTheory_EtC_CupSpec_ev_zero
import Theorems.hex_a2.hex_38.Thm_GlobalTheory_EtC_DescLoc_res_res
import Theorems.hex_c1.hex_78.Thm_GlobalTheory_EtC_KummerSplit_smap_sub
import Theorems.hex_37.hex_64.Thm_GlobalTheory_EtC_PicSpec_lineUnit_face
import Theorems.hex_6d.hex_02.Thm_GlobalTheory_EtC_PicSpec_lineUnit_res
import Theorems.hex_e4.hex_39.Thm_GlobalTheory_EtC_PicSpec_res_isZero
import Theorems.hex_9f.hex_31.Thm_GlobalTheory_EtC_PicSpec_sec_eq_zero
import Theorems.hex_5f.hex_b0.Thm_GlobalTheory_EtC_PicSpec_sec_map_add
import Theorems.hex_cf.hex_d4.Thm_GlobalTheory_EtC_PicSpec_sec_map_zero
import Theorems.hex_b2.hex_0b.Thm_GlobalTheory_EtC_PicSpec_unitSec_mul
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_cf.hex_c6.Thm_GlobalTheory_EtC_SemiMap_image_exists
import Theorems.hex_ec.hex_75.Thm_GlobalTheory_EtC_SemiMap_op_spec
import Theorems.hex_b4.hex_ec.Thm_GlobalTheory_EtC_Stair_loc_mono
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_EtC_TwMulSurj_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_T_etaleLocal_primitiveRoot_and_roots_of_unity
import Theorems.hex_b1.hex_12.Thm_GlobalTheory_T_firstChernClassTateTwist_cocycle_unique_natural_additive
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_TwMulOrder_loc_mono
import Theorems.hex_83.hex_16.Thm_GlobalTheory_TwSec_loc_mono
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_fa.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___succ_a37ea269c83a
import Theorems.hex_5a.hex_73.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KumPic
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumPic GlobalTheory.EtC.KumPic.Cobd
namespace GlobalTheory.EtC.KumPic.Cobd
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (E : Spc) (L : E ⟶ ofCat (glCat 1)), Inv q E → ∀ (φ : Gm ⟶ (res ℤ (twZ q)).X 0), (∀ (U : Scheme.{0}) (b : (Γ(U, ⊤))ˣ), IsUnit (q : Γ(U, ⊤)) → ∃ η : Sec ((res ℤ (twZ q)).X 0) U, ∀ (V : Scheme.{0}) (g : V ⟶ U) (v : (Γ(V, ⊤))ˣ), v ^ q = Units.map g.appTop.hom.toMonoidHom b → Sec.res g η = dv q φ V v) → ∀ (C : Shv ℤ) (a : Cocycle ((chains ℤ).obj E) (sgl C) 1) (w : Cocycle (sgl C) (res ℤ (twZ q)) 1), (∀ (U : Scheme.{0}) (x : Sx E 1 U) (v : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L x → Sec.map (w.1.v 0 1 (zero_add 1)) (ev a.1 1 0 (by simp) U x) = Sec.map ((res ℤ (twZ q)).d 0 1) (Sec.map φ (unitSec v))) → CohomologyClass.mk (zcomp a w rfl) = restrH (Int.castRingHom (ZMod q)) E (tw q 1) (1 + 1) (c1 q L) := by
  intro q _ E L hE φ hφ C a w hw
  obtain ⟨γ, hγ, hγ0, hγ1, hγ2⟩ := (GlobalTheory.T.firstChernClassTateTwist_cocycle_unique_natural_additive q).1 L hE
  obtain ⟨β, hβ⟩ := SemiMap.image_exists (restrMap (Int.castRingHom (ZMod q)) (tw q 1)) E 2 γ
  have hβc : restrH (Int.castRingHom (ZMod q)) E (tw q 1) (1 + 1) (c1 q L) = CohomologyClass.mk β := by
    rw [← hγ]; exact SemiMap.op_spec _ E 2 γ β hβ
  rw [hβc]
  have h2 : (1 : ℤ) + 1 = 2 := by norm_num
  change CohomologyClass.mk (zcomp a w h2) = _
  choose η hη using fun (U : Scheme.{0}) (x : Sx E 1 U) => hφ U (lineUnit L x) (isUnit_of_sx hE x)
  have ηnat : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E 1 U), Sec.res g (η U x) = η V (x.res g) := by
    intro V U g x
    refine eta_unique q φ (isUnit_of_sx hE (x.res g)) (lineUnit L (x.res g)) _ _ (fun V' g' v hv => ?_)
      (hη V (x.res g))
    rw [res_res]
    exact hη U x V' (g' ≫ g) v (by rw [umap_comp, ← PicSpec.lineUnit_res]; exact hv)
  have ηroot : ∀ (U : Scheme.{0}) (x : Sx E 1 U) (v : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L x → η U x = dv q φ U v := by
    intro U x v hv
    have := hη U x U (𝟙 U) v (by rw [umap_id]; exact hv)
    rwa [res_id] at this
  obtain ⟨θ, hθ⟩ := CupSpec.ev_exists (E := E) (I := res ℤ (twZ q)) (n := 1) (thF q η) (thF_nat q η ηnat)
  have hzc : (zcomp a w h2).1 = a.1.comp w.1 h2 := rfl
  have key1 : ∀ (U : Scheme.{0}) (x : Sx E 1 U) (v : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L x →
      ev (δ 1 2 θ - ((zcomp a w h2).1 - β.1)) 1 1 (by simp) U x = 0 := by
    intro U x v hv
    rw [ev_sub, ev_sub, CupSpec.ev_δ_succ (by norm_num) θ U 0 0 1 (by simp) (by simp) x, hzc,
      ev_comp a.1 w.1 h2 1 0 1 (by simp) (by simp) U x, hw U x v hv, hβ, hγ1 U x v hv,
      ← (restrMap (Int.castRingHom (ZMod q)) (tw q 1)).comm]
    simp only [hθ, thF_zero, thF_one', ηroot U x v hv, dv, smap_sub, smul_zero, Finset.sum_const_zero, add_zero]
    abel
  have key2 : ∀ (U : Scheme.{0}) (x : Sx E 2 U) (v u : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L (x.sub 0 1 (by omega)) →
      u ^ q = lineUnit L (x.sub 1 1 (by omega)) →
      ev (δ 1 2 θ - ((zcomp a w h2).1 - β.1)) 2 0 (by simp) U x = 0 := by
    intro U x v u hv hu
    rw [ev_sub, ev_sub, CupSpec.ev_δ_succ (by norm_num) θ U 1 (-1) 0 (by simp) (by simp) x, hzc,
      ev_comp a.1 w.1 h2 2 (-1) 0 (by simp) (by simp) U x,
      PicSpec.sec_eq_zero (sglZ C (-1) (by omega)) (ev a.1 2 (-1) _ U x), PicSpec.sec_map_zero, hβ,
      hγ2 U x v u hv hu, Fin.sum_univ_three]
    simp only [hθ, thF_two', thF_one, PicSpec.sec_map_zero]
    have e2 : η U (x.face 2) = dv q φ U v := ηroot U _ v (by rw [face_two]; exact hv)
    have e0 : η U (x.face 0) = dv q φ U u := ηroot U _ u (by rw [face_zero]; exact hu)
    have e1 : η U (x.face 1) = dv q φ U (v * u) := ηroot U _ (v * u) (by
      rw [PicSpec.lineUnit_face, face_two, face_zero, mul_pow, hv, hu, mul_comm])
    rw [e0, e1, e2]
    have hn2 : (2 : ℤ).negOnePow = 1 := by decide
    simp only [dv, PicSpec.unitSec_mul, PicSpec.sec_map_add, smap_sub, map_add, map_sub, hn2, one_smul, Fin.val_zero,
      Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, neg_smul]
    abel
  refine (mkiff _ _).2 ⟨θ, sub_eq_zero.mp (CupSpec.ev_ext _ _ fun p s h U x => ?_)⟩
  rw [CupSpec.ev_zero]
  match p with
  | 0 =>
    obtain rfl : s = 2 := by omega
    rw [ev_sub, ev_sub, CupSpec.ev_δ_zero (by norm_num) θ U 1 2 (by simp) h x, hθ, thF_zero, PicSpec.sec_map_zero, hzc,
      ev_comp a.1 w.1 h2 0 1 2 (by simp) h U x, PicSpec.sec_eq_zero (sglZ C 1 (by omega)) (ev a.1 0 1 _ U x),
      PicSpec.sec_map_zero, hβ, hγ0, map_zero]
    simp
  | 1 =>
    obtain rfl : s = 1 := by omega
    apply sep_zero
    refine loc_mono ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q U).2.2.2 (isUnit_of_sx hE x) (lineUnit L x)) fun V g ⟨v, hv⟩ => ?_
    rw [CupSpec.ev_res]
    exact key1 V (x.res g) v (by rw [PicSpec.lineUnit_res]; exact hv)
  | 2 =>
    obtain rfl : s = 0 := by omega
    apply sep_zero
    refine loc_mono ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q U).2.2.2 (isUnit_of_sx hE x) (lineUnit L (x.sub 0 1 (by omega))))
      fun V g ⟨v, hv⟩ => ?_
    rw [CupSpec.ev_res]
    apply sep_zero
    refine loc_mono ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q V).2.2.2 (isUnit_of_sx hE (x.res g)) (lineUnit L ((x.res g).sub 1 1 (by omega))))
      fun V' g' ⟨u, hu⟩ => ?_
    rw [CupSpec.ev_res]
    refine key2 V' ((x.res g).res g') (Units.map g'.appTop.hom.toMonoidHom v) u ?_ ?_
    · rw [CupSpec.sub_res, CupSpec.sub_res, PicSpec.lineUnit_res, PicSpec.lineUnit_res, ← hv, map_pow]
    · rw [CupSpec.sub_res, PicSpec.lineUnit_res]; exact hu
  | p + 3 =>
    exact PicSpec.sec_eq_zero (PicSpec.res_isZero _ s (by omega)) _
end GlobalTheory.EtC.KumPic.Cobd
