-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.mv_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:18:51.575131+00:00
-- url     : https://prove2.me/submissions/48c0f20e-3e4b-4d32-a173-e58000caa1c3

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover
import Theorems.hex_de.hex_b7.Thm_UpperTheory_MayerVietorisKummerChernClass_face_map
import Theorems.hex_74.hex_51.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_ext
import Theorems.hex_5f.hex_f9.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_pull
import Theorems.hex_15.hex_b0.Thm_UpperTheory_MayerVietorisKummerChernClass_F2
import Theorems.hex_09.hex_a1.Thm_UpperTheory_MayerVietorisKummerChernClass_F3
import Theorems.hex_d9.hex_06.Thm_UpperTheory_MayerVietorisKummerChernClass_F5
import Theorems.hex_2c.hex_be.Thm_UpperTheory_MayerVietorisKummerChernClass_sec_map_neg
import Theorems.hex_7f.hex_14.Thm_UpperTheory_MayerVietorisKummerChernClass_sec_map_zero
import Theorems.hex_63.hex_f4.Thm_UpperTheory_MayerVietorisKummerChernClass_cmp_kappa
import Theorems.hex_bd.hex_d3.Thm_UpperTheory_MayerVietorisKummerChernClass_exists_tau
import Theorems.hex_95.hex_b9.Thm_UpperTheory_MayerVietorisKummerChernClass_comb
import Theorems.hex_0b.hex_76.Thm_UpperTheory_MayerVietorisKummerChernClass_neg1
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_EtC_CupSpec_ev_pull
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_T_chosenInjectiveResolutionEtaleSheaf_sections_exactness
import Theorems.hex_3d.hex_2b.Thm_GlobalTheory_T_etaleCochainEvalOnSimplex_basic_properties
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_T_etaleCochainEvalOnSimplex_differential_values
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.MayerVietorisKummerChernClass
variable {q : ℕ} [NeZero q]
namespace UpperTheory.MayerVietorisKummerChernClass
theorem _root_.solution {D : Spc} (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2)
    (hZ : IsC q (fun _ x => lineUnit (pr q) x) Z.1)
    (Θ : Cochain ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 1)
    (hΘ0 : ∀ (U : Scheme.{0}) (x : Sx (EG q) 0 U), ev Θ 0 1 (by simp) U x = G1 x.2 Z (x.1 0) 1)
    (hΘ1 : ∀ (U : Scheme.{0}) (x : Sx (EG q) 1 U), ev Θ 1 0 (by simp) U x = -G2 x.2 Z (x.1 0) (x.1 1) 1)
    (κ : Cochain ((chains (ZMod q)).obj (sch.obj (Gq q))) (res _ (tw q 1)) 1)
    (hκ : ∀ (U : Scheme.{0}) (x : U ⟶ Gq q) (v : (Γ(U, ⊤))ˣ), v ^ q = um x (tq q) →
      ev κ 0 1 (by simp) U x = Sec.map ((res _ (tw q 1)).d 0 1) (kumT q U v))
    (hκ1 : ∀ (U : Scheme.{0}) (x : U ⟶ Gq q), ev κ 1 0 (by simp) U x = 0)
    (V₁ V₂ : D ⟶ EG q) (u : D ⟶ sch.obj (Gq q))
    (hr : ∀ (T : Scheme.{0}) (y : Sx D 0 T), um (show T ⟶ Gq q from y.map u) (tq q) = (y.map V₁).1 0 / (y.map V₂).1 0) :
    ∃ τ : Cochain ((chains (ZMod q)).obj D) (res _ (tw q 1)) 0,
      (Cochain.ofHom ((chains (ZMod q)).map V₁)).comp Θ (zero_add 1) -
        (Cochain.ofHom ((chains (ZMod q)).map V₂)).comp Θ (zero_add 1) =
      (Cochain.ofHom ((chains (ZMod q)).map u)).comp κ (zero_add 1) + δ 0 1 τ := by
  obtain ⟨τ, hτ⟩ := exists_tau Z V₁ V₂
  refine ⟨τ, ev_ext _ _ fun p s hs U y => ?_⟩
  have hsub := ((GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties (ZMod q)).1 ((Cochain.ofHom ((chains (ZMod q)).map V₁)).comp Θ (zero_add 1))
    ((Cochain.ofHom ((chains (ZMod q)).map V₂)).comp Θ (zero_add 1)) p s hs U y).2.1
  have hadd := ((GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties (ZMod q)).1 ((Cochain.ofHom ((chains (ZMod q)).map u)).comp κ (zero_add 1))
    (δ 0 1 τ) p s hs U y).1
  rw [hsub, hadd, ev_pull, ev_pull, ev_pull]
  rcases p with _ | _ | p
  · obtain rfl : s = 1 := by omega
    have hq := (y.map V₁).2
    have e1 : ev Θ 0 1 _ U (y.map V₁) = G1 hq Z ((y.map V₁).1 0) 1 := hΘ0 U _
    have e2 : ev Θ 0 1 _ U (y.map V₂) = G1 hq Z ((y.map V₂).1 0) 1 := hΘ0 U _
    have e3 : ev κ 0 1 _ U (y.map u) = G1 hq Z ((y.map V₁).1 0) ((y.map V₂).1 0) :=
      cmp_kappa Z hZ κ hκ hq _ _ _ (hr U y)
    have e4 := (GlobalTheory.T.etaleCochainEvalOnSimplex_differential_values (ZMod q) (n := 0) (m := 1) (by norm_num) τ U).1 y
    rw [e1, e2, e3, e4, hτ, sec_map_neg, F2 hq Z hZ]
    abel
  · obtain rfl : s = 0 := by omega
    have hq := (y.map V₁).2
    have hs' : Subsingleton (Sec ((res _ (tw q 1)).X (-1)) U) := (GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness _ (tw q 1) U).2.2.2 (-1) (by omega)
    have e1 : ev Θ (0 + 1) 0 hs U (y.map V₁) = -G2 hq Z ((y.map V₁).1 0) ((y.map V₁).1 1) 1 := hΘ1 U _
    have e2 : ev Θ (0 + 1) 0 hs U (y.map V₂) = -G2 hq Z ((y.map V₂).1 0) ((y.map V₂).1 1) 1 := hΘ1 U _
    have e3 : ev κ (0 + 1) 0 hs U (y.map u) = 0 := hκ1 U _
    have e4 := (GlobalTheory.T.etaleCochainEvalOnSimplex_differential_values (ZMod q) (n := 0) (m := 1) (by norm_num) τ U).2 0 (-1) 0 (by simp) (by simp) y
    have x0 : ((y.face 1).map V₁).1 0 = (y.map V₁).1 0 := congrArg (fun z : Sx (EG q) 0 U => z.1 0) (face_map V₁ y 1).symm
    have x1 : ((y.face 0).map V₁).1 0 = (y.map V₁).1 1 := congrArg (fun z : Sx (EG q) 0 U => z.1 0) (face_map V₁ y 0).symm
    have z0 : ((y.face 1).map V₂).1 0 = (y.map V₂).1 0 := congrArg (fun z : Sx (EG q) 0 U => z.1 0) (face_map V₂ y 1).symm
    have z1 : ((y.face 0).map V₂).1 0 = (y.map V₂).1 1 := congrArg (fun z : Sx (EG q) 0 U => z.1 0) (face_map V₂ y 0).symm
    have t0 : ev τ 0 0 (by simp) U (y.face 0) = -G2 hq Z ((y.map V₁).1 1) ((y.map V₂).1 1) 1 := by
      rw [hτ, x1, z1]
    have t1 : ev τ 0 0 (by simp) U (y.face 1) = -G2 hq Z ((y.map V₁).1 0) ((y.map V₂).1 0) 1 := by
      rw [hτ, x0, z0]
    have hu01 : (show U ⟶ Gq q from (y.face 0).map u) = (show U ⟶ Gq q from (y.face 1).map u) :=
      (face_map u y 0).symm.trans (face_map u y 1)
    have rr : (y.map V₁).1 1 / (y.map V₂).1 1 = (y.map V₁).1 0 / (y.map V₂).1 0 := by
      have r0 := hr U (y.face 0)
      have r1 := hr U (y.face 1)
      rw [x1, z1] at r0
      rw [x0, z0] at r1
      rw [← r0, ← r1, hu01]
    have rs : (y.map V₁).1 0 / (y.map V₁).1 1 = (y.map V₂).1 0 / (y.map V₂).1 1 := by
      rw [div_eq_div_iff_mul_eq_mul] at rr ⊢
      rw [← rr, mul_comm]
    have g1 := F3 hq Z hZ ((y.map V₁).1 0) ((y.map V₁).1 1) ((y.map V₂).1 1) 1
    have g2 := F3 hq Z hZ ((y.map V₁).1 0) ((y.map V₂).1 0) ((y.map V₂).1 1) 1
    rw [← F5 hq Z hZ _ _ _ rs rr] at g2
    rw [e1, e2, e3, e4, Subsingleton.elim (ev τ (0 + 1) (-1) _ U y) 0, sec_map_zero, neg1, Fin.sum_univ_two, t0, t1,
      comb _ _ _ _ _ _ g1 g2]
    simp
    abel
  · have : Subsingleton (Sec ((res _ (tw q 1)).X s) U) := (GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness _ (tw q 1) U).2.2.2 s (by omega)
    exact Subsingleton.elim _ _
end UpperTheory.MayerVietorisKummerChernClass
