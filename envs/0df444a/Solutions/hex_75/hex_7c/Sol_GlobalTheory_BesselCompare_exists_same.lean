-- Prove2me | solution 1 for GlobalTheory.BesselCompare.exists_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:38.018594+00:00
-- url     : https://prove2.me/submissions/8d231506-5803-4385-8d4b-5e2cd59054fc

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Theorems.hex_94.hex_ec.Thm_GlobalTheory_BesselCompare_co_surj
import Theorems.hex_a9.hex_a1.Thm_GlobalTheory_BesselCompare_eMat_surj
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_BesselCompare_cA_inc
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right
import Theorems.hex_2d.hex_3c.Thm_GlobalTheory_BesselCompare_vecA_smul
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_BesselCompare_actV_smul
import Theorems.hex_d2.hex_b1.Thm_GlobalTheory_BesselCompare_NFlag_eMat
import Theorems.hex_26.hex_64.Thm_GlobalTheory_BesselCompare_NS_smul
import Theorems.hex_81.hex_a8.Thm_GlobalTheory_BesselCompare_besChar_eq_valOf
import Theorems.hex_0f.hex_2e.Thm_GlobalTheory_BesselCompare_N_eq
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_BesselCompare_psiN_eq_valOf
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.BesselCompare
theorem _root_.solution (hι : HSpace.IsIsomEmb A B ι) (b : BesDat A B ι) (θ : D.host.E) (hθ : θ ≠ 0) :
    ∃ d : BesselDatum A B ι, d.θ = θ ∧ Same b d := by
  have sw : ∀ x y : B.V, B.hT y x = star (B.hT x y) := fun x y => hT_swap rfl
  obtain ⟨e, he⟩ := eMat_surj B b.e
  obtain ⟨z, hz⟩ := co_surj B b.z
  have ee : ∀ i j, B.hT (e i) (e j) = 0 := fun i j => by
    have := congrFun (congrFun b.e_iso.2 i) j
    rwa [← he, cT_mul] at this
  have ext : ∀ v : B.V, (∀ k, B.hT (ι (A.frame k)) v = 0) → ∀ x, B.hT (ι x) v = 0 := fun v hv x => by
    rw [← A.frame.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, hv, smul_zero,
      Finset.sum_const_zero]
  have eA : ∀ i x, B.hT (ι x) (e i) = 0 := fun i => ext _ fun k => by
    have := congrFun (congrFun b.e_perp k) i
    rwa [← he, frameMat_eq, cT_mul] at this
  have zA : ∀ x, B.hT (ι x) z = 0 := ext _ fun k => by
    have := congrFun b.z_perpA k
    rwa [← hz, frameMat_eq, cT_mulVec] at this
  have ez : ∀ i, B.hT (e i) z = 0 := fun i => by
    have := congrFun b.z_perpE i
    rwa [← hz, ← he, cT_mulVec] at this
  have zz : B.hT z z ≠ 0 := by have := b.z_ne; rwa [← hz, hform_co] at this
  have hli : LinearIndependent D.host.E e := by
    have h := b.e_iso.1
    rw [← he] at h
    exact LinearIndependent.of_comp B.frame.equivFun.toLinearMap h
  obtain ⟨f, ff, fe, fA, fz⟩ := exists_dual hι e z hli ee eA (fun i => by rw [sw, ez, star_zero])
    (fun x => by rw [sw, zA, star_zero]) zz
  let t : ℕ → D.host.E := fun k => ∏ l : Fin b.ρ, if k ≤ l.1 then θ / b.c l else 1
  have ht : ∀ k, t k ≠ 0 := fun k => Finset.prod_ne_zero_iff.2 fun l _ => by
    split_ifs
    · exact div_ne_zero hθ (b.c_ne l)
    · exact one_ne_zero
  have htop : t b.ρ = 1 := Finset.prod_eq_one fun l _ => if_neg (by have := l.2; omega)
  have hstep : ∀ i : Fin b.ρ, t i = θ / b.c i * t (i + 1) := fun i => by
    simp only [t]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      if_pos le_rfl, if_neg (by omega), one_mul]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    have : l.1 ≠ i.1 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
    exact if_congr (by omega) rfl rfl
  let d : BesselDatum A B ι :=
    { isom := hι
      ρ := b.ρ
      rank_eq := by have := b.codim; omega
      e := fun i => t i • e i
      f := fun i => (star (t i))⁻¹ • f i
      z := z
      ee := fun i j => by simp [HSpace.hD, ee]
      ff := fun i j => by simp [HSpace.hD, ff]
      ef := fun i j => by
        simp only [HSpace.hD, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, fe, smul_eq_mul, RingHom.id_apply,
          starRingEnd_apply, star_inv₀, star_star]
        split_ifs with h
        · subst h; simp [ht]
        · simp
      eA := fun i x => by simp [HSpace.hD, eA]
      fA := fun i x => by
        have : B.hT (ι x) (f i) = 0 := by rw [sw, fA, star_zero]
        simp [HSpace.hD, this]
      zA := zA
      ez := fun i => by
        have : B.hT z (e i) = 0 := by rw [sw, ez, star_zero]
        simp [HSpace.hD, this]
      fz := fun i => by
        have : B.hT z (f i) = 0 := by rw [sw, fz, star_zero]
        simp [HSpace.hD, this]
      zz := zz
      θ := θ
      θ_ne := hθ }
  have hN : NFlag B b.e = d.N := by
    rw [N_eq, ← he, NFlag_eMat]
    exact congrArg Subgroup.closure (NS_smul B e (fun i => t i) (fun i => ht i)).symm
  refine ⟨d, rfl, rfl, hz.symm, hN, fun ψ n hn => ?_⟩
  rw [besChar_eq_valOf ψ b e f z he.symm hz.symm fe fz n (hN ▸ hn), psiN_eq_valOf]
  unfold valOf
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have haux : ∀ k : Fin (b.ρ + 1), Fin.snoc (α := fun _ => B.V) (fun i : Fin b.ρ => t i • e i) z k =
      t k • Fin.snoc (α := fun _ => B.V) e z k := fun k => by
    induction k using Fin.lastCases with
    | last => simp [htop]
    | cast k => simp
  show _ = incA D θ * hA B (actV B n (Fin.snoc (α := fun _ => B.V) (fun i : Fin b.ρ => t i • e i) z i.succ))
    (vecA B ((star (t i))⁻¹ • f i))
  rw [haux, actV_smul, vecA_smul, hA_smul, hA_smul_right, cA_inc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 2
  have h1 := ht (i + 1)
  have h2 := b.c_ne i
  rw [star_inv₀, star_star, hstep i, Fin.val_succ]
  field_simp
end GlobalTheory.BesselCompare
