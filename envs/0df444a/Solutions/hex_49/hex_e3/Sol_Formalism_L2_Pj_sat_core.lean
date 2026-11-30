-- Prove2me | solution 1 for Formalism.L2.Pj.sat_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:44:38.711544+00:00
-- url     : https://prove2.me/submissions/c4997d1d-2780-4676-be48-7a19722a3406

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Module
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
variable {G : Over X0} [GrpObj G]
variable [IsCommMonObj G]
namespace Formalism.L2.Pj
theorem _root_.solution [IsDomain S] {d m : ℕ} (D : Fin d → (overAt x0 (DualNumber S) ⟶ G)) (hD : ∀ j, smT x0 0 (D j) = 1)
    (hDb : ∀ W, smT x0 0 W = 1 → ∃! p : Fin d → S, W = combT x0 D p) (u : Fin m → Fin d → S)
    {K : Type} (φ : K → (G ⟶ G)) (hφ : ∀ k, IsMonHom (φ k)) (z : K → S)
    (hU : ∀ i k, combT x0 D (u i) ≫ φ k = smT x0 (z k) (combT x0 D (u i)))
    (hb : ∀ W, smT x0 0 W = 1 → (∀ k, W ≫ φ k = smT x0 (z k) W) →
      ∃! g : Fin m → S, W = combT x0 (fun i => combT x0 D (u i)) g) :
    LinearIndependent S u ∧ ∀ (v : Fin d → S) (a : S), a ≠ 0 → a • v ∈ Submodule.span S (Set.range u) →
      v ∈ Submodule.span S (Set.range u) := by
  have hcc : ∀ g : Fin m → S, combT x0 (fun i => combT x0 D (u i)) g = combT x0 D (∑ i, g i • u i) := by
    intro g
    have h := combT_combT x0 D hD (Matrix.of fun j i => u i j) g
    have e : (Matrix.of fun j i => u i j).mulVec g = ∑ i, g i • u i := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => _root_.mul_comm _ _
    rw [e] at h
    exact h
  have hUt : ∀ i, smT x0 0 (combT x0 D (u i)) = 1 := fun i => combT_tan x0 D hD (u i)
  have hUe : ∀ (g : Fin m → S) k, combT x0 (fun i => combT x0 D (u i)) g ≫ φ k =
      smT x0 (z k) (combT x0 (fun i => combT x0 D (u i)) g) := by
    intro g k
    have := hφ k
    rw [combT_post, smT_combT]
    show ∏ i, smT x0 (g i) (combT x0 D (u i) ≫ φ k) = ∏ i, smT x0 (z k * g i) (combT x0 D (u i))
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hU, smT_smT, _root_.mul_comm]
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : (1 : overAt x0 (DualNumber S) ⟶ G) = combT x0 (fun i => combT x0 D (u i)) g := by
      rw [hcc, hg, combT_zero x0 D hD]
    have h2 : (1 : overAt x0 (DualNumber S) ⟶ G) = combT x0 (fun i => combT x0 D (u i)) 0 :=
      (combT_zero x0 _ hUt).symm
    have h3 := (hb 1 (smT_one' x0 0) (fun k => by
      have := hφ k
      rw [MonObj.one_comp, smT_one'])).unique h1 h2
    intro i
    exact congrFun h3 i
  · intro v a ha hv
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hv
    have hW0 : smT x0 0 (combT x0 D v) = 1 := combT_tan x0 D hD v
    have haW : smT x0 a (combT x0 D v) = combT x0 (fun i => combT x0 D (u i)) g := by
      rw [hcc, hg, smT_combT]
      rfl
    have inj : ∀ W1 W2 : overAt x0 (DualNumber S) ⟶ G, smT x0 0 W1 = 1 → smT x0 0 W2 = 1 →
        smT x0 a W1 = smT x0 a W2 → W1 = W2 := by
      intro W1 W2 t1 t2 h
      obtain ⟨p1, h1, -⟩ := hDb W1 t1
      obtain ⟨p2, h2, -⟩ := hDb W2 t2
      have h3 : combT x0 D (fun j => a * p1 j) = combT x0 D (fun j => a * p2 j) := by
        rw [← smT_combT, ← smT_combT, ← h1, ← h2]
        exact h
      have h4 := (hDb _ (combT_tan x0 D hD (fun j => a * p1 j))).unique rfl h3
      have h5 : p1 = p2 := funext fun j => mul_left_cancel₀ ha (congrFun h4 j)
      rw [h1, h2, h5]
    have heig : ∀ k, combT x0 D v ≫ φ k = smT x0 (z k) (combT x0 D v) := by
      intro k
      have := hφ k
      apply inj
      · rw [smT_post, hW0, MonObj.one_comp]
      · rw [smT_smT, zero_mul, hW0]
      · rw [smT_post, haW, hUe, ← haW, smT_smT, smT_smT, _root_.mul_comm]
    obtain ⟨g', hg', -⟩ := hb _ hW0 heig
    rw [hcc] at hg'
    have h6 := (hDb _ hW0).unique rfl hg'
    rw [h6]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end Formalism.L2.Pj
