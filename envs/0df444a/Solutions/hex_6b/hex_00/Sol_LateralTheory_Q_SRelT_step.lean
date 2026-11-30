-- Prove2me | solution 1 for LateralTheory.Q.SRelT.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:44.459129+00:00
-- url     : https://prove2.me/submissions/0f77ecf9-49da-40d7-a200-00106e75021f

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
import Theorems.hex_57.hex_2f.Thm_LateralTheory_Q_SRelT_exists_prim
import Theorems.hex_b2.hex_26.Thm_LateralTheory_Q_SRelT_four
import Theorems.hex_f3.hex_aa.Thm_LateralTheory_Q_SRelT_tr_apply
import Theorems.hex_f0.hex_ef.Thm_LateralTheory_Q_SRelT_gen_tr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
variable (k : Type) [CommRing k] {G : Type} [Group G] {q : ℕ} [NeZero q] (p : G →* Multiplicative (ZMod q))
namespace LateralTheory.Q.SRelT
theorem _root_.solution [Finite G] (hp : Function.Surjective p) :
    (∀ a b, Gen (groupHomology (Rep.trivial k p.ker k) 1) a → Gen (groupHomology (Rep.trivial k p.ker k) 0) b →
      Gen (groupHomology (Rep.trivial k G k) 1) (a + b)) ∧
    ∀ n a b c, Gen (groupHomology (Rep.trivial k p.ker k) (n + 2)) a →
      Gen (groupHomology (Rep.trivial k p.ker k) (n + 1)) b → Gen (groupHomology (Rep.trivial k G k) n) c →
      Gen (groupHomology (Rep.trivial k G k) (n + 2)) (a + (b + c)) := by
  let i : k →ₗ[k] (ZMod q → k) := LinearMap.pi fun _ => LinearMap.id
  let T : (ZMod q → k) →ₗ[k] (ZMod q → k) := LinearMap.funLeft k k (fun j => j + 1) - LinearMap.id
  let s : (ZMod q → k) →ₗ[k] k := ∑ j, LinearMap.proj j
  have hs : ∀ F, s F = ∑ j, F j := fun F => by simp [s]
  have hT : ∀ F j, T F j = F (j + 1) - F j := fun _ _ => rfl
  have hi : ∀ a j, i a j = a := fun _ _ => rfl
  have hsh : ∀ (F : ZMod q → k) (c : ZMod q), ∑ j, F (j + c) = ∑ j, F j := fun F c =>
    Equiv.sum_comp (Equiv.addRight c) F
  have := four (Rep.trivial k G k) (Rep.of (tr k p))
    (Rep.ofHom ⟨i, fun g => LinearMap.ext fun _ => rfl⟩)
    (Rep.ofHom ⟨T, fun g => LinearMap.ext fun F => funext fun j => by
      show T (tr k p g F) j = tr k p g (T F) j
      simp only [hT, tr_apply, add_right_comm]⟩)
    (Rep.ofHom ⟨s, fun g => LinearMap.ext fun F => by
      show s (tr k p g F) = s F
      simp only [hs, tr_apply, hsh]⟩)
    (by
      ext j
      show T (i 1) j = 0
      rw [hT, hi, hi, sub_self])
    (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun F => by
      show s (T F) = 0
      simp only [hs, hT, Finset.sum_sub_distrib, hsh, sub_self])))
    (fun a b h => congrFun h 0)
    (fun a => ⟨Pi.single 0 a, by
      show s (Pi.single 0 a) = a
      simp [hs]⟩)
    (fun F hF => ⟨F 0, funext fun j => by
      have h1 : ∀ j, F (j + 1) = F j := fun j => sub_eq_zero.1 (congrFun hF j)
      have h2 : ∀ m : ℕ, F m = F 0 := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.cast_succ, h1, ih]
      show F 0 = F j
      rw [← h2 j.val, ZMod.natCast_zmod_val]⟩)
    (fun F hF => by
      obtain ⟨E, hE⟩ := exists_prim F ((hs F).symm.trans hF)
      exact ⟨E, funext hE⟩)
  exact ⟨fun a b h1 h2 => this.1 a b (gen_tr k p hp _ _ h1) (gen_tr k p hp _ _ h2),
    fun n a b c h1 h2 h3 => this.2 n a b c (gen_tr k p hp _ _ h1) (gen_tr k p hp _ _ h2) h3⟩
end LateralTheory.Q.SRelT
