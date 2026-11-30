-- Prove2me | solution 1 for UpperTheory.V.ZK.Up.bock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:57:09.195297+00:00
-- url     : https://prove2.me/submissions/216717e4-2c0d-4bdb-9fb9-f4fc9ce279ec

import Definitions.hex_91.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_RankCount
import Definitions.hex_32.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_Bridge
import Definitions.hex_2d.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_RqFacts
import Definitions.hex_81.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SChain
import Definitions.hex_e2.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_BockAbs
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
import Theorems.hex_c8.hex_4a.Thm_UpperTheory_V_ZK_Up_bridge
import Theorems.hex_e2.hex_f6.Thm_UpperTheory_V_ZK_Up_rqFacts
import Theorems.hex_75.hex_9b.Thm_UpperTheory_V_ZK_sChain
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


section
open NumberField UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK UpperTheory.V.ZK.Up
private theorem bock_abs {C2 C1 C0 D2 D1 H : Type} [AddCommGroup C2] [AddCommGroup C1] [AddCommGroup C0]
    [AddCommGroup D2] [AddCommGroup D1] [AddCommGroup H] {A : Type} [CommRing A] [Module A D2] [Module A D1]
    (q : ℕ) (hq : 0 < q) (d1 : C2 →ₗ[ℤ] C1) (d0 : C1 →ₗ[ℤ] C0) (e : D2 →ₗ[A] D1) (r2 : C2 →+ D2) (r1 : C1 →+ D1)
    (hdd : ∀ z, d0 (d1 z) = 0) (hc : ∀ z, e (r2 z) = r1 (d1 z)) (hs : Function.Surjective r2)
    (h2 : ∀ z, r2 z = 0 ↔ ∃ w, z = q • w) (h1 : ∀ z, r1 z = 0 ↔ ∃ w, z = q • w)
    (t1 : ∀ w : C1, q • w = 0 → w = 0) (t0 : ∀ w : C0, q • w = 0 → w = 0)
    (cls : LinearMap.ker d0 →+ H) (hz : ∀ z, cls z = 0 ↔ z.1 ∈ LinearMap.range d1) :
    ∃ β : LinearMap.ker e →+ AddCommGroup.torsion H, ∀ y, β y = 0 → ∃ z : C2, d1 z = 0 ∧ r2 z = y.1 := by
  classical
  have hlift : ∀ y : LinearMap.ker e, ∃ x : C2, ∃ w : C1, r2 x = y.1 ∧ d1 x = q • w := by
    intro y
    obtain ⟨x, hx⟩ := hs y.1
    have h0 : r1 (d1 x) = 0 := by
      rw [← hc, hx]
      exact y.2
    obtain ⟨w, hw⟩ := (h1 _).1 h0
    exact ⟨x, w, hx, hw⟩
  have hker : ∀ (x : C2) (w : C1), d1 x = q • w → d0 w = 0 := by
    intro x w h
    apply t0
    rw [← map_nsmul, ← h, hdd]
  have hwd : ∀ (x x' : C2) (w w' : C1) (hw0 : d0 w = 0) (hw0' : d0 w' = 0), r2 x = r2 x' →
      d1 x = q • w → d1 x' = q • w' →
      cls ⟨w, LinearMap.mem_ker.2 hw0⟩ = cls ⟨w', LinearMap.mem_ker.2 hw0'⟩ := by
    intro x x' w w' hw0 hw0' hr h h'
    obtain ⟨u, hu⟩ := (h2 (x' - x)).1 (by rw [map_sub, hr, sub_self])
    have hd : d1 u ∈ LinearMap.ker d0 := LinearMap.mem_ker.2 (hdd u)
    have heq : w' = w + d1 u := by
      apply sub_eq_zero.1
      apply t1
      rw [smul_sub, smul_add, ← h, ← h', ← map_nsmul, ← hu, map_sub]
      abel
    have hsum : (⟨w', LinearMap.mem_ker.2 hw0'⟩ : LinearMap.ker d0) = ⟨w, LinearMap.mem_ker.2 hw0⟩ + ⟨d1 u, hd⟩ :=
      Subtype.ext heq
    rw [hsum, map_add, (hz ⟨d1 u, hd⟩).2 ⟨u, rfl⟩, add_zero]
  choose X W hXr hXd using hlift
  have hW0 : ∀ y, d0 (W y) = 0 := fun y => hker _ _ (hXd y)
  let f : LinearMap.ker e → H := fun y => cls ⟨W y, LinearMap.mem_ker.2 (hW0 y)⟩
  have htor : ∀ y, f y ∈ AddCommGroup.torsion H := by
    intro y
    refine (AddCommGroup.mem_torsion _).2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨q, hq, ?_⟩)
    have hm : q • (⟨W y, LinearMap.mem_ker.2 (hW0 y)⟩ : LinearMap.ker d0) = ⟨d1 (X y), by
        rw [LinearMap.mem_ker, hdd]⟩ := Subtype.ext (hXd y).symm
    show q • cls _ = 0
    rw [← map_nsmul, hm, (hz _).2 ⟨X y, rfl⟩]
  refine ⟨{ toFun := fun y => ⟨f y, htor y⟩, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · apply Subtype.ext
    show f 0 = 0
    have h00 := hwd (X 0) 0 (W 0) 0 (hW0 0) (map_zero _) (by simp [hXr]) (hXd 0) (by simp)
    exact h00.trans (map_zero cls)
  · intro a b
    apply Subtype.ext
    show f (a + b) = f a + f b
    have hab := hwd (X (a + b)) (X a + X b) (W (a + b)) (W a + W b) (hW0 _)
      (by rw [map_add, hW0, hW0, add_zero]) (by rw [map_add, hXr, hXr, hXr]; rfl)
      (hXd _) (by rw [map_add, hXd, hXd, smul_add])
    exact hab.trans (map_add cls ⟨W a, LinearMap.mem_ker.2 (hW0 a)⟩ ⟨W b, LinearMap.mem_ker.2 (hW0 b)⟩)
  · intro y hy
    have hy' : f y = 0 := congrArg Subtype.val hy
    obtain ⟨v, hv⟩ := (hz _).1 hy'
    refine ⟨X y - q • v, ?_, ?_⟩
    · rw [map_sub, map_nsmul, hv, hXd, sub_self]
    · rw [map_sub, hXr, (h2 _).2 ⟨v, rfl⟩, sub_zero]
private theorem ch_tf (q : ℕ) (hq : 0 < q) (G : Type) (m : ℕ) (w : Ch ℤ G m) (h : q • w = 0) : w = 0 := by
  refine Finsupp.ext fun a => ?_
  have h' := congrArg (fun v => v a) h
  simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul] at h'
  rcases mul_eq_zero.1 h' with h0 | h0
  · have : q = 0 := by exact_mod_cast h0
    omega
  · rw [h0]
    rfl
private theorem bd_zero (G : Type) [Group G] (z : Ch ℤ G 1) : bd ℤ G 0 z = 0 := by
  have hv : (fun g : Fin (0 + 1) → G => (fun₀ | (fun i : Fin 0 => g i.succ) => (1 : ℤ)) +
      ∑ j : Fin (0 + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
        (fun₀ | j.contractNth (fun x1 x2 : G => x1 * x2) g => (1 : ℤ))) = 0 := by
    funext g
    rw [Fin.sum_univ_one, Subsingleton.elim (Fin.contractNth (0 : Fin (0 + 1)) (fun x1 x2 : G => x1 * x2) g)
      (fun i : Fin 0 => g i.succ)]
    simp
  simp only [bd, hv, Finsupp.linearCombination_zero, LinearMap.zero_apply]
end

set_option autoImplicit false
open NumberField UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK UpperTheory.V.ZK.Up
namespace UpperTheory.V.ZK.Up
theorem _root_.solution :
    UpperTheory.V.ZK.Up.Bock := by
  intro q hq G _ k
  obtain ⟨f1, -, f3, f4⟩ := rqFacts q
  cases k with
  | zero =>
    refine ⟨0, fun y _ => ?_⟩
    obtain ⟨z, hz⟩ := f3 G 1 y.1
    exact ⟨z, bd_zero G z, hz⟩
  | succ k =>
    obtain ⟨cls, hcls⟩ := bridge k
    exact bock_abs q hq (bd ℤ G (k + 1)) (bd ℤ G k) (bd (ZMod q) G (k + 1)) (rq q G (k + 2)) (rq q G (k + 1))
      ((sChain ℤ).1 G k) (f1 G (k + 1)) (f3 G _) (f4 G _) (f4 G _) (ch_tf q hq G _) (ch_tf q hq G _) (cls G)
      (hcls.zero G)
end UpperTheory.V.ZK.Up
