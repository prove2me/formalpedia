-- Prove2me | solution 1 for GlobalTheory.UnipApprox.exists_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:57:08.968897+00:00
-- url     : https://prove2.me/submissions/2f63cfa5-0fc5-49fd-b47e-981a998940d5

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_3d.hex_88.Thm_GlobalTheory_TwoStepUnipotent_elt_cond
import Theorems.hex_8c.hex_a0.Thm_GlobalTheory_TwoStepUnipotent_elt_mul
import Theorems.hex_e4.hex_e3.Thm_GlobalTheory_TwoStepUnipotent_elt_mul_neg
import Theorems.hex_a0.hex_17.Thm_GlobalTheory_TwoStepUnipotent_elt_neg_mul
import Theorems.hex_ac.hex_4f.Thm_GlobalTheory_TwoStepUnipotent_exists_elt
import Theorems.hex_ad.hex_db.Thm_GlobalTheory_TwoStepUnipotent_st_half
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open GlobalTheory.TwoStepUnipotent
variable {S : Type} [Ring S]
namespace GlobalTheory.UnipApprox
theorem _root_.solution [TopologicalSpace S] [IsTopologicalRing S]
    (st : S →+ S) (S₀ : Subring S) (e₁ h : S) (hcont : Continuous st)
    (hm : ∀ x y, st (x * y) = st y * st x) (hi : ∀ x, st (st x) = x)
    (h0 : ∀ x ∈ S₀, st x ∈ S₀) (he : e₁ ∈ S₀) (hh0 : h ∈ S₀) (h11 : e₁ * e₁ = e₁)
    (h13 : e₁ * st e₁ = 0) (h31 : st e₁ * e₁ = 0) (hh : h + h = 1) (hc : ∀ x, h * x = x * h) :
    ∃ U : S × S → Sˣ, Continuous U ∧ U 0 = 1 ∧ (∀ p, Cond st e₁ (U p : S)) ∧
      ∀ K : Set S, (∀ x, ∃ y ∈ S₀, x - y ∈ K) → ∀ g : Sˣ, Cond st e₁ (g : S) →
        ∃ γ : Sˣ, Cond st e₁ (γ : S) ∧ (γ : S) ∈ S₀ ∧ ((γ⁻¹ : Sˣ) : S) ∈ S₀ ∧ γ * g ∈ U '' (K ×ˢ K) := by
  unfold Cond
  obtain ⟨e₃, hs⟩ : ∃ e₃, st e₁ = e₃ := ⟨_, rfl⟩
  rw [hs] at h13 h31 ⊢
  have hs' : st e₃ = e₁ := by rw [← hs, hi]
  have h33 : e₃ * e₃ = e₃ := by rw [← hs, ← hm, h11]
  have he3 : e₃ ∈ S₀ := hs ▸ h0 _ he
  have hsh : st h = h := st_half hm hi hh hc
  obtain ⟨B, hB⟩ : ∃ B : S → S, ∀ x, B x = (1 - e₁ - e₃) * x * e₃ := ⟨_, fun _ => rfl⟩
  obtain ⟨Wd, hW⟩ : ∃ Wd : S → S, ∀ y, Wd y = h * (e₁ * (y - st y) * e₃) := ⟨_, fun _ => rfl⟩
  have Bc : Continuous B := by
    rw [show B = fun x => (1 - e₁ - e₃) * x * e₃ from funext hB]; fun_prop
  have Wc : Continuous Wd := by
    rw [show Wd = fun y => h * (e₁ * (y - st y) * e₃) from funext hW]; fun_prop
  have Bp : ∀ x, e₁ * B x = 0 ∧ e₃ * B x = 0 ∧ B x * e₃ = B x := fun x => by
    refine ⟨?_, ?_, ?_⟩
    · rw [hB, ← mul_assoc, ← mul_assoc, mul_sub, mul_sub, h11, h13]; simp
    · rw [hB, ← mul_assoc, ← mul_assoc, mul_sub, mul_sub, h31, h33]; simp
    · rw [hB, mul_assoc _ e₃, h33]
  have Wp : ∀ y, e₁ * Wd y = Wd y ∧ Wd y * e₃ = Wd y ∧ st (Wd y) = - Wd y := fun y => by
    refine ⟨?_, ?_, ?_⟩
    · rw [hW, ← mul_assoc, ← hc, mul_assoc, ← mul_assoc e₁, ← mul_assoc e₁, h11]
    · rw [hW, mul_assoc, mul_assoc _ e₃, h33]
    · rw [hW, hm, hm, hm, hs, hs', hsh, ← hc, map_sub, hi, ← neg_sub y]
      simp only [mul_neg, neg_mul, mul_assoc]
  have Bfix : ∀ b, (e₁ * b = 0 ∧ e₃ * b = 0 ∧ b * e₃ = b) → B b = b := fun b hb => by
    rw [hB, sub_mul _ e₃, sub_mul _ e₁, hb.1, hb.2.1, one_mul, sub_zero, sub_zero, hb.2.2]
  have Wfix : ∀ w, (e₁ * w = w ∧ w * e₃ = w ∧ st w = -w) → Wd w = w := fun w hw => by
    rw [hW, hw.2.2, sub_neg_eq_add, mul_add, hw.1, add_mul, hw.2.1, mul_add, ← add_mul, hh,
      one_mul]
  have Bsub : ∀ x y, B (x - y) = B x - B y := fun x y => by
    rw [hB, hB, hB, mul_sub, sub_mul]
  have Wsub : ∀ x y, Wd (x - y) = Wd x - Wd y := fun x y => by
    rw [hW, hW, hW, map_sub]; noncomm_ring
  have B0 : ∀ x ∈ S₀, B x ∈ S₀ := fun x hx => by
    rw [hB]
    exact S₀.mul_mem (S₀.mul_mem (S₀.sub_mem (S₀.sub_mem S₀.one_mem he) he3) hx) he3
  have W0 : ∀ x ∈ S₀, Wd x ∈ S₀ := fun x hx => by
    rw [hW]
    exact S₀.mul_mem hh0 (S₀.mul_mem (S₀.mul_mem he (S₀.sub_mem hx (h0 _ hx))) he3)
  have E0 : ∀ b ∈ S₀, ∀ w ∈ S₀, elt st h b w ∈ S₀ := fun b hb w hw =>
    S₀.add_mem (S₀.add_mem (S₀.sub_mem S₀.one_mem (h0 _ hb)) hb)
      (S₀.sub_mem hw (S₀.mul_mem hh0 (S₀.mul_mem (h0 _ hb) hb)))
  let U : S × S → Sˣ := fun p =>
    ⟨elt st h (B p.1) (Wd p.2), elt st h (-B p.1) (-Wd p.2),
      elt_mul_neg hm hi hs h31 hh hc (Bp _).2 ⟨(Wp _).1, (Wp _).2.1⟩,
      elt_neg_mul hm hi hs h31 hh hc (Bp _).2 ⟨(Wp _).1, (Wp _).2.1⟩⟩
  have Uc : Continuous U := by
    rw [Units.continuous_iff]
    constructor
    · change Continuous fun p : S × S => elt st h (B p.1) (Wd p.2)
      unfold elt
      fun_prop
    · change Continuous fun p : S × S => elt st h (-B p.1) (-Wd p.2)
      unfold elt
      fun_prop
  have Up : ∀ p, st (U p : S) * (U p : S) = 1 ∧ ((U p : S) - 1) * e₁ = 0 ∧
      (1 - e₁) * ((U p : S) - 1) * (1 - e₃) = 0 := fun p =>
    elt_cond hm hi hs h31 hh hc (Bp _) (Wp _)
  refine ⟨U, Uc, ?_, Up, fun K hcov => ?_⟩
  · ext
    change elt st h (B 0) (Wd 0) = 1
    simp [elt, hB, hW]
  · rintro g ⟨g1, g2, g3⟩
    obtain ⟨b, w, hb, hw, hg⟩ := exists_elt hm hi h11 hs h31 hh hc g1 g2 g3
    obtain ⟨β, hβ, hβK⟩ := hcov b
    have hb' := Bp (-β)
    obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = w + h * (st b * B (-β) - st (B (-β)) * b) := ⟨_, rfl⟩
    have q1 : e₁ * st b = st b := by rw [← hs', ← hm, hb.2.2]
    have q2 : e₁ * st (B (-β)) = st (B (-β)) := by rw [← hs', ← hm, hb'.2.2]
    have hw₂p : e₁ * w₂ = w₂ ∧ w₂ * e₃ = w₂ ∧ st w₂ = -w₂ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hw₂, mul_add, hw.1, ← mul_assoc, ← hc, mul_assoc, mul_sub, ← mul_assoc e₁,
          ← mul_assoc e₁, q1, q2]
      · rw [hw₂, add_mul, hw.2.1, mul_assoc, sub_mul, mul_assoc, mul_assoc, hb.2.2, hb'.2.2]
      · rw [hw₂, map_add, hm, hsh, ← hc, map_sub, hm, hm, hi, hi, hw.2.2]
        noncomm_ring
    obtain ⟨ω, hω, hωK⟩ := hcov w₂
    have Bn : B (-β) = - B β := by rw [hB, hB]; simp
    have Wn : Wd (-ω) = - Wd ω := by rw [hW, hW, map_neg]; noncomm_ring
    refine ⟨U (-β, -ω), Up _, E0 _ (B0 _ (S₀.neg_mem hβ)) _ (W0 _ (S₀.neg_mem hω)),
      E0 _ (S₀.neg_mem (B0 _ (S₀.neg_mem hβ))) _ (S₀.neg_mem (W0 _ (S₀.neg_mem hω))),
      (b - β, w₂ - ω), ⟨hβK, hωK⟩, ?_⟩
    ext
    change elt st h (B (b - β)) (Wd (w₂ - ω)) = elt st h (B (-β)) (Wd (-ω)) * (g : S)
    rw [hg, elt_mul hm hi hs h31 hh hc hb'.2 hb.2 (Wp _).2.1 hw.1, add_assoc, ← hw₂,
      Bsub, Wsub, Bfix b hb, Wfix w₂ hw₂p, Bn, Wn, neg_add_eq_sub, neg_add_eq_sub]
end GlobalTheory.UnipApprox
