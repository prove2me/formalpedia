-- Prove2me | solution 1 for GlobalTheory.TopStep.exists_liftFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:27.956944+00:00
-- url     : https://prove2.me/submissions/ea229b40-aa94-4702-8b8d-84663ec95c1c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_TopStep_smul_mem_locP
import Theorems.hex_a0.hex_8a.Thm_GlobalTheory_TopStep_be_smul_int
import Theorems.hex_82.hex_f4.Thm_GlobalTheory_TopStep_be_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.TopStep
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (w : SG) : ∃ f, IsLiftFr d w f := by
  classical
  choose v hv hbe using fun i : Fin n => hd.be_surj w (Pi.single i 1)
  let f : Sp E n →ₗ[E] Sp E n := Fintype.linearCombination E v
  have hf : ∀ x, f x = ∑ i, x i • v i := fun x => Fintype.linearCombination_apply E v x
  have hmem : ∀ x ∈ stdAt E n w.1, ∀ i, x i • v i ∈ d.at w.1 := fun x hx i =>
    smul_mem_locP (mem_stdAt.1 hx i) (le_locP _ _ (hv i))
  have h1 : ∀ x ∈ stdAt E n w.1, f x ∈ d.at w.1 := fun x hx => by
    rw [hf]; exact Submodule.sum_mem _ fun i _ => hmem x hx i
  have h2 : ∀ x ∈ stdAt E n w.1, d.be w (f x) = redV w.1 x := fun x hx => by
    rw [hf, be_sum hd w _ fun i _ => hmem x hx i]
    conv_rhs => rw [← Finset.univ_sum_single (redV w.1 x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [be_smul_int hd w (mem_stdAt.1 hx i) (le_locP _ _ (hv i)), hbe, ← Pi.single_smul, smul_eq_mul, mul_one]
    rfl
  let M : Submodule (𝓞 E) (Sp E n) := (stdLat E n).map (f.restrictScalars (𝓞 E))
  have hMN : M ≤ d.N := by
    rintro _ ⟨x, hx, rfl⟩
    obtain hx' := (mem_stdLat x).1 hx
    choose r hr using hx'
    show f x ∈ _
    rw [hf]
    exact Submodule.sum_mem _ fun i _ => by rw [← hr, algebraMap_smul]; exact d.N.smul_mem _ (hv i)
  have hle : d.N ≤ M ⊔ w.1.asIdeal • d.N := fun y hy => by
    choose r hr using fun i => Ideal.Quotient.mk_surjective (d.be w y i)
    have hx : (fun i => algebraMap (𝓞 E) E (r i) : Sp E n) ∈ stdLat E n := (mem_stdLat _).2 fun i => ⟨r i, rfl⟩
    have hm : f (fun i => algebraMap (𝓞 E) E (r i)) ∈ M := Submodule.mem_map_of_mem (f := f.restrictScalars (𝓞 E)) hx
    refine Submodule.mem_sup.2 ⟨_, hm, y - f _, hd.be_ker w _ (sub_mem hy (hMN hm)) ?_, by abel⟩
    have e := hd.be_add w _ (le_locP _ _ (sub_mem hy (hMN hm))) _ (le_locP _ _ (hMN hm))
    rw [sub_add_cancel, h2 _ (le_locP _ _ hx)] at e
    have e2 : redV w.1 (fun i => algebraMap (𝓞 E) E (r i) : Sp E n) = d.be w y := funext fun i => (reduction_coe _ _).trans (hr i)
    rw [e2, right_eq_add] at e
    exact e
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hd.lat.fg le_rfl hle
  have hr0 : r ∉ w.1.asIdeal := fun h => one_notMem w.1 (by simpa using Ideal.sub_mem _ h hr1)
  have h3 : ∀ y ∈ d.at w.1, ∃ x ∈ stdAt E n w.1, f x = y := fun y hy => by
    obtain ⟨s, hs, h⟩ := (mem_locP _ _ _).1 hy
    obtain ⟨x, hx, e⟩ := hr (Submodule.smul_mem_pointwise_smul _ r _ h)
    have hrs : r * s ∉ w.1.asIdeal := fun hm => (w.1.isPrime.mem_or_mem hm).elim hr0 hs
    have h0 : algebraMap (𝓞 E) E (r * s) ≠ 0 := by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
      intro h0
      exact hrs (h0 ▸ Ideal.zero_mem _)
    refine ⟨(algebraMap (𝓞 E) E (r * s))⁻¹ • x, smul_mem_locP ?_ (le_locP _ _ hx), ?_⟩
    · have := (intAt_one (P := w.1)).div_of_notMem hrs
      rwa [one_div] at this
    · replace e : f x = r • s • y := e
      rw [map_smul, e, smul_smul r s, ← algebraMap_smul E (r * s), smul_smul, inv_mul_cancel₀ h0, one_smul]
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hd.lat.span_eq_top, Submodule.span_le]
    intro y hy
    obtain ⟨x, -, e⟩ := h3 y (le_locP _ _ hy)
    exact ⟨x, e⟩
  have hinj : Function.Injective f := LinearMap.injective_iff_surjective.2 hsurj
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun x => ⟨fun h => ?_, h1 x⟩, h2⟩
  obtain ⟨x', hx', e⟩ := h3 _ h
  rwa [← hinj e]
end GlobalTheory.TopStep
