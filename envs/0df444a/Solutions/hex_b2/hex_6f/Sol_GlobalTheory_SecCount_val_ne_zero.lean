-- Prove2me | solution 1 for GlobalTheory.SecCount.val_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:22.547614+00:00
-- url     : https://prove2.me/submissions/4a3f6f92-b637-48ad-afff-59a856e87c54

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Theorems.hex_f6.hex_0d.Thm_GlobalTheory_SecCount_injective_of_relations
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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



set_option autoImplicit false
open GlobalTheory GlobalTheory.SecCount
open MvPolynomial
namespace GlobalTheory.SecCount
theorem _root_.solution {K Φ Ω L : Type} [Field K] [CommRing Φ] [Algebra K Φ] [Field Ω] [Algebra K Ω] [Field L]
    [Algebra K L] {D N : ℕ} (htr : Algebra.trdeg K Ω ≤ D) (g : Φ →ₐ[K] Ω) (S : ℕ → Φ → Prop) (val : ℕ → Φ → L)
    (hadd : ∀ k F G, S k F → S k G → S k (F + G) ∧ val k (F + G) = val k F + val k G)
    (hsmul : ∀ k (c : K) F, S k F → S k (c • F) ∧ val k (c • F) = algebraMap K L c * val k F)
    (hmul : ∀ k l F G, S k F → S l G → S (k + l) (F * G) ∧ val (k + l) (F * G) = val k F * val l G)
    (hker : ∀ k F, S k F → g F = 0 → val k F = 0)
    (w : Fin N → Φ) (hw : ∀ k, S 1 (w k)) (t : Fin (D + 1) × Fin N → L) (ht : AlgebraicIndependent K t)
    (h0 : ∑ k, t (0, k) * val 1 (w k) = 1) (hrel : ∀ i : Fin D, ∑ k, t (i.succ, k) * val 1 (w k) = 0)
    (k : ℕ) (F : Φ) (hF : S k F) (hg : g F ≠ 0) : val k F ≠ 0 := by
  obtain ⟨k₁, hu⟩ : ∃ k₁, val 1 (w k₁) ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h0
  have hv : g (w k₁) ≠ 0 := fun h => hu (hker _ _ (hw k₁) h)
  set u := val 1 (w k₁) with hudef
  set v := g (w k₁) with hvdef
  have hpow : ∀ m a G, S a G → S (a + m) (G * w k₁ ^ m) ∧ val (a + m) (G * w k₁ ^ m) = val a G * u ^ m := by
    intro m a G hG
    induction m with
    | zero => simpa using hG
    | succ m ih =>
      have h := hmul _ _ _ _ ih.1 (hw k₁)
      rw [ih.2, mul_assoc, ← pow_succ, mul_assoc, ← pow_succ, add_assoc] at h
      exact h
  let Γ : Subalgebra K (Ω × L) :=
    { carrier := {z | ∃ a G, S a G ∧ z = (g G / v ^ a, val a G / u ^ a)}
      mul_mem' := by
        rintro _ _ ⟨a, G, hG, rfl⟩ ⟨b, H, hH, rfl⟩
        obtain ⟨h1, h2⟩ := hmul _ _ _ _ hG hH
        refine ⟨a + b, G * H, h1, ?_⟩
        rw [h2, map_mul, Prod.mk_mul_mk, div_mul_div_comm, div_mul_div_comm, pow_add, pow_add]
      add_mem' := by
        rintro _ _ ⟨a, G, hG, rfl⟩ ⟨b, H, hH, rfl⟩
        obtain ⟨h1, h2⟩ := hpow b a G hG
        obtain ⟨h3, h4⟩ := hpow a b H hH
        rw [add_comm b a] at h3 h4
        obtain ⟨h5, h6⟩ := hadd _ _ _ h1 h3
        refine ⟨a + b, _, h5, ?_⟩
        rw [h6, h2, h4, Prod.mk_add_mk]
        simp only [map_add, map_mul, map_pow, ← hvdef, pow_add]
        congr 1 <;> field_simp
      algebraMap_mem' := by
        intro c
        obtain ⟨h1, h2⟩ := hsmul 1 c _ (hw k₁)
        refine ⟨1, _, h1, ?_⟩
        rw [h2, map_smul, Algebra.smul_def, pow_one, pow_one, mul_div_cancel_right₀ _ hv,
          mul_div_cancel_right₀ _ hu]
        rfl }
  let p : Γ →ₐ[K] Ω := (AlgHom.fst K Ω L).comp Γ.val
  let ψ : Γ →ₐ[K] L := (AlgHom.snd K Ω L).comp Γ.val
  have hp : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, a, G, hG, rfl⟩ h
    have h' : g G / v ^ a = 0 := h
    have hG0 : g G = 0 := by simpa [hv] using h'
    apply Subtype.ext
    show (g G / v ^ a, val a G / u ^ a) = 0
    rw [hG0, hker _ _ hG hG0, zero_div, zero_div]
    rfl
  have : IsDomain Γ := hp.isDomain p.toRingHom
  have hinj : Function.Injective ψ := by
    refine injective_of_relations ((trdeg_le_of_injective p hp).trans htr) ψ (fun q => t (q.1.succ, q.2))
      (ht.comp (fun q : Fin D × Fin N => (q.1.succ, q.2)) ?_)
      (fun k => ⟨_, 1, w k, hw k, rfl⟩) k₁ ?_ ?_
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      simpa using h
    · show u / u ^ 1 = 1
      rw [pow_one, div_self hu]
    · intro i
      show ∑ k, t (i.succ, k) * (val 1 (w k) / u ^ 1) = 0
      simp only [← mul_div_assoc]
      rw [← Finset.sum_div, hrel, zero_div]
  intro hz
  have h1 : (⟨_, k, F, hF, rfl⟩ : Γ) = 0 := hinj (by
    rw [map_zero]
    show val k F / u ^ k = 0
    rw [hz, zero_div])
  have h2 : g F / v ^ k = 0 := congrArg (fun z : Γ => (z : Ω × L).1) h1
  exact hg (by simpa [hv] using h2)
end GlobalTheory.SecCount
