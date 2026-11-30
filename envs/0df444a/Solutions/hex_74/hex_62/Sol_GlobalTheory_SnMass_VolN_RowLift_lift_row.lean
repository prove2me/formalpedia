-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.RowLift.lift_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:26:34.958132+00:00
-- url     : https://prove2.me/submissions/1b6e6d6e-1925-490c-8815-ff825e79c164

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroupStatement
import Definitions.hex_9b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowIsometryEntriesInModelCoordinates
import Definitions.hex_32.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentAntidiagonalMemSkewLattice
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_8a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftRowMiddleSpaceIntegralPoint
import Theorems.hex_74.hex_3f.Thm_GlobalTheory_SnMass_VolN_RowLift_Hpk_mulVec_eI
import Theorems.hex_55.hex_b9.Thm_GlobalTheory_SnMass_VolN_RowLift_herm_bvec_eI
import Theorems.hex_61.hex_5f.Thm_GlobalTheory_SnMass_VolN_RowLift_herm_bvec_esI
import Theorems.hex_32.hex_c6.Thm_GlobalTheory_SnMass_VolN_RowLift_coord_zero
import Theorems.hex_0d.hex_22.Thm_GlobalTheory_SnMass_VolN_RowLift_exists_add_conj_eq_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a2.hex_52.Thm_GlobalTheory_SelfDualLatticeCompare_conj_conj
import Theorems.hex_94.hex_a1.Thm_GlobalTheory_SnMass_VolN_IntG_Hpk_mulVec_esI
import Theorems.hex_ef.hex_fd.Thm_GlobalTheory_SnMass_VolN_IntG_mem_dInv_two_mul
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_SnMass_VolN_rowE_entries
import Theorems.hex_cf.hex_9e.Thm_GlobalTheory_T_rowE_mem_GN_of_form_add_trace_eq_zero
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
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.RowLift
namespace GlobalTheory.SnMass.VolN.RowLift
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E) (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ), IsVolData σ J Λ P f T A s → ∀ (a : Fin r) (l : InfinitePlace E → Fin (k + 1) → ℂ), l ∈ homLat (σ : E →+* E) J Λ P f A (dInv E (r - a.val)) (s a) → ∃ γ ∈ GN (σ : E →+* E) J Λ P, (∀ w, cM k r (.inr (.inl a)) (Matrix.of.symm (gM A γ w)) = l w) ∧ ∀ β : Bk r, β ≠ (.inr (.inl a)) → degB r β ≤ degB r (.inr (.inl a)) → ∀ w, cM k r β (Matrix.of.symm (gM A γ w)) = 0 := by
  intro F E _ _ _ _ _ σ k r J Λ P f T A s hD a l hl
  obtain ⟨t₀, ⟨ht₀, htΛ⟩, hlt⟩ := hl
  have hD' := hD
  obtain ⟨hCM, hU, hND, hSD, -, -, -, hMod, hs, hAd⟩ := hD
  have hconj : ∀ (τ : E →+* ℂ) x, τ ((σ : E →+* E) x) = star (τ x) := hCM.2.2.2
  have hσσ : ∀ x, σ (σ x) = x := GlobalTheory.SelfDualLatticeCompare.conj_conj hCM
  let te : E ≃ₐ[ℚ] E := AlgEquiv.ofAlgHom (σ : E →+* E).toRatAlgHom (σ : E →+* E).toRatAlgHom
    (AlgHom.ext hσσ) (AlgHom.ext hσσ)
  have hte : ∀ x, te x = σ x := fun _ => rfl
  set y : Fin (2 * r + k + 1) → E := -t₀ with hy
  set c : E := form (σ : E →+* E) J y y with hc
  obtain ⟨θ, hθ⟩ := exists_add_conj_eq_one hCM hU

  have hfix : σ c = c := by
    have hJ : ∀ i j, σ (J i j) = J j i := fun i j => hND.1 j i
    simp only [hc, form, dotProduct, Matrix.mulVec, map_sum, map_mul, RingHom.coe_coe, hσσ, hJ]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

  have hyΛ : ∀ x ∈ (dInv E (r - a.val))⁻¹, x • y ∈ Λ := by
    intro x hx
    have := Λ.neg_mem (htΛ x hx)
    rwa [← smul_neg] at this
  have hDm : ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) ^ (r - a.val) = (dInv E (r - a.val))⁻¹ := by
    simp [dInv, inv_pow]
  have hmem : c ∈ dInv E (2 * (r - a.val)) := by
    refine IntG.mem_dInv_two_mul te (fun x => hσσ x) _ c ?_
    intro x hx x' hx'
    rw [hDm] at hx hx'
    have h2 := (hSD.2 _).1 (hyΛ x hx) _ (hyΛ x' hx')
    have h3 : form (σ : E →+* E) J (x • y) (x' • y) = x * te x' * c := by
      have e1 : (fun i => (σ : E →+* E) ((x' • y) i)) = (σ x') • fun i => (σ : E →+* E) (y i) := by
        funext i; simp
      rw [form, e1, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hc, form, hte]
      simp only [smul_eq_mul]
      ring
    rwa [h3] at h2
  set t : E := -((θ : E) * c) with ht
  have htm : t ∈ dInv E (2 * (r - a.val)) := by
    have h1 : θ • c ∈ dInv E (2 * (r - a.val)) := Submodule.smul_mem (dInv E (2 * (r - a.val))).coeToSubmodule θ hmem
    have h2 := Submodule.neg_mem (dInv E (2 * (r - a.val))).coeToSubmodule h1
    have h3 : -(θ • c) = t := by rw [ht, Algebra.smul_def]
    rw [h3] at h2
    exact h2
  have hsum : form (σ : E →+* E) J y y + t + σ t = 0 := by
    rw [← hc, ht, map_neg, map_mul, hfix]
    linear_combination (-c) * hθ
  have horth : ∀ b : Fin r, form (σ : E →+* E) J y (fun i => P i b.castSucc) = 0 ∧
      form (σ : E →+* E) J y (fun i => f i b) = 0 := by
    intro b
    have h1 := ht₀ b
    constructor
    · simp only [hy, form, Matrix.mulVec_neg, dotProduct_neg, neg_eq_zero]
      exact h1.1
    · simp only [hy, form, Matrix.mulVec_neg, dotProduct_neg, neg_eq_zero]
      exact h1.2
  have hγ := GlobalTheory.T.rowE_mem_GN_of_form_add_trace_eq_zero F E σ k r J Λ P f T A s hD' a y t (fun b _ => (horth b).1) hsum hyΛ htm
  have hent := GlobalTheory.SnMass.VolN.rowE_entries F E σ k r J Λ P f T A s hD' a y t

  have hzS : ∀ (w : InfinitePlace E) (b : Fin r), ((A w).mulVec fun l => w.embedding (y l)) (esI k r b) = 0 := by
    intro w b
    have h1 := coord_zero (σ : E →+* E) w.embedding (hconj _) J (A w) (hMod w) y (fun i => P i b.castSucc)
      (horth b).1 (s b) (hs b).ne' (eI k r b) (by simpa using (hAd w b).1)
    rwa [Hpk_mulVec_eI] at h1
  have hzE : ∀ (w : InfinitePlace E) (b : Fin r), ((A w).mulVec fun l => w.embedding (y l)) (eI k r b) = 0 := by
    intro w b
    have h1 := coord_zero (σ : E →+* E) w.embedding (hconj _) J (A w) (hMod w) y (fun i => f i b)
      (horth b).2 (s b)⁻¹ (inv_ne_zero (hs b).ne') (esI k r b) (by simpa using (hAd w b).2)
    rwa [IntG.Hpk_mulVec_esI] at h1
  have nEE : ∀ b c : Fin r, b ≠ c → eI k r b ≠ eI k r c := by
    intro b c h e
    have h1 := congrArg Fin.val e
    simp only [eI] at h1
    exact h (Fin.ext h1)
  have nES : ∀ b c : Fin r, eI k r b ≠ esI k r c := by
    intro b c e
    have h1 := congrArg Fin.val e
    have := b.isLt
    have := c.isLt
    simp only [eI, esI] at h1
    omega
  have nEW : ∀ (b : Fin r) (j : Fin (k + 1)), eI k r b ≠ wI k r j := by
    intro b j e
    have h1 := congrArg Fin.val e
    have := b.isLt
    simp only [eI, wI] at h1
    omega
  have nWS : ∀ (j : Fin (k + 1)) (b : Fin r), wI k r j ≠ esI k r b := by
    intro j b e
    have h1 := congrArg Fin.val e
    have := b.isLt
    have := j.isLt
    simp only [esI, wI] at h1
    omega
  have nSS : ∀ b c : Fin r, b ≠ c → esI k r b ≠ esI k r c := by
    intro b c h e
    have h1 := congrArg Fin.val e
    have := b.isLt
    have := c.isLt
    simp only [esI] at h1
    exact h (Fin.ext (by omega))
  refine ⟨_, hγ, fun w => ?_, fun β hβ hdeg w => ?_⟩
  · funext j
    change gM A _ w (eI k r a) (wI k r j) = l w j
    have hAy : ((A w).mulVec fun l => w.embedding (y l)) = -((A w).mulVec fun l => w.embedding (t₀ l)) := by
      rw [← Matrix.mulVec_neg]
      congr 1
      funext i
      simp [hy]
    rw [hent w, if_neg (nEW a j), if_neg (nWS j a), if_pos rfl, hlt w j, hAy]
    simp [herm, Matrix.mulVec_neg, star_neg]
  · rcases β with p | b | p | b
    · change gM A _ w (eI k r p.1.1) (eI k r p.1.2) = 0
      have hne : p.1.1 ≠ p.1.2 := p.2.ne
      have h1 : eI k r p.1.2 ≠ esI k r a := nES _ _
      rw [hent w, if_neg (nEE _ _ hne), if_neg h1, herm_bvec_eI, hzS]
      simp
    · have hba : b ≠ a := fun h => hβ (by rw [h])
      show (fun j => gM A _ w (eI k r b) (wI k r j)) = (0 : Fin (k + 1) → ℂ)
      funext j
      rw [hent w, if_neg (nEW b j), if_neg (nWS j a), if_neg (nEE _ _ hba)]
      simp
    · change gM A _ w (eI k r p.1.1) (esI k r p.1.2) = 0
      have hh : herm (Hpk k r) (bvec (esI k r p.1.2)) ((A w).mulVec fun l => w.embedding (y l)) = 0 := by
        rw [herm_bvec_esI, hzE]
        simp
      rw [hent w, if_neg (nES _ _), hh]
      by_cases h2 : p.1.2 = a
      · have h1 : p.1.1 ≠ a := h2 ▸ p.2.ne
        rw [h2, if_pos rfl, if_neg (nEE _ _ h1), hzE]
        simp
      · rw [if_neg (nSS _ _ h2)]
        simp
    · change (gM A _ w (eI k r b) (esI k r b)).im = 0
      have hba : b ≠ a := by
        rintro rfl
        change 2 * r - 2 * b.val ≤ r - b.val at hdeg
        have := b.isLt
        omega
      rw [hent w, if_neg (nES _ _), if_neg (nSS _ _ hba), if_neg (nEE _ _ hba)]
      simp
end GlobalTheory.SnMass.VolN.RowLift
