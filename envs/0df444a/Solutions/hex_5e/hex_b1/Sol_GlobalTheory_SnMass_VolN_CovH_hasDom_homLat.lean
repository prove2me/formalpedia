-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.CovH.hasDom_homLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:43.968185+00:00
-- url     : https://prove2.me/submissions/5f09396f-03bf-4761-8b02-0cddad10f997

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_SnMass_VolN_CovH_exists_basis
import Theorems.hex_3a.hex_37.Thm_GlobalTheory_SnMass_VolN_CovH_form_mulVec_left
import Theorems.hex_f4.hex_35.Thm_GlobalTheory_SnMass_VolN_CovH_exists_solve
import Theorems.hex_94.hex_84.Thm_GlobalTheory_SnMass_VolN_CovH_isLattice_coordLat
import Theorems.hex_18.hex_7d.Thm_GlobalTheory_SnMass_VolN_CovH_smul_mem_iff
import Theorems.hex_82.hex_a1.Thm_GlobalTheory_SnMass_VolN_CovH_herm_bvec_wI
import Theorems.hex_44.hex_de.Thm_GlobalTheory_SnMass_VolN_CovH_Cm_mulVec
import Theorems.hex_34.hex_c5.Thm_GlobalTheory_SnMass_VolN_CovH_mv_mulVec
import Theorems.hex_22.hex_64.Thm_GlobalTheory_SnMass_VolN_CovH_isUnit_det_Cm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SnMass_VolN_CovH_pairing_eq
import Theorems.hex_bc.hex_99.Thm_GlobalTheory_SnMass_VolN_CovH_exists_core
import Theorems.hex_73.hex_55.Thm_GlobalTheory_SnMass_VolN_CovH_hasDom_of_hasCov
import Theorems.hex_c6.hex_b9.Thm_GlobalTheory_SnMass_VolN_CovH_signConj_apply
import Theorems.hex_d3.hex_d8.Thm_GlobalTheory_SnMass_VolN_CovH_signConj_measurePreserving
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_77.Thm_GlobalTheory_HomCovolume_HasCov_of_measurePreserving
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_HomCovolume_mem_latAt
import Theorems.hex_e0.hex_ae.Thm_GlobalTheory_HomCovolume_vInv_pow
import Theorems.hex_30.hex_8e.Thm_GlobalTheory_SnMass_FrameDual_dInv_ne_zero
import Theorems.hex_ab.hex_6f.Thm_GlobalTheory_SnMass_FrameDual_frameDualTupleIdeals_castAdd
import Theorems.hex_37.hex_a1.Thm_GlobalTheory_SnMass_FrameDual_frameDualTupleIdeals_natAdd
import Theorems.hex_40.hex_f5.Thm_GlobalTheory_SnMass_FrameDual_stab_dInv
import Theorems.hex_79.hex_83.Thm_GlobalTheory_SnMass_FrameDual_stab_one
import Theorems.hex_c9.hex_47.Thm_GlobalTheory_SnMass_VolN_form_conj
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_dd.hex_dc.Thm_P2M_GlobalTheory_SnMass_VolN_pairM_apply__d4ba185aadd9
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
attribute [local simp] GlobalTheory.mem_prodLpLattice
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable {E : Type} [Field E] [NumberField E]
attribute [local instance] haar_two
namespace GlobalTheory.SnMass.VolN.CovH
theorem _root_.solution (hE : IsTotallyComplex E) (σ : E →+* E) (hσ : ∀ x, σ (σ x) = x)
    (hτ : ∀ (τ : E →+* ℂ) (x : E), τ (σ x) = star (τ x)) {k r : ℕ}
    {J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E} (hJ : ∀ i j, σ (J j i) = J i j) (hdetJ : J.det ≠ 0)
    {Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)} (hSD : GlobalTheory.SgGlob.SelfDual σ J Λ)
    {P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E} {f : Matrix (Fin (2 * r + k + 1)) (Fin r) E} {T : E}
    (hPP : pairM σ J P P = TF r T) (hDu : IsDual σ J P f) (hLat : tupLat (id1 E r) (sideM P f) ≤ Λ)
    {A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hMod : ∀ w, (A w)ᴴ * Hpk k r * A w = J.map w.embedding) {s : Fin r → ℝ} (hs : ∀ a, 0 < s a)
    (hAd : Adapted A P f s) {I : FractionalIdeal (𝓞 E)⁰ E} (hI : I ≠ 0) (hIs : Stab σ I) {c : ℝ} (hc : 0 < c) :
    HasDom volume (homLat σ J Λ P f A I c)
      (ENNReal.ofReal (((FractionalIdeal.absNorm I : ℝ) * Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E *
        c ^ (2 * Fintype.card (InfinitePlace E))) ^ (k + 1))) := by
  set e : Fin r → Fin (2 * r + k + 1) → E := fun c i => P i c.castSucc with he
  set g : Fin r → Fin (2 * r + k + 1) → E := fun c i => f i c with hg
  have hee : ∀ c d, form σ J (e c) (e d) = 0 := fun c d => by
    have := congrFun (congrFun hPP d.castSucc) c.castSucc
    rw [pairM_apply'] at this
    rw [show form σ J (e c) (e d) = _ from this]
    simp [TF, Matrix.diagonal_apply, (Fin.castSucc_lt_last _).ne]
  have hgg : ∀ c d, form σ J (g c) (g d) = 0 := fun c d => by
    have := congrFun (congrFun hDu.2 d) c
    rw [pairM_apply'] at this
    exact this
  have hge : ∀ c d, form σ J (g c) (e d) = if c = d then 1 else 0 := fun c d => by
    have := congrFun (congrFun hDu.1 d.castSucc) c
    rw [pairM_apply'] at this
    rw [show form σ J (g c) (e d) = _ from this]
    simp [eq_comm]
  have heg : ∀ c d, form σ J (e c) (g d) = if c = d then 1 else 0 := fun c d => by
    rw [← form_conj σ J hσ hJ, hge]
    by_cases h : d = c
    · simp [h]
    · simp [h, Ne.symm h]
  have hle : ∀ c, ∀ x ∈ dInv E (r - c.val), x • e c ∈ Λ := fun c x hx =>
    hLat (Submodule.subset_span ⟨Fin.castAdd r c.castSucc, x, by rwa [FrameDual.frameDualTupleIdeals_castAdd], by
      ext i; simp [sideM, he]⟩)
  have hlg : ∀ c, ∀ x ∈ (dInv E (r - c.val))⁻¹, x • g c ∈ Λ := fun c x hx =>
    hLat (Submodule.subset_span ⟨Fin.natAdd (r + 1) c, x, by rwa [FrameDual.frameDualTupleIdeals_natAdd], by
      ext i; simp [sideM, hg]⟩)
  obtain ⟨Y, Ly, hY, hW⟩ := exists_basis (n := 2 * r + k + 1) (m := k + 1) σ J (by ring) e g hge heg hee hgg
  have hcol : ∀ j b, form σ J (fun i => Y i j) (e b) = 0 ∧ form σ J (fun i => Y i j) (g b) = 0 := fun j =>
    (hW _).2 ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single_one]⟩
  have hBu : ∀ w, IsUnit (A w).det := fun w => by
    refine Ne.isUnit fun h0 => hdetJ ?_
    have h1 := congrArg Matrix.det (hMod w)
    rw [Matrix.det_mul, h0, mul_zero] at h1
    have h2 : (J.map w.embedding).det = w.embedding J.det := (RingHom.map_det _ _).symm
    rw [h2] at h1
    exact (map_eq_zero _).1 h1.symm
  have hAe : ∀ (w : InfinitePlace E) a, A w *ᵥ mv w.embedding (e a) = (s a : ℂ) • bvec (eI k r a) :=
    fun w a => (hAd w a).1
  have hAg : ∀ (w : InfinitePlace E) a, A w *ᵥ mv w.embedding (g a) = ((s a)⁻¹ : ℂ) • bvec (esI k r a) :=
    fun w a => (hAd w a).2
  set C : InfinitePlace E → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun w => Cm w.embedding (A w) Y with hCdef
  have hCu : ∀ w, IsUnit (C w).det := fun w =>
    isUnit_det_Cm σ J w.embedding (A w) (hτ _) (hMod w) (hBu w) hs (hAe w) (hAg w) hY hcol
  have hlat := isLattice_coordLat σ J hSD hY

  have hrow : ∀ (t : Fin (2 * r + k + 1) → E) (w : InfinitePlace E) (l : Fin (k + 1)),
      herm (Hpk k r) (bvec (wI k r l)) (A w *ᵥ mv w.embedding t) =
        (((Matrix.of fun _ j => form σ J (fun i => Y i j) t : Matrix (Fin 1) (Fin (k + 1)) E)).map w.embedding *
          (C w)⁻¹) 0 l := by
    intro t w l
    have h1 : ((Matrix.of fun _ j => form σ J (fun i => Y i j) t : Matrix (Fin 1) (Fin (k + 1)) E)).map w.embedding =
        (Matrix.of fun _ l => herm (Hpk k r) (bvec (wI k r l)) (A w *ᵥ mv w.embedding t) :
          Matrix (Fin 1) (Fin (k + 1)) ℂ) * C w := by
      ext i j
      rw [Matrix.map_apply, Matrix.of_apply,
        pairing_eq σ J w.embedding (A w) (hτ _) (hMod w) hs (hAe w) (hAg w) hcol t j]
      rfl
    rw [h1, Matrix.mul_nonsing_inv_cancel_right _ _ (hCu w)]
    rfl

  have hiff : ∀ (I : FractionalIdeal (𝓞 E)⁰ E), I ≠ 0 → Stab σ I → ∀ (c : ℝ) (z : InfinitePlace E → Fin (k + 1) → ℂ),
      z ∈ homLat σ J Λ P f A I c ↔ ∃ T : Matrix (Fin 1) (Fin (k + 1)) E,
        (∀ y ∈ coordLat Λ Y, (T *ᵥ y) 0 ∈ I) ∧
        ∀ w l, z w l = (c : ℂ) * (T.map w.embedding * (C w)⁻¹) 0 l := by
    intro I hI hIs c z
    have hsm := fun (t : Fin (2 * r + k + 1) → E) (ht : ∀ b, form σ J t (e b) = 0 ∧ form σ J t (g b) = 0) =>
      smul_mem_iff σ J hσ hJ hSD e g hee hgg hge heg (fun c => dInv E (r - c.val))
        (fun c => FrameDual.dInv_ne_zero _) (fun c => FrameDual.stab_dInv hσ _) hle hlg hI hIs ht
    have hTy : ∀ (t : Fin (2 * r + k + 1) → E) (y : Fin (k + 1) → E),
        ((Matrix.of fun _ j => form σ J (fun i => Y i j) t : Matrix (Fin 1) (Fin (k + 1)) E) *ᵥ y) 0 =
          form σ J (Y *ᵥ y) t := by
      intro t y
      rw [form_mulVec_left]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    constructor
    · rintro ⟨t, ⟨htW, htc⟩, hz⟩
      refine ⟨Matrix.of fun _ j => form σ J (fun i => Y i j) t, fun y hy => ?_, fun w l => ?_⟩
      · rw [hTy]
        exact (hsm t htW).1 htc _ hy ((hW _).2 ⟨y, rfl⟩)
      · rw [← hrow]
        exact hz w l
    · rintro ⟨Tm, hT, hz⟩
      obtain ⟨u, hu⟩ := exists_solve σ J hσ hJ hdetJ e g hee hgg hge heg hY hW (Tm 0)
      have hT' : Tm = Matrix.of fun _ j => form σ J (fun i => Y i j) (Y *ᵥ u) := by
        ext i j
        rw [Subsingleton.elim i 0, Matrix.of_apply, hu]
      have htW := (hW (Y *ᵥ u)).2 ⟨u, rfl⟩
      refine ⟨Y *ᵥ u, ⟨htW, (hsm _ htW).2 fun x hx hxW => ?_⟩, fun w l => ?_⟩
      · obtain ⟨y, rfl⟩ := (hW x).1 hxW
        rw [← hTy, ← hT']
        exact hT y hx
      · rw [hz, hT', ← hrow]
        rfl

  have hone : (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := one_ne_zero
  obtain ⟨L₁, hL₁, hcov₁⟩ := exists_core E hE (coordLat Λ Y) hlat C hCu hone one_pos
  have hmem : ∀ x, x ∈ latAt E (k + 1) (coordLat Λ Y) (gC E C) ↔ signConj E k x ∈ L₁ := by
    intro x
    have hofc : ∀ w, (Matrix.of (gC E C w))⁻¹ = C w := fun w =>
      Matrix.nonsing_inv_nonsing_inv _ (hCu w)
    have hval : ∀ (y : Fin (k + 1) → E) (w : InfinitePlace E) (l : Fin (k + 1)),
        (A w *ᵥ mv w.embedding (Y *ᵥ y)) (wI k r l) = (C w *ᵥ fun a => w.embedding (y a)) l := fun y w l => by
      rw [mv_mulVec]
      exact (Cm_mulVec w.embedding (A w) Y _ l).symm
    rw [hL₁, ← hiff 1 hone (stab_one σ) 1, mem_latAt]
    constructor
    · rintro ⟨y, hy, hx⟩
      refine ⟨Y *ᵥ y, ⟨(hW _).2 ⟨y, rfl⟩, fun c hc => ?_⟩, fun w l => ?_⟩
      · rw [inv_one] at hc
        obtain ⟨d, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hc
        exact (algebraMap_smul E d (Y *ᵥ y)) ▸ Λ.smul_mem d hy
      · have h1 := herm_bvec_wI k r l (A w *ᵥ mv w.embedding (Y *ᵥ y))
        rw [hval] at h1
        rw [signConj_apply, hx w, hofc]
        change _ = ((1 : ℝ) : ℂ) * herm (Hpk k r) (bvec (wI k r l)) (A w *ᵥ mv w.embedding (Y *ᵥ y))
        rw [h1]
        simp [mul_comm]
    · rintro ⟨t, ⟨htW, htc⟩, hz⟩
      have htΛ : t ∈ Λ := by
        have := htc 1 (by rw [inv_one]; exact (FractionalIdeal.mem_one_iff _).2 ⟨1, by simp⟩)
        simpa using this
      obtain ⟨y, rfl⟩ := (hW t).1 htW
      refine ⟨y, htΛ, fun w => ?_⟩
      ext l
      have h1 := hz w l
      have h2 := herm_bvec_wI k r l (A w *ᵥ mv w.embedding (Y *ᵥ y))
      rw [hval] at h2
      change _ = ((1 : ℝ) : ℂ) * herm (Hpk k r) (bvec (wI k r l)) (A w *ᵥ mv w.embedding (Y *ᵥ y)) at h1
      rw [h2, signConj_apply] at h1
      have h3 : star (x w l) = star ((C w *ᵥ fun a => w.embedding (y a)) l) := by
        have := congrArg (eps k l * ·) h1
        simp only [Complex.ofReal_one, one_mul] at this
        rw [← mul_assoc, eps_mul_self, one_mul, mul_comm (star _), ← mul_assoc, eps_mul_self, one_mul] at this
        exact this
      rw [hofc]
      exact star_injective h3
  obtain ⟨hd, hz, hcv⟩ := HasCov.of_measurePreserving (signConj E k) (signConj_measurePreserving k)
    hmem hcov₁
  have hv : 0 < Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E := by
    rw [vInv_pow E hE]
    have : (discr E : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero E
    positivity
  have hpos : 0 < covAt E (k + 1) (latAt E (k + 1) (coordLat Λ Y) (gC E C)) := ZLattice.covolume_pos _ _
  have hκ : covAt E (k + 1) (latAt E (k + 1) (coordLat Λ Y) (gC E C)) =
      (Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E) ^ (k + 1) := by
    have h1 : covAt E (k + 1) (latAt E (k + 1) (coordLat Λ Y) (gC E C)) = _ := hcv
    simp only [map_one, Rat.cast_one, one_mul, one_pow, mul_one, pow_mul] at h1
    generalize covAt E (k + 1) (latAt E (k + 1) (coordLat Λ Y) (gC E C)) = κ at h1 hpos
    have hvk := pow_pos hv (k + 1)
    generalize (Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E) ^ (k + 1) = v at h1 hvk ⊢
    have h2 : κ * κ = v * v := by
      calc κ * κ = v * (v / κ) * κ := by rw [← h1]
        _ = v * v := by field_simp
    rcases mul_self_eq_mul_self_iff.1 h2 with h | h
    · exact h
    · linarith
  obtain ⟨L, hL, hcov⟩ := exists_core E hE (coordLat Λ Y) hlat C hCu hI hc
  refine hasDom_of_hasCov (L := L) (fun z => (hL z).trans (hiff I hI hIs c z).symm) ?_
  rw [hκ, ← pow_mul, div_self (by rw [pow_mul]; exact (pow_pos hv _).ne'), mul_one] at hcov
  exact hcov
end GlobalTheory.SnMass.VolN.CovH
