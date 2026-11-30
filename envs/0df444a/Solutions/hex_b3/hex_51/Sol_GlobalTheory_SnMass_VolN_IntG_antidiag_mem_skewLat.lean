-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.IntG.antidiag_mem_skewLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:23:02.620282+00:00
-- url     : https://prove2.me/submissions/b80227bf-9f43-4f5c-895b-40ec8f5fac4c

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_32.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentAntidiagonalMemSkewLattice
import Theorems.hex_94.hex_a1.Thm_GlobalTheory_SnMass_VolN_IntG_Hpk_mulVec_esI
import Theorems.hex_ef.hex_fd.Thm_GlobalTheory_SnMass_VolN_IntG_mem_dInv_two_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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


section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise
namespace GlobalTheory.SnMass.VolN.IntG
section Field
variable {E : Type} [Field E] [NumberField E]
end Field
section Place
variable {E : Type} [Field E]
end Place
open NumberField IsDedekindDomain MeasureTheory Matrix in
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise in
variable {E : Type} [Field E] in
private lemma modelEntry_eq_sq_mul_pairing_lemma_6 (σ : E →+* E) {k r : ℕ}
    (J γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E)
    (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (s : Fin r → ℝ) (w : InfinitePlace E) (a : Fin r)
    (hconj : ∀ x, w.embedding (σ x) = star (w.embedding x))
    (hA : (A w)ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r * A w = J.map w.embedding)
    (hdet : (A w).det ≠ 0) (hs : s a ≠ 0)
    (hf : (A w *ᵥ fun i => w.embedding (f i a)) = ((s a : ℂ))⁻¹ • Pi.single (_root_.Formalism.QuantumDeterminants.esI k r a) 1) :
    _root_.GlobalTheory.SnMass.VolN.gM A γ w (_root_.Formalism.QuantumDeterminants.eI k r a) (_root_.Formalism.QuantumDeterminants.esI k r a) =
      ((s a : ℂ)) ^ 2 * w.embedding ((fun i => σ (f i a)) ⬝ᵥ (J *ᵥ (γ *ᵥ fun i => f i a))) := by
  set fw : Fin (2 * r + k + 1) → ℂ := fun i => w.embedding (f i a) with hfw
  have hs' : ((s a : ℂ)) ≠ 0 := by exact_mod_cast hs
  have hinv : (A w)⁻¹ *ᵥ Pi.single (_root_.Formalism.QuantumDeterminants.esI k r a) 1 = ((s a : ℂ)) • fw := by
    have h : Pi.single (_root_.Formalism.QuantumDeterminants.esI k r a) (1 : ℂ) = A w *ᵥ (((s a : ℂ)) • fw) := by
      rw [Matrix.mulVec_smul, hf, smul_smul, mul_inv_cancel₀ hs', one_smul]
    rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have h1 : _root_.GlobalTheory.SnMass.VolN.gM A γ w (_root_.Formalism.QuantumDeterminants.eI k r a) (_root_.Formalism.QuantumDeterminants.esI k r a) =
      ((s a : ℂ)) * (A w *ᵥ (γ.map w.embedding *ᵥ fw)) (_root_.Formalism.QuantumDeterminants.eI k r a) := by
    unfold _root_.GlobalTheory.SnMass.VolN.gM
    have e : (A w * γ.map w.embedding * (A w)⁻¹) (_root_.Formalism.QuantumDeterminants.eI k r a) (_root_.Formalism.QuantumDeterminants.esI k r a) =
        ((A w * γ.map w.embedding * (A w)⁻¹) *ᵥ Pi.single (_root_.Formalism.QuantumDeterminants.esI k r a) 1) (_root_.Formalism.QuantumDeterminants.eI k r a) := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [e, ← Matrix.mulVec_mulVec, hinv, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    rfl
  have h2 : w.embedding ((fun i => σ (f i a)) ⬝ᵥ (J *ᵥ (γ *ᵥ fun i => f i a))) =
      ((s a : ℂ))⁻¹ * (A w *ᵥ (γ.map w.embedding *ᵥ fw)) (_root_.Formalism.QuantumDeterminants.eI k r a) := by
    have e1 : w.embedding ((fun i => σ (f i a)) ⬝ᵥ (J *ᵥ (γ *ᵥ fun i => f i a))) =
        star fw ⬝ᵥ (J.map w.embedding *ᵥ (γ.map w.embedding *ᵥ fw)) := by
      simp [dotProduct, Matrix.mulVec, map_sum, hconj, hfw]
    rw [e1, ← hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, hf, star_smul, smul_dotProduct,
      show star (Pi.single (_root_.Formalism.QuantumDeterminants.esI k r a) 1 : Fin (2 * r + k + 1) → ℂ) =
        Pi.single (_root_.Formalism.QuantumDeterminants.esI k r a) 1 by
          ext i; by_cases h : i = _root_.Formalism.QuantumDeterminants.esI k r a <;> simp [Pi.single_apply, h],
      single_dotProduct, one_mul, _root_.GlobalTheory.SnMass.VolN.IntG.Hpk_mulVec_esI]
    simp [Complex.conj_ofReal]
  rw [h1, h2]
  field_simp
end GlobalTheory.SnMass.VolN.IntG
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.IntG
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise
namespace GlobalTheory.SnMass.VolN.IntG
namespace _root_.GlobalTheory.SnMass.VolN.IntG
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E)
    (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E)
    (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F)
    (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ) :
    _root_.GlobalTheory.SnMass.VolN.IsVolData σ J Λ P f T A s → ∀ γ ∈ _root_.GlobalTheory.SnMass.VolN.GN (σ : E →+* E) J Λ P, ∀ a : Fin r,
      (∀ w, (_root_.GlobalTheory.SnMass.VolN.gM A γ w (_root_.Formalism.QuantumDeterminants.eI k r a) (_root_.Formalism.QuantumDeterminants.esI k r a)).re = 0) →
      (fun w => (_root_.GlobalTheory.SnMass.VolN.gM A γ w (_root_.Formalism.QuantumDeterminants.eI k r a) (_root_.Formalism.QuantumDeterminants.esI k r a)).im) ∈
        _root_.GlobalTheory.SnMass.VolN.skewLat (σ : E →+* E) (_root_.GlobalTheory.SgGlob.dInv E (2 * (r - a.val))) (s a ^ 2) := by
  intro hV γ hγ a hre
  unfold _root_.GlobalTheory.SnMass.VolN.IsVolData at hV
  obtain ⟨hT, -, hJ, hΛ, -, -, hspan, hA, hs, hAd⟩ := hV
  simp only [_root_.GlobalTheory.SnMass.VolN.GN, Set.mem_setOf_eq, _root_.GlobalTheory.SgGlob.latMap] at hγ
  obtain ⟨-, hγΛ⟩ := hγ
  have hconj : ∀ (w : InfinitePlace E) (x : E), w.embedding (σ x) = star (w.embedding x) :=
    fun w x => hT.2.2.2 _ x
  set c : E := (fun i => σ (f i a)) ⬝ᵥ (J *ᵥ (γ *ᵥ fun i => f i a)) with hc
  have hdet : ∀ w : InfinitePlace E, (A w).det ≠ 0 := by
    intro w h
    have hd := congrArg Matrix.det (hA w)
    rw [Matrix.det_mul, Matrix.det_mul, h, mul_zero] at hd
    have hw : w.embedding J.det = 0 := by
      rw [RingHom.map_det]
      exact hd.symm
    exact hJ.2 ((map_eq_zero_iff _ w.embedding.injective).1 hw)
  have hentry : ∀ w, _root_.GlobalTheory.SnMass.VolN.gM A γ w (_root_.Formalism.QuantumDeterminants.eI k r a) (_root_.Formalism.QuantumDeterminants.esI k r a) =
      ((s a : ℂ)) ^ 2 * w.embedding c := fun w =>
    modelEntry_eq_sq_mul_pairing_lemma_6 (σ : E →+* E) J γ A f s w a (hconj w) (hA w) (hdet w) (hs a).ne'
      (hAd w a).2
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace E) := inferInstance
  have hinvol : ∀ x, σ (σ x) = x := fun x =>
    w₀.embedding.injective (by rw [hconj, hconj, star_star])
  have hsc : σ c = -c := by
    apply w₀.embedding.injective
    have h0 := hre w₀
    rw [hentry] at h0
    have hre0 : (w₀.embedding c).re = 0 := by
      have e : (((s a : ℂ)) ^ 2 * w₀.embedding c).re = (s a) ^ 2 * (w₀.embedding c).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [e] at h0
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (hs a).ne')
    rw [hconj, map_neg]
    apply Complex.ext <;> simp [hre0]
  have hmemΛ : ∀ z ∈ ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) ^ (r - a.val),
      (z • fun i => f i a) ∈ Λ := by
    intro z hz
    apply hspan
    unfold _root_.GlobalTheory.SnMass.tupLat
    apply Submodule.subset_span
    refine ⟨Fin.natAdd (r + 1) a, z, ?_, ?_⟩
    · simp only [_root_.GlobalTheory.SnMass.id1, Fin.append_right]
      rw [_root_.GlobalTheory.SgGlob.dInv, inv_pow, inv_inv]
      exact hz
    · funext i
      simp [_root_.GlobalTheory.SnMass.sideM, Fin.append_right]
  let t : E ≃ₐ[ℚ] E :=
    { toFun := σ, invFun := σ, left_inv := hinvol, right_inv := hinvol,
      map_mul' := map_mul σ, map_add' := map_add σ,
      commutes' := fun q => by rw [eq_ratCast (algebraMap ℚ E) q]; exact map_ratCast σ q }
  have ht : ∀ x, t x = σ x := fun x => rfl
  unfold _root_.GlobalTheory.SnMass.VolN.skewLat
  refine ⟨c, ?_, hsc, fun w => ?_⟩
  · refine _root_.GlobalTheory.SnMass.VolN.IntG.mem_dInv_two_mul t (fun x => by rw [ht, ht, hinvol])
      (r - a.val) c ?_
    intro x hx y hy
    have hγmem : γ *ᵥ (x • fun i => f i a) ∈ Λ := by
      have hm := Submodule.mem_map_of_mem
        (f := (γ.mulVecLin.restrictScalars (𝓞 E))) (hmemΛ x hx)
      rw [hγΛ] at hm
      exact hm
    have hpair := (hΛ.2 _).1 hγmem _ (hmemΛ y hy)
    convert hpair using 1
    unfold _root_.GlobalTheory.SgAlg.form
    have e : (fun i => (σ : E →+* E) ((y • fun i => f i a) i)) =
        σ y • fun i => (σ : E →+* E) (f i a) := by
      funext i; simp
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, e, smul_dotProduct, dotProduct_smul, ht]
    change x * σ y * c = σ y * (x * c)
    ring
  · beta_reduce
    rw [hentry, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
end _root_.GlobalTheory.SnMass.VolN.IntG
end GlobalTheory.SnMass.VolN.IntG
