-- Prove2me | solution 1 for GlobalTheory.FlagMeas.SizeMove.ht_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:08:43.309135+00:00
-- url     : https://prove2.me/submissions/c62441d2-2021-440c-97f3-ec35b45e6b5b

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
import Theorems.hex_38.hex_e6.Thm_GlobalTheory_FlagMeas_SizeMove_gram_move
import Theorems.hex_4a.hex_f3.Thm_GlobalTheory_FlagMeas_SizeMove_norm_det_gram
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1e.hex_17.Thm_Formalism_HN_htGram
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_62.Thm_GlobalTheory_Count_FrameMajorant_comap_bijective
import Theorems.hex_34.hex_b0.Thm_GlobalTheory_Count_FrameMajorant_frames_give_majorants
import Theorems.hex_69.hex_36.Thm_GlobalTheory_Count_FrameMajorant_frm_unit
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.FlagMeas.SizeMove
section LinAlg
variable {n : ℕ}
end LinAlg
variable (I : AutInst)
private theorem crd_sum_smul' (v : InfinitePlace I.F) {r : ℕ} (e : Fin r → Fin I.n → I.E) (t : Fin r → I.E) :
    crd I v (∑ a, t a • e a) = ∑ a, I.φ v (t a) • crd I v (e a) := by
  have h : (fun l => I.φ v ((∑ a, t a • e a) l)) = ∑ a, I.φ v (t a) • fun l => I.φ v (e a l) := by
    ext l; simp [Finset.sum_apply, map_sum]
  simp only [crd]
  rw [h, Matrix.mulVec_sum]
  simp [Matrix.mulVec_smul]
private theorem linearIndependent_crd_of_linearIndependent (v : InfinitePlace I.F) {r : ℕ} (e : Fin r → Fin I.n → I.E)
    (he : LinearIndependent I.E e) : LinearIndependent ℂ (fun a => crd I v (e a)) := by
  set M : Matrix (Fin I.n) (Fin r) I.E := Matrix.of fun l a => e a l with hM
  have hinj : LinearMap.ker (Matrix.toLin' M) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have h0 : ∑ a, z a • e a = 0 := by
      ext l
      have := congrFun hz l
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hM, mul_comm, Finset.sum_apply] using this
    exact funext (Fintype.linearIndependent_iff.1 he z h0)
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  set N := LinearMap.toMatrix' h with hN
  have hNM : N * M = 1 := by
    have h1 : LinearMap.toMatrix' (h ∘ₗ Matrix.toLin' M) = 1 := by rw [hh, LinearMap.toMatrix'_id]
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] at h1
  have hNM' : N.map (I.φ v) * M.map (I.φ v) = 1 := by
    rw [← Matrix.map_mul, hNM, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Fintype.linearIndependent_iff]
  intro z hz
  have hM' : M.map (I.φ v) *ᵥ z = ∑ a, z a • fun l => I.φ v (e a l) := by
    ext l
    simp [Matrix.mulVec, dotProduct, hM, Finset.sum_apply, mul_comm]
  have h1 : (I.P v)⁻¹ *ᵥ (M.map (I.φ v) *ᵥ z) = 0 := by
    rw [hM', Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
    exact hz
  have hPu : IsUnit (I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)
  have h2 : M.map (I.φ v) *ᵥ z = 0 := by
    have h3 : M.map (I.φ v) *ᵥ z = I.P v *ᵥ ((I.P v)⁻¹ *ᵥ (M.map (I.φ v) *ᵥ z)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPu, Matrix.one_mulVec]
    rw [h3, h1, Matrix.mulVec_zero]
  have h3 : z = N.map (I.φ v) *ᵥ (M.map (I.φ v) *ᵥ z) := by
    rw [Matrix.mulVec_mulVec, hNM', Matrix.one_mulVec]
  intro a
  rw [h3, h2, Matrix.mulVec_zero]
  rfl
private theorem span_crd_eq_flagAt_of_spanning {a : ℕ} (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) (i : Fin (a + 1))
    (v : InfinitePlace I.F) {r : ℕ} (e : Fin r → Fin I.n → I.E) (he : ∀ b, e b ∈ S i)
    (hsp : ∀ y ∈ S i, y ∈ Submodule.span I.E (Set.range e)) :
    Submodule.span ℂ (Set.range fun b => crd I v (e b)) = flagAt I S v i := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨e b, he b, rfl⟩
  · simp only [flagAt]
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun I.E).1 (hsp y hy)
    change crd I v (∑ b, t b • e b) ∈ _
    rw [crd_sum_smul']
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
end GlobalTheory.FlagMeas.SizeMove
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SizeMove
variable (I : AutInst)
namespace GlobalTheory.FlagMeas.SizeMove
theorem _root_.solution {a : ℕ} (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) (i : Fin (a + 1))
    (hS : (S i).FG) (xf : I.Gf) (g k : I.Ginf)
    (hg : ∀ v, ∀ y ∈ flagAt I S v i, uMat (g v) *ᵥ y ∈ flagAt I S v i) (hk : ∀ v, k v ∈ maxK (I.ε v)) :
    Formalism.HN.ht (bas I) (frm I (g * k, xf)) (S i) * (∏ v, detOn (uMat (g v)) (flagAt I S v i)) ^ 2 =
      Formalism.HN.ht (bas I) (frm I (1, xf)) (S i) := by
  classical
  obtain ⟨s, hsS, hspan, hli⟩ := exists_linearIndependent I.E (S i : Set (Fin I.n → I.E))
  have hsfin : s.Finite := hli.setFinite
  haveI := hsfin.fintype
  set σ : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm with hσ
  set e : Fin (Fintype.card s) → Fin I.n → I.E := fun b => (σ b : Fin I.n → I.E) with he
  have hrange : Set.range e = s := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩; exact (σ b).2
    · intro hy; exact ⟨σ.symm ⟨y, hy⟩, by simp [he]⟩
  have heli : LinearIndependent I.E e := hli.comp σ σ.injective
  have heS : ∀ b, e b ∈ S i := fun b => hsS (σ b).2
  have hsp : ∀ y ∈ S i, y ∈ Submodule.span I.E (Set.range e) := by
    intro y hy; rw [hrange, hspan]; exact Submodule.subset_span hy
  have hrk : Formalism.HN.rkK (S i) = Fintype.card s := by
    unfold Formalism.HN.rkK
    have h := finrank_span_eq_card heli
    rw [hrange] at h
    rw [← hspan, h, Fintype.card_fin]
  have hle : Submodule.span (𝓞 I.E) (Set.range e) ≤ S i := by
    rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact heS b
  have hTC : IsTotallyComplex I.E := (GlobalTheory.Count.FrameMajorant.frames_give_majorants I (1, xf)).1
  have key : ∀ x : I.GA, Formalism.HN.ht (bas I) (frm I x) (S i) *
      (((Submodule.span (𝓞 I.E) (Set.range e)).toAddSubgroup.relIndex (S i).toAddSubgroup : ℕ) : ℝ) =
        ∏ w, (Formalism.HN.gramPl (bas I) (frm I x) w e).det.re ∧
      0 < ∏ w, (Formalism.HN.gramPl (bas I) (frm I x) w e).det.re := by
    intro x
    have hu : ∀ w, IsUnit (frm I x w).det := fun w => GlobalTheory.Count.FrameMajorant.frm_unit I x w
    have h := Formalism.HN.htGram I.E (Fin I.n → I.E) (Fin I.n) (bas I) (frm I x) hu _ e heli
    have hp := (Formalism.HN.plLat I.E (Fin I.n → I.E) (Fin I.n) (bas I) (frm I x) hu
      (Submodule.span (𝓞 I.E) (Set.range e)) (Submodule.fg_span (Set.finite_range e))).2.2
    refine ⟨?_, ?_⟩
    · rw [← h.1]; exact h.2 (S i) hS hle hrk
    · rw [← h.1]; exact hp
  obtain ⟨k1, -⟩ := key (g * k, xf)
  obtain ⟨k2, hpos2⟩ := key (1, xf)
  have hidx0 : (((Submodule.span (𝓞 I.E) (Set.range e)).toAddSubgroup.relIndex (S i).toAddSubgroup : ℕ) : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at k2; rw [← k2] at hpos2; exact lt_irrefl _ hpos2
  have e1 : ∀ v, uMat ((g * k, xf).1 v) = uMat (g v) * uMat (k v) := fun v => rfl
  have e2 : ∀ v, uMat (((1 : I.Ginf), xf).1 v) = 1 := fun v => rfl
  have hplace : ∀ w : InfinitePlace I.E,
      (Formalism.HN.gramPl (bas I) (frm I (g * k, xf)) w e).det.re *
        detOn (uMat (g (w.comap (algebraMap I.F I.E)))) (flagAt I S (w.comap (algebraMap I.F I.E)) i) ^ 2 =
      (Formalism.HN.gramPl (bas I) (frm I (1, xf)) w e).det.re := by
    intro w
    rw [norm_det_gram I (g * k, xf) w e, norm_det_gram I (1, xf) w e, e1, e2, inv_one]
    simp only [Matrix.one_mulVec]
    have hfl := span_crd_eq_flagAt_of_spanning I S i (w.comap (algebraMap I.F I.E)) e heS hsp
    rw [← hfl]
    have hg1 : IsUnit (uMat (g (w.comap (algebraMap I.F I.E)))).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
    have hW : ∀ y ∈ Submodule.span ℂ (Set.range fun b => crd I (w.comap (algebraMap I.F I.E)) (e b)),
        uMat (g (w.comap (algebraMap I.F I.E))) *ᵥ y ∈
          Submodule.span ℂ (Set.range fun b => crd I (w.comap (algebraMap I.F I.E)) (e b)) := by
      rw [hfl]; exact hg _
    exact gram_move _ (linearIndependent_crd_of_linearIndependent I _ e heli) _ _ hg1 (hk _) hW
  have hbij := GlobalTheory.Count.FrameMajorant.comap_bijective I
  have hprod : (∏ w, (Formalism.HN.gramPl (bas I) (frm I (g * k, xf)) w e).det.re) *
      (∏ v, detOn (uMat (g v)) (flagAt I S v i)) ^ 2 =
      ∏ w, (Formalism.HN.gramPl (bas I) (frm I (1, xf)) w e).det.re := by
    rw [← Finset.prod_pow, ← Fintype.prod_bijective _ hbij
      (fun w => detOn (uMat (g (w.comap (algebraMap I.F I.E)))) (flagAt I S (w.comap (algebraMap I.F I.E)) i) ^ 2)
      (fun v => detOn (uMat (g v)) (flagAt I S v i) ^ 2) (fun w => rfl), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => hplace w
  apply mul_right_cancel₀ hidx0
  rw [k2, ← hprod, ← k1]
  ring
end GlobalTheory.FlagMeas.SizeMove
