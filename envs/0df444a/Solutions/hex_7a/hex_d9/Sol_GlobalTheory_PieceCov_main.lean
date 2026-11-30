-- Prove2me | solution 1 for GlobalTheory.PieceCov.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:53:57.298827+00:00
-- url     : https://prove2.me/submissions/2f78b548-6f12-4c69-8fde-89d33ee7638b

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_0f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsNeZeroForallNormLeOfCovolumeLe
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrame
import Theorems.hex_c5.hex_52.Thm_GlobalTheory_PieceCov_relIndex_split
import Theorems.hex_1e.hex_f8.Thm_GlobalTheory_PieceCov_unit_X
import Theorems.hex_b0.hex_47.Thm_GlobalTheory_PieceCov_ht_index
import Theorems.hex_61.hex_34.Thm_GlobalTheory_PieceCov_covStd_index
import Theorems.hex_a8.hex_9f.Thm_GlobalTheory_PieceCov_gram_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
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



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.PieceCov
namespace GlobalTheory.PieceCov
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E], IsTotallyComplex E → ∀ (ι : Type) [Fintype ι] (n m : ℕ) (φ : ι → E →+* ℂ) (P : ι → Matrix (Fin n) (Fin n) ℂ) (X : InfinitePlace E → Matrix (Fin n) (Fin n) ℂ), PlaceMatch φ P X → (∀ v, IsUnit (P v)) → ∀ (F : ℕ → Submodule (𝓞 E) (Fin n → E)) (r : ℕ → ℕ) (T : ∀ b, Matrix (Fin n) (Fin (r b)) E) (T' : ∀ b, Matrix (Fin (r b)) (Fin n) E) (Λ : ∀ b, Submodule (𝓞 E) (Fin (r b) → E)), Biorth r m T T' → (∀ b, Submodule.IsLattice E (Λ b)) → (∀ k y, y ∈ F k ↔ ∀ b, T' b *ᵥ y ∈ Λ b ∧ (k ≤ b → T' b *ᵥ y = 0)) → ∀ U : ι → ∀ b, Matrix (Fin n) (Fin (r b)) ℂ, (∀ v, Biorth r m (U v) (fun b => (U v b)ᴴ)) → (∀ v k y, y ∈ locFlag (φ v) (P v) F k ↔ ∀ b, k ≤ b → (U v b)ᴴ *ᵥ y = 0) → ∀ b, covStd (r b) (Λ b) * ∏ v, ‖((U v b)ᴴ * ((P v)⁻¹ * (T b).map (φ v))).det‖ ^ 2 = Formalism.HermitianLatticesTheory.vInv E ^ (Formalism.HermitianLatticesTheory.fDeg E * r b) * pieceHt X F b := by
  intro E _ _ _ hE ι _ n m φ P X hm hP F r T T' Λ hT hΛ hF U hU hloc b
  have hfg : ∀ k, (F k).FG := by
    intro k
    refine Submodule.FG.of_le (Submodule.fg_finset_sup (Finset.range m)
      (fun s => (Λ s).map ((T s).mulVecLin.restrictScalars (𝓞 E))) fun s _ => (hΛ s).fg.map _) fun y hy => ?_
    have h1 : y = ∑ s ∈ Finset.range m, T s *ᵥ (T' s *ᵥ y) := by
      simp only [Matrix.mulVec_mulVec]
      rw [← Matrix.sum_mulVec, hT.2.2, Matrix.one_mulVec]
    rw [h1]
    refine Submodule.sum_mem _ fun s hs => ?_
    exact Finset.le_sup (f := fun s => (Λ s).map ((T s).mulVecLin.restrictScalars (𝓞 E))) hs
      ⟨_, ((hF k y).1 hy s).1, rfl⟩
  have hTT : ∀ w, T' b *ᵥ (T b *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hT.1 b, Matrix.one_mulVec]
  have hT0 : ∀ b', b' ≠ b → ∀ w, T' b' *ᵥ (T b *ᵥ w) = 0 := fun b' h w => by
    rw [Matrix.mulVec_mulVec, hT.2.1 b' b h, Matrix.zero_mulVec]
  have h01 : F b ≤ F (b + 1) := fun y hy =>
    (hF _ _).2 fun s => ⟨((hF _ _).1 hy s).1, fun h => ((hF _ _).1 hy s).2 (by omega)⟩
  have h0 : ∀ y ∈ F b, T' b *ᵥ y = 0 := fun y hy => ((hF _ _).1 hy b).2 le_rfl
  have h1 : ∀ y ∈ F (b + 1), T' b *ᵥ y ∈ Λ b ∧ y - T b *ᵥ (T' b *ᵥ y) ∈ F b := by
    intro y hy
    refine ⟨((hF _ _).1 hy b).1, (hF _ _).2 fun s => ?_⟩
    rw [Matrix.mulVec_sub]
    by_cases hs : s = b
    · subst hs
      rw [hTT, sub_self]
      exact ⟨zero_mem _, fun _ => rfl⟩
    · rw [hT0 s hs, sub_zero]
      exact ⟨((hF _ _).1 hy s).1, fun h => ((hF _ _).1 hy s).2 (by omega)⟩
  have hs : ∀ w ∈ Λ b, T b *ᵥ w ∈ F (b + 1) := by
    intro w hw
    refine (hF _ _).2 fun s => ?_
    by_cases hs : s = b
    · subst hs
      rw [hTT]
      exact ⟨hw, fun h => by omega⟩
    · rw [hT0 s hs]
      exact ⟨zero_mem _, fun _ => rfl⟩
  obtain ⟨e, he, hesp, heli⟩ := Submodule.exists_fun_fin_finrank_span_eq E (F b : Set (Fin n → E))
  obtain ⟨g, hg, hgsp, hgli⟩ : ∃ g : Fin (r b) → Fin (r b) → E, (∀ a, g a ∈ Λ b) ∧
      Submodule.span E (Set.range g) = ⊤ ∧ LinearIndependent E g := by
    have h := Submodule.exists_fun_fin_finrank_span_eq E (Λ b : Set (Fin (r b) → E))
    rw [(hΛ b).span_eq_top, finrank_top, Module.finrank_fin_fun] at h
    exact h
  set t : Fin (r b) → Fin n → E := fun a => T b *ᵥ g a with ht
  have htm : ∀ a, t a ∈ F (b + 1) := fun a => hs _ (hg a)
  have hli : LinearIndependent E (Sum.elim e t) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    have h2 := congrArg (fun y => T' b *ᵥ y) hc
    simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, ht, hTT, h0 _ (he _), smul_zero,
      Finset.sum_const_zero, zero_add, Matrix.mulVec_zero] at h2
    have h3 := Fintype.linearIndependent_iff.1 hgli _ h2
    simp only [h3, zero_smul, Finset.sum_const_zero, add_zero] at hc
    have h4 := Fintype.linearIndependent_iff.1 heli _ hc
    rintro (a | a)
    exacts [h4 a, h3 a]
  have hsp : Submodule.span E (F (b + 1) : Set (Fin n → E)) = Submodule.span E (Set.range (Sum.elim e t)) := by
    apply le_antisymm
    · rw [Submodule.span_le, Set.Sum.elim_range, Submodule.span_union, hesp]
      intro y hy
      have h2 : T b *ᵥ (T' b *ᵥ y) ∈ Submodule.span E (Set.range t) := by
        have h3 : T' b *ᵥ y ∈ Submodule.span E (Set.range g) := hgsp ▸ Submodule.mem_top
        have h4 := Submodule.mem_map_of_mem (f := (T b).mulVecLin) h3
        rwa [Submodule.map_span, ← Set.range_comp] at h4
      exact Submodule.mem_sup.2 ⟨_, Submodule.subset_span (h1 y hy).2, _, h2, sub_add_cancel _ _⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨a | a, rfl⟩
      exacts [h01 (he a), htm a]
  have hidx := relIndex_split ((T' b).mulVecLin.restrictScalars (𝓞 E)) ((T b).mulVecLin.restrictScalars (𝓞 E))
    hTT h01 h0 h1 hs (S₀ := Submodule.span (𝓞 E) (Set.range e)) (S := Submodule.span (𝓞 E) (Set.range g))
    (Submodule.span_le.2 (Set.range_subset_iff.2 he)) (Submodule.span_le.2 (Set.range_subset_iff.2 hg))
  have hsp' : Submodule.span (𝓞 E) (Set.range (Sum.elim e t)) = Submodule.span (𝓞 E) (Set.range e) ⊔
      (Submodule.span (𝓞 E) (Set.range g)).map ((T b).mulVecLin.restrictScalars (𝓞 E)) := by
    rw [Set.Sum.elim_range, Submodule.span_union, Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨a1, a2⟩ := ht_index hm hP e heli (F b) (hfg b) he hesp.symm
  obtain ⟨b1, b2⟩ := ht_index hm hP (Sum.elim e t) hli (F (b + 1)) (hfg _)
    (by rintro (a | a); exacts [h01 (he a), htm a]) hsp
  have c1 := covStd_index hm (Λ b) (hΛ b) g hgli hgsp hg
  rw [hsp', hidx] at b1 b2
  have hcm : ∀ v, ‖((U v b)ᴴ * cm (φ v) (P v) t).det‖ ^ 2 =
      ‖((U v b)ᴴ * ((P v)⁻¹ * (T b).map (φ v))).det‖ ^ 2 * ‖((Matrix.of g)ᵀ.map (φ v)).det‖ ^ 2 := by
    intro v
    have : (Matrix.of t)ᵀ = T b * (Matrix.of g)ᵀ := rfl
    rw [cm, this, Matrix.map_mul, ← Matrix.mul_assoc (P v)⁻¹, ← Matrix.mul_assoc, Matrix.det_mul, norm_mul,
      mul_pow]
  simp only [fun v => gram_step (φ v) (P v) F (U v) (hU v) (hloc v) b e he hesp t htm, hcm,
    Finset.prod_mul_distrib] at b1
  rw [← a1] at b1
  have hp := (Formalism.HN.plLat E _ _ (Pi.basisFun E (Fin n)) X (unit_X hm hP) (F b) (hfg b)).2.2
  have a2' : ((Submodule.span (𝓞 E) (Set.range e)).toAddSubgroup.relIndex (F b).toAddSubgroup : ℝ) ≠ 0 := by
    exact_mod_cast a2
  have b2' : ((Submodule.span (𝓞 E) (Set.range g)).toAddSubgroup.relIndex (Λ b).toAddSubgroup : ℝ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero_iff.1 b2).2
  push_cast at b1
  rw [pieceHt, ← mul_div_assoc, eq_div_iff hp.ne']
  refine mul_right_cancel₀ (mul_ne_zero a2' b2') ?_
  rw [mul_assoc (Formalism.HermitianLatticesTheory.vInv E ^ _), b1]
  linear_combination (∏ v, ‖((U v b)ᴴ * ((P v)⁻¹ * (T b).map (φ v))).det‖ ^ 2) *
    Formalism.HN.ht (Pi.basisFun E (Fin n)) X (F b) *
    ((Submodule.span (𝓞 E) (Set.range e)).toAddSubgroup.relIndex (F b).toAddSubgroup : ℝ) * c1
end GlobalTheory.PieceCov
