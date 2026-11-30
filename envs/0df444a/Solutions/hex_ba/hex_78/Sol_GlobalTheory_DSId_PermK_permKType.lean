-- Prove2me | solution 1 for GlobalTheory.DSId.PermK.permKType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:23:21.825463+00:00
-- url     : https://prove2.me/submissions/f75ef76c-ef97-41b1-9281-17487f108ba7

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_db.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupStructuresPermConjInvariantStatement
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
import Definitions.hex_7c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntIrrPerm
import Theorems.hex_5d.hex_a5.Thm_GlobalTheory_DSId_PermK_comp_symm
import Theorems.hex_8a.hex_ba.Thm_GlobalTheory_DSId_PermK_UJ_back
import Theorems.hex_64.hex_fa.Thm_GlobalTheory_DSId_PermK_mono_symm
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_DSId_PermK_rhoC_perm
import Theorems.hex_73.hex_36.Thm_GlobalTheory_DSId_PermK_vNormSq_perm
import Theorems.hex_85.hex_59.Thm_GlobalTheory_DSId_PermK_stable_perm
import Theorems.hex_ee.hex_4f.Thm_GlobalTheory_DSId_PermK_ktype_perm
import Theorems.hex_a2.hex_8a.Thm_GlobalTheory_DSId_PermK_sqIntIrr_perm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_77.hex_28.Thm_GlobalTheory_Dec_FormF_Eab_perm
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.DSId.PermK
open GlobalTheory.Dec.FormF
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private lemma eword_comp_perm_submatrix (ε : Fin n → Bool) (s : Equiv.Perm (Fin n)) (f : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (w : List (Fin n × Fin n)) :
    Formalism.REAL.Eword (ε ∘ s) w (fun x => f (x.submatrix s.symm s.symm)) =
      fun g => Formalism.REAL.Eword ε (w.map fun p => (s p.1, s p.2)) f (g.submatrix s.symm s.symm) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    funext g
    simp only [Formalism.REAL.Eword, List.map_cons]
    rw [ih]
    have h := GlobalTheory.Dec.FormF.Eab_perm (ε ∘ s) s.symm (s p.1) (s p.2)
      (Formalism.REAL.Eword ε (w.map fun p => (s p.1, s p.2)) f) g
    rw [PermK.comp_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h
private lemma gelf_comp_perm_submatrix (ε : Fin n → Bool) (s : Equiv.Perm (Fin n)) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (m : ℕ)
    (g : Matrix (Fin n) (Fin n) ℂ) :
    gelf (ε ∘ s) m (fun x => f (x.submatrix s.symm s.symm)) g = gelf ε m f (g.submatrix s.symm s.symm) := by
  unfold gelf
  simp only [eword_comp_perm_submatrix ε s f]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) s) _ _ (fun a => ?_)
  have hw : (cycWord a).map (fun p => (s p.1, s p.2)) = cycWord (Equiv.arrowCongr (Equiv.refl _) s a) := by
    simp [cycWord, List.map_ofFn, Function.comp_def, Equiv.arrowCongr_apply]
  rw [hw]
private lemma smoothOnG_comp_perm_submatrix {ε : Fin n → Bool} (s : Equiv.Perm (Fin n)) {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (h : Formalism.REAL.SmoothOnG ε f) : Formalism.REAL.SmoothOnG (ε ∘ s) (fun x => f (x.submatrix s.symm s.symm)) := by
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedSpace
  unfold Formalism.REAL.SmoothOnG at h ⊢
  intro g₀ hg₀
  obtain ⟨U, F, hU, hgU, hF, hfF⟩ := h _ (PermK.UJ_back s hg₀)
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.reindexLinearEquiv ℝ ℂ s s).toLinearMap
  have hL : ∀ x, L x = x.submatrix s.symm s.symm := fun x => rfl
  refine ⟨L ⁻¹' U, fun x => F (L x), hU.preimage L.continuous, ?_, ?_, ?_⟩
  · show L g₀ ∈ U
    rw [hL]
    exact hgU
  · exact hF.comp_continuousLinearMap L
  · intro x hx hxJ
    have hx' : x.submatrix s.symm s.symm ∈ U := by
      rw [← hL]
      exact hx
    beta_reduce
    rw [hL]
    exact hfF _ hx' (PermK.UJ_back s hxJ)
private lemma isZEigen_comp_perm_submatrix {ε : Fin n → Bool} (s : Equiv.Perm (Fin n)) {χ : Fin n → ℂ}
    {f : Matrix (Fin n) (Fin n) ℂ → ℂ} (h : IsZEigen ε χ f) :
    IsZEigen (ε ∘ s) χ (fun x => f (x.submatrix s.symm s.symm)) := by
  unfold IsZEigen at h ⊢
  refine ⟨smoothOnG_comp_perm_submatrix s h.1, fun m g hg => ?_⟩
  rw [gelf_comp_perm_submatrix ε s f m g]
  exact h.2 m _ (PermK.UJ_back s hg)
private lemma isKFin_comp_perm_submatrix_iff {ε : Fin n → Bool} (s : Equiv.Perm (Fin n)) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (v : H) : IsKFin (ε ∘ s) (fun g => σ (g.submatrix s.symm s.symm)) v ↔ IsKFin ε σ v := by
  unfold IsKFin
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, (PermK.stable_perm s σ S).1 h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, (PermK.stable_perm s σ S).2 h3⟩
private lemma hasInfChar_comp_perm {ε : Fin n → Bool} (s : Equiv.Perm (Fin n)) {χ : Fin n → ℂ}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : HasInfChar ε χ σ) :
    HasInfChar (ε ∘ s) χ (fun g => σ (g.submatrix s.symm s.symm)) := by
  unfold HasInfChar at h ⊢
  intro v w hv hw
  exact isZEigen_comp_perm_submatrix s (h v w ((isKFin_comp_perm_submatrix_iff s σ v).1 hv) ((isKFin_comp_perm_submatrix_iff s σ w).1 hw))
end GlobalTheory.DSId.PermK
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.DSId GlobalTheory.DSId.PermK
open GlobalTheory.Dec.FormF
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.DSId.PermK
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (s : Equiv.Perm (Fin n)) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), (∀ a b, a < b → ε (s a) = ε (s b) → s a < s b) → (∀ (μ : Fin n → ℝ) (S : Submodule ℂ H), IsKTypeOf ε σ μ S ↔ IsKTypeOf (ε ∘ s) (fun g => σ (g.submatrix s.symm s.symm)) (μ ∘ s) S) ∧ (∀ μ : Fin n → ℝ, vNormSq (ε ∘ s) (μ ∘ s) = vNormSq ε μ) ∧ rhoC (ε ∘ s) = rhoC ε ∘ s ∧ (IsSqIntIrr ε σ ↔ IsSqIntIrr (ε ∘ s) (fun g => σ (g.submatrix s.symm s.symm))) ∧ ∀ χ : Fin n → ℂ, (HasInfChar (ε ∘ s) χ (fun g => σ (g.submatrix s.symm s.symm)) ↔ HasInfChar ε χ σ) := by
  intro n ε s H _ _ σ hs
  have hs' := PermK.mono_symm hs
  refine ⟨fun μ S => ⟨PermK.ktype_perm hs, fun h => ?_⟩, fun μ => PermK.vNormSq_perm hs μ, PermK.rhoC_perm hs,
    ⟨PermK.sqIntIrr_perm s, fun h => ?_⟩, fun χ => ⟨fun h => ?_, hasInfChar_comp_perm s⟩⟩
  · have h2 := PermK.ktype_perm hs' h
    rw [PermK.comp_symm, PermK.comp_symm] at h2
    simpa only [Equiv.symm_symm, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h2
  · have h2 := PermK.sqIntIrr_perm s.symm h
    rw [PermK.comp_symm] at h2
    simpa only [Equiv.symm_symm, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h2
  · have h2 := hasInfChar_comp_perm s.symm h
    rw [PermK.comp_symm] at h2
    simpa only [Equiv.symm_symm, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h2
end GlobalTheory.DSId.PermK
