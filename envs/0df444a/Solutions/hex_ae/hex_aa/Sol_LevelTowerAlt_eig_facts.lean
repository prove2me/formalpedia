-- Prove2me | solution 1 for LevelTowerAlt.eig_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:37:22.700402+00:00
-- url     : https://prove2.me/submissions/ba0e0582-8c1c-4fc8-83b0-d091274febd3

import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
import Definitions.hex_fb.hex_80.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
import Theorems.hex_d8.hex_12.Thm_LevelTowerAlt_mem_eigSp_iff
import Theorems.hex_6d.hex_2c.Thm_LevelTowerAlt_intLift_apply
import Theorems.hex_e2.hex_be.Thm_LevelTowerAlt_exists_smul_mem_of_eig
import Theorems.hex_e6.hex_49.Thm_LevelTowerAlt_orthAt_saturation
import Theorems.hex_98.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LinPt_img_eq
import Theorems.hex_2c.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LinPt_saturation_iSup_img
import Theorems.hex_a5.hex_58.Thm_GlobalTheory_T_normalized_degree_orthogonal_sum
import Theorems.hex_fe.hex_32.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_degree_le_of_le_of_rank_eq_88525c8fefc7
import Theorems.hex_6b.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_saturation_eac016b7948a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights TensorProduct
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Fintype Ψ] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V) (ρM : 𝓞 E →+* Module.End (𝓞 L) A.Bq.carrier)
namespace LevelTowerAlt
theorem _root_.solution (hcard : 2 * Fintype.card Ψ = Module.finrank ℚ E)
    (hρ : ∀ (a : 𝓞 E) (x : A.Λ), A.f ⟨A.ρ a x, A.stable a x x.2⟩ = ρM a (A.f x)) :
    (∀ s, A.Bq.rank (eigSp ρM (intLift (A.σ s))) = A.Bq.rank (A.img s)) ∧
    (∀ s, A.Bq.normDegree (A.img s) ≤ A.Bq.normDegree (eigSp ρM (intLift (A.σ s)))) ∧
    ∑ s, A.Bq.normDegree (eigSp ρM (intLift (A.σ s))) ≤ A.Bq.normDegree ⊤ := by
  classical
  have h1 : ∀ s, A.img s ≤ eigSp ρM (intLift (A.σ s)) := by
    rintro s _ ⟨x, hx, rfl⟩
    have hx' : (x : V) ∈ eigSp A.ρ (A.σ s) := (Submodule.mem_inf.1 hx).2
    refine (mem_eigSp_iff _ _ _).2 fun a => ?_
    rw [← hρ, ← map_smul]
    congr 1
    refine Subtype.ext ?_
    change A.ρ a x = intLift (A.σ s) a • (x : V)
    rw [(mem_eigSp_iff _ _ _).1 hx' a, ← algebraMap_smul L (intLift (A.σ s) a), intLift_apply]
  have h2 : ∀ s, ∀ y ∈ eigSp ρM (intLift (A.σ s)), ∃ a : 𝓞 L, a ≠ 0 ∧ a • y ∈ A.img s := by
    intro s y hy
    have h3 : y ∈ CanonicalFiltration.saturation A.Bq (⨆ t, A.img t) := by
      rw [A.saturation_iSup_img hcard]
      exact Submodule.mem_top
    obtain ⟨c, hc, h3⟩ := h3
    have hle : (⨆ t, A.img t) ≤ A.img s ⊔ ⨆ t ∈ Finset.univ.erase s, eigSp ρM (intLift (A.σ t)) := by
      refine iSup_le fun t z hz => ?_
      by_cases hts : t = s
      · subst hts
        exact Submodule.mem_sup_left hz
      · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem t
          (Submodule.mem_iSup_of_mem (Finset.mem_erase.2 ⟨hts, Finset.mem_univ t⟩) (h1 t hz)))
    obtain ⟨d, hd, h4⟩ := exists_smul_mem_of_eig ρM (fun t => intLift (A.σ t)) s (A.img s) (h1 s) (Finset.univ.erase s)
      (fun t ht h => (Finset.mem_erase.1 ht).1 (A.σ_bij.1 (RingHom.ext fun a => by
        rw [← intLift_apply, ← intLift_apply (A.σ s)]
        exact congrArg _ (DFunLike.congr_fun h a)))) _ (Submodule.smul_mem _ c hy) (hle h3)
    exact ⟨d * c, mul_ne_zero hd hc, by rwa [mul_smul]⟩
  have mono : ∀ {X Y : Submodule (𝓞 L) A.Bq.carrier}, X ≤ Y → A.Bq.rank X ≤ A.Bq.rank Y := fun h =>
    Submodule.finrank_mono h
  have h5 : ∀ s, A.Bq.rank (eigSp ρM (intLift (A.σ s))) = A.Bq.rank (A.img s) := fun s =>
    le_antisymm ((mono (Y := CanonicalFiltration.saturation A.Bq (A.img s)) fun y hy => h2 s y hy).trans
      (CanonicalFiltration.rank_saturation A.Bq _).le) (mono (h1 s))
  refine ⟨h5, fun s => div_le_div_of_nonneg_right
    (CanonicalFiltration.degree_le_of_le_of_rank_eq A.Bq (h1 s) (h5 s).symm) (Nat.cast_nonneg _), ?_⟩
  have hI := GlobalTheory.T.normalized_degree_orthogonal_sum L A.Bq (Ψ ⊕ Ψ) (fun s => eigSp ρM (intLift (A.σ s))) fun s s' h =>
    orthAt_saturation A.Bq (F := A.img s) (F' := A.img s') (by
      rw [A.img_eq, A.img_eq]
      exact A.orth s s' h) (h2 s) (h2 s')
  have hr : A.Bq.rank (⨆ s, eigSp ρM (intLift (A.σ s))) = A.Bq.rank ⊤ := by
    refine le_antisymm (mono le_top) ?_
    have := CanonicalFiltration.rank_saturation A.Bq (⨆ s, A.img s)
    rw [A.saturation_iSup_img hcard] at this
    rw [this]
    exact mono (iSup_mono h1)
  rw [← hI.1]
  exact div_le_div_of_nonneg_right (CanonicalFiltration.degree_le_of_le_of_rank_eq A.Bq le_top hr) (Nat.cast_nonneg _)
end LevelTowerAlt
