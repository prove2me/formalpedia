-- Prove2me | solution 1 for GlobalTheory.UnitriSection.unitri_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:58.143799+00:00
-- url     : https://prove2.me/submissions/c01e1e75-86ca-4a93-977f-e31390b3cebf

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_64.hex_3d.Thm_GlobalTheory_UnitriSection_Pm_zero
import Theorems.hex_c5.hex_bf.Thm_GlobalTheory_UnitriSection_Pm_succ
import Theorems.hex_cf.hex_9b.Thm_GlobalTheory_UnitriSection_unitriangularEichlerPartialProduct_initialVectors
import Theorems.hex_71.hex_e5.Thm_GlobalTheory_UnitriSection_Pm_unitary
import Theorems.hex_72.hex_52.Thm_GlobalTheory_UnitriSection_JR_det_isUnit
import Theorems.hex_20.hex_0c.Thm_GlobalTheory_UnitriSection_lin_mkHA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
namespace GlobalTheory.UnitriSection
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → ∃ t : ({p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E) → HA (Fv F v) σ J, Continuous t ∧ (∀ x b, lin (Fv F v) σ J (t x) (ratV (F := F) (Fv F v) (F0 P b)) = ∑ a : Fin (r + 1), (if a = b then 1 else if h : a < b then x ⟨(a, b), h⟩ else 0 : Fv F v ⊗[F] E) • ratV (F := F) (Fv F v) (F0 P a)) := by
  intro F E _ _ _ _ _ σ hCM n J hJ v r P T hP
  have hσ : ∀ e, σ (σ e) = e := by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    intro e
    apply τ.injective
    rw [hCM.2.2.2, hCM.2.2.2, star_star]
  have : IsModuleTopology (Fv F v) (Fv F v ⊗[F] E) := ⟨rfl⟩
  have hr : IsTopologicalRing (Fv F v ⊗[F] E) := IsModuleTopology.isTopologicalRing (Fv F v) _
  have hs : Continuous (sigR (Fv F v) σ) := by
    let L := LinearMap.baseChange (Fv F v) (σ.toLinearMap)
    have hL : ∀ a, sigR (Fv F v) σ a = L a := by
      intro a
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [sigR, L]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hc : Continuous L := IsModuleTopology.continuous_of_linearMap L
    exact hc.congr fun a => (hL a).symm
  have hdet := JR_det_isUnit (Fv F v) σ J hJ
  have hy : ∀ b, Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
      yv (Fv F v) P x b := by
    intro b
    refine continuous_finset_sum _ fun a _ => ?_
    have hc : Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
        coef (Fv F v) x b a := by
      by_cases h : a < b
      · simp only [coef, dif_pos h]
        exact continuous_apply _
      · simp only [coef, dif_neg h]
        exact continuous_const
    exact hc.smul continuous_const
  have hMb : ∀ b, Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
      Mb (Fv F v) σ J P T x b := by
    intro b
    have hsy : Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
        (sigR (Fv F v) σ ∘ yv (Fv F v) P x b) :=
      continuous_pi fun i => hs.comp ((continuous_apply i).comp (hy b))
    have hrow : Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
        row (sigR (Fv F v) σ) (JR (F := F) (Fv F v) J) (yv (Fv F v) P x b) :=
      hsy.matrix_vecMul continuous_const
    have hrow2 : Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
        cc (E := E) (Fv F v) T b • row (sigR (Fv F v) σ) (JR (F := F) (Fv F v) J) (yv (Fv F v) P x b) -
          row (sigR (Fv F v) σ) (JR (F := F) (Fv F v) J) (wv (Fv F v) P T b) :=
      Continuous.sub (hrow.const_smul (cc (E := E) (Fv F v) T b)) (continuous_const (y := row (sigR (Fv F v) σ) (JR (F := F) (Fv F v) J) (wv (Fv F v) P T b)))
    have h1 : Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
        Matrix.vecMulVec (wv (Fv F v) P T b) (row (sigR (Fv F v) σ) (JR (F := F) (Fv F v) J) (yv (Fv F v) P x b)) :=
      continuous_const.matrix_vecMulVec hrow
    have h2 : Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
        Matrix.vecMulVec (yv (Fv F v) P x b) (cc (E := E) (Fv F v) T b • row (sigR (Fv F v) σ) (JR (F := F) (Fv F v) J) (yv (Fv F v) P x b) -
          row (sigR (Fv F v) σ) (JR (F := F) (Fv F v) J) (wv (Fv F v) P T b)) :=
      (hy b).matrix_vecMulVec hrow2
    exact (continuous_const.add h1).add h2
  have hPm : ∀ k, Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
      Pm (Fv F v) σ J P T x k := by
    intro k
    induction k with
    | zero => simp only [Pm_zero]; exact continuous_const
    | succ k ih =>
      simp only [Pm_succ]
      by_cases hk : k < r + 1
      · simp only [dif_pos hk]
        exact (hMb _).matrix_mul ih
      · simp only [dif_neg hk]
        exact continuous_const.matrix_mul ih
  refine ⟨fun x => mkHA hdet (Pm (Fv F v) σ J P T x (r + 1)) (Pm_unitary x hσ hJ hP (r + 1)), ?_, ?_⟩
  · have hinv : Continuous fun x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → Fv F v ⊗[F] E =>
        (JR (F := F) (Fv F v) J)⁻¹ * Formalism.UG.cT (sigR (Fv F v) σ) (Pm (Fv F v) σ J P T x (r + 1)) * JR (F := F) (Fv F v) J := by
      simp only [Formalism.UG.cT]
      exact (continuous_const.matrix_mul ((hPm _).matrix_map hs).matrix_transpose).matrix_mul
        continuous_const
    exact Continuous.subtype_mk (p := fun g => g ∈ HR (Fv F v) σ J)
      (Units.continuous_iff.2 ⟨hPm (r + 1), hinv⟩) _
  · intro x b
    rw [lin_mkHA, unitriangularEichlerPartialProduct_initialVectors x hσ hJ hP, if_pos b.isLt]
    have hco : ∀ a : Fin (r + 1), (if a = b then 1 else if h : a < b then x ⟨(a, b), h⟩ else 0 :
        Fv F v ⊗[F] E) = (if a = b then 1 else 0) + coef (Fv F v) x b a := by
      intro a
      by_cases hab : a = b
      · subst hab; simp [coef]
      · simp [hab, coef]
    simp only [hco, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
end GlobalTheory.UnitriSection
