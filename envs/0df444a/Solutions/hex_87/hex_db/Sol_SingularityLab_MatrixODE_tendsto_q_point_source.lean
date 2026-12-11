-- Prove2me | solution 1 for SingularityLab.MatrixODE.tendsto_q_point_source
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:46:04.915895+00:00
-- url     : https://prove2.me/submissions/6ed183ef-04a8-4464-ad23-53a39c454e46

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}



variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}













variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}



private theorem HasVDerivAt.continuousAt (hV : HasVDerivAt V V' t) : ContinuousAt V t :=
  continuousAt_pi.2 fun i => (hV i).continuousAt

private theorem HasMDerivAt.continuousAt' {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' : Matrix (Fin d) (Fin d) ℝ} (hA : HasMDerivAt A A' t) : ContinuousAt A t :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hA i j).continuousAt







section Regular

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}





end Regular

/-- Continuity of the matrix inverse at an invertible matrix. -/
private theorem continuousAt_matrix_inv {M₀ : Matrix (Fin d) (Fin d) ℝ} (h : M₀.det ≠ 0) :
    ContinuousAt (fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹) M₀ := by
  have e : (fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact ((continuous_id.matrix_det.continuousAt).inv₀ h).smul
    continuous_id.matrix_adjugate.continuousAt

section PointSource

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}

/-- `⟨B V, V⟩ → 0` at a point source (`A(a) = 0`, `A'(a) = I`) for a test field with `V(a) = 0`. -/
private theorem __p2m_sourceProof_b834d7e281178c98 (hab : a < b) (hsub : Icc a b ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hAa : A a = 0) (hPa : P a = 1) (hdet : ∀ t ∈ Ioc a b, (A t).det ≠ 0)
    (hV : ∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) (hVa : V a = 0) :
    Tendsto (fun t => (expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ V t) (𝓝[>] a) (𝓝 0) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  -- the rescaled tensor `(t-a)⁻¹ A(t) → I` and `(t-a)⁻¹ V(t) → V'(a)`
  have hM : Tendsto (fun t => (t - a)⁻¹ • A t) (𝓝[>] a) (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := (hasDerivAt_iff_tendsto_slope.1 (hA a (hsub ha) i j)).mono_left
      (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
    rw [hPa] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp [slope_def_field, hAa, div_eq_inv_mul]
  have hu : Tendsto (fun t => (t - a)⁻¹ • V t) (𝓝[>] a) (𝓝 (V' a)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := (hasDerivAt_iff_tendsto_slope.1 (hV a ha i)).mono_left
      (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp [slope_def_field, hVa, div_eq_inv_mul]
  have hMinv : Tendsto (fun t => ((t - a)⁻¹ • A t)⁻¹) (𝓝[>] a) (𝓝 1) := by
    have := (continuousAt_matrix_inv (M₀ := (1 : Matrix (Fin d) (Fin d) ℝ)) (by simp)).tendsto.comp hM
    rw [inv_one] at this
    exact this
  have hPc : Tendsto P (𝓝[>] a) (𝓝 (P a)) :=
    ((hP a (hsub ha)).continuousAt').tendsto.mono_left nhdsWithin_le_nhds
  have hVc : Tendsto V (𝓝[>] a) (𝓝 0) := by
    rw [← hVa]; exact (hV a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun t => ((t - a)⁻¹ • A t)⁻¹ *ᵥ ((t - a)⁻¹ • V t)) (𝓝[>] a)
      (𝓝 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ V' a)) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hMinv.prodMk_nhds hu)
  have hBV : Tendsto (fun t => P t *ᵥ (((t - a)⁻¹ • A t)⁻¹ *ᵥ ((t - a)⁻¹ • V t))) (𝓝[>] a)
      (𝓝 (P a *ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ V' a))) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hPc.prodMk_nhds hw)
  have hq : Tendsto (fun t => (P t *ᵥ (((t - a)⁻¹ • A t)⁻¹ *ᵥ ((t - a)⁻¹ • V t))) ⬝ᵥ V t)
      (𝓝[>] a) (𝓝 ((P a *ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ V' a)) ⬝ᵥ 0)) :=
    ((continuous_fst.dotProduct continuous_snd).tendsto _).comp (hBV.prodMk_nhds hVc)
  rw [dotProduct_zero] at hq
  refine hq.congr' ?_
  have hev : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := Ioo_mem_nhdsGT hab
  filter_upwards [hev] with t ht
  have hta : t - a ≠ 0 := sub_ne_zero.2 (ne_of_gt ht.1)
  have hdt : (A t).det ≠ 0 := hdet t ⟨ht.1, ht.2.le⟩
  let _ : Invertible (t - a)⁻¹ := invertibleOfNonzero (inv_ne_zero hta)
  have hvec : ((t - a)⁻¹ • A t)⁻¹ *ᵥ ((t - a)⁻¹ • V t) = (A t)⁻¹ *ᵥ V t := by
    rw [Matrix.inv_smul _ _ (isUnit_iff_ne_zero.2 hdt), invOf_eq_inv, inv_inv, Matrix.smul_mulVec,
      Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hta, one_smul]
  rw [hvec, expTensor, ← Matrix.mulVec_mulVec]





end PointSource

end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_b834d7e281178c98) := @SingularityLab.MatrixODE.__p2m_sourceProof_b834d7e281178c98
