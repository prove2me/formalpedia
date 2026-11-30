-- Prove2me | solution 1 for GlobalTheory.TorsionForm.HeatConj.isHeatKernel_kerConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:07:39.627549+00:00
-- url     : https://prove2.me/submissions/f3fc06b2-bb86-4bf6-8056-bd35a52f0971

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_69.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransformStatement
import Definitions.hex_8f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureReframedMetricEqStatement
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEqStatement
import Definitions.hex_d4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChange
import Theorems.hex_db.hex_52.Thm_GlobalTheory_TorsionForm_HeatConj_contDiff_vecMul
import Theorems.hex_c4.hex_6e.Thm_GlobalTheory_TorsionForm_HeatConj_vecMul_inv_vecMul
import Theorems.hex_c6.hex_15.Thm_GlobalTheory_TorsionForm_HeatConj_vecMul_vecMul_inv
import Theorems.hex_f3.hex_6c.Thm_GlobalTheory_T_curvature_reframed_metric_eq
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_T_integral_symplectic_preimage_eq
import Theorems.hex_9a.hex_72.Thm_GlobalTheory_T_period_map_moebius_denom_unit
import Theorems.hex_c2.hex_a8.Thm_GlobalTheory_T_period_vector_moebius_transform
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.HeatConj
namespace GlobalTheory.TorsionForm.HeatConj
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (M : Submodule ℤ (Fl g)) (γ : Sp g)
    (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (b : E) (u : ℝ) (D : Set (Fl g))
    (K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (n + n + g) →L[ℂ] Ext (n + n + g))
    (hτ : IsPeriodMap B τ) (hd : IsDatum B (fun b => moeb γ (τ b)) (latAct M γ) j h) (hb : b ∈ B)
    (hK : IsHeatKernel (fun b => moeb γ (τ b)) (latAct M γ) j h β b u D K) :
    IsHeatKernel τ M (fun l P => j (l ᵥ* (γ⁻¹).mat) (reframe τ γ P)) (fun P => h (reframe τ γ P)) β b u
      ((fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D) (kerConj n (den γ (τ b)) K) := by
  have hD : IsUnit (den γ (τ b)) := GlobalTheory.T.period_map_moebius_denom_unit B τ γ hd.1 b hb
  have hper : ∀ x, per (τ b) x ᵥ* (den γ (τ b))⁻¹ = per (moeb γ (τ b)) (x ᵥ* (γ⁻¹).mat) :=
    fun x => GlobalTheory.T.period_vector_moebius_transform γ (τ b) x hD
  have hmem : ∀ l ∈ M, l ᵥ* (γ⁻¹).mat ∈ latAct M γ := fun l hl => Submodule.mem_map.2 ⟨l, hl, rfl⟩
  have hsec : ∀ (t : ℝ), 0 < t → ∀ z' w,
      ContDiff ℝ ∞ (fun y => K t y z' w) := by
    intro t ht z' w
    have h1 : ContDiff ℝ ∞ (fun y : Fin g → ℂ => K t y z') := by
      rw [← contDiffOn_univ]
      refine hK.1.comp (f := fun y : Fin g → ℂ => (t, y, z'))
        (show ContDiff ℝ ∞ (fun y : Fin g → ℂ => (t, y, z')) by fun_prop).contDiffOn ?_
      intro y _
      exact ⟨ht, trivial⟩
    exact ((ContinuousLinearMap.apply ℂ (Ext (n + n + g)) w).restrictScalars ℝ).contDiff.comp h1
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    set T : (Ext (n + n + g) →L[ℂ] Ext (n + n + g)) →L[ℝ] (Ext (n + n + g) →L[ℂ] Ext (n + n + g)) :=
      ((ContinuousLinearMap.compL ℂ _ _ _ (frameMap n (den γ (τ b)))).comp
        ((ContinuousLinearMap.compL ℂ _ _ _).flip (frameMapInv n (den γ (τ b))))).restrictScalars ℝ
    have hmap : ContDiff ℝ ∞ (fun a : ℝ × (Fin g → ℂ) × (Fin g → ℂ) =>
        (a.1, a.2.1 ᵥ* (den γ (τ b))⁻¹, a.2.2 ᵥ* (den γ (τ b))⁻¹)) :=
      contDiff_fst.prodMk ((contDiff_vecMul _).comp (contDiff_fst.comp contDiff_snd) |>.prodMk
        ((contDiff_vecMul _).comp (contDiff_snd.comp contDiff_snd)))
    have h2 := hK.1.comp (s := Ioi (0:ℝ) ×ˢ univ) hmap.contDiffOn (fun a ha => ⟨ha.1, trivial⟩)
    exact T.contDiff.comp_contDiffOn h2
  ·
    intro t ht l hl z z'
    obtain ⟨k1, k2⟩ := hK.2.1 t ht _ (hmem l hl) (z ᵥ* (den γ (τ b))⁻¹) (z' ᵥ* (den γ (τ b))⁻¹)
    constructor
    · simp only [kerConj, reframe, add_vecMul, hper]
      rw [k1, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    · simp only [kerConj, reframe, add_vecMul, hper]
      rw [← k2]
      exact ContinuousLinearMap.ext fun w => by simp
  ·
    intro t ht z z' w
    have hdt := hK.2.2.1 t ht (z ᵥ* (den γ (τ b))⁻¹) (z' ᵥ* (den γ (τ b))⁻¹)
      (frameMapInv n (den γ (τ b)) w)
    have hc := GlobalTheory.T.curvature_reframed_metric_eq B τ γ h β b u _ hτ hd.1 hd.2.2.2.1 hd.2.2.2.2.1 hb
      (hsec t ht (z' ᵥ* (den γ (τ b))⁻¹) (frameMapInv n (den γ (τ b)) w)) z
    have e : (fun y => kerConj n (den γ (τ b)) K t y z' w) = fun y =>
        frameMap n (den γ (τ b)) (K t (y ᵥ* (den γ (τ b))⁻¹) (z' ᵥ* (den γ (τ b))⁻¹)
          (frameMapInv n (den γ (τ b)) w)) := rfl
    rw [e, hc]
    have := ((frameMap n (den γ (τ b))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hdt
    have e3 : (fun t' => kerConj n (den γ (τ b)) K t' z z' w) =
        (⇑((frameMap n (den γ (τ b))).restrictScalars ℝ)) ∘ (fun t' => K t' (z ᵥ* (den γ (τ b))⁻¹)
          (z' ᵥ* (den γ (τ b))⁻¹) (frameMapInv n (den γ (τ b)) w)) := rfl
    rw [e3]
    exact this.congr_deriv (map_neg _ _)
  ·
    intro f₂ hf₂
    set Φ := frameMap n (den γ (τ b)) with hΦ
    set Ψ := frameMapInv n (den γ (τ b)) with hΨ
    set f₁ : (Fin g → ℂ) → Ext (n + n + g) := fun y => Ψ (f₂ (y ᵥ* den γ (τ b))) with hf₁def
    have hf₁ : IsSec (fun b => moeb γ (τ b)) (latAct M γ) j b f₁ := by
      refine ⟨(Ψ.restrictScalars ℝ).contDiff.comp (hf₂.1.comp (contDiff_vecMul _)), ?_⟩
      intro l' hl' y
      obtain ⟨l, hl, hll⟩ := Submodule.mem_map.1 hl'
      have hl'' : l' = l ᵥ* (γ⁻¹).mat := hll.symm
      subst hl''
      have e : (y + per (moeb γ (τ b)) (l ᵥ* (γ⁻¹).mat)) ᵥ* den γ (τ b) =
          y ᵥ* den γ (τ b) + per (τ b) l := by
        rw [← hper, add_vecMul, vecMul_inv_vecMul _ hD]
      simp only [hf₁def, e]
      rw [hf₂.2 l hl, map_smul]
      simp [reframe, vecMul_vecMul_inv _ hD]
    have htend := hK.2.2.2 f₁ hf₁
    have hfun : (fun t z => ∫ x in (fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D,
        kerConj n (den γ (τ b)) K t z (per (τ b) x) (f₂ (per (τ b) x))) =
        fun t z => Φ (∫ x in D, K t (z ᵥ* (den γ (τ b))⁻¹) (per (moeb γ (τ b)) x)
          (f₁ (per (moeb γ (τ b)) x))) := by
      funext t z
      have hint : ∀ x, kerConj n (den γ (τ b)) K t z (per (τ b) x) (f₂ (per (τ b) x)) =
          frameEquiv n (den γ (τ b)) hD ((fun y => K t (z ᵥ* (den γ (τ b))⁻¹) (per (moeb γ (τ b)) y)
            (f₁ (per (moeb γ (τ b)) y))) (x ᵥ* (γ⁻¹).mat)) := by
        intro x
        have e2 : f₂ (per (τ b) x) = f₂ (per (moeb γ (τ b)) (x ᵥ* (γ⁻¹).mat) ᵥ* den γ (τ b)) := by
          rw [← hper, vecMul_inv_vecMul _ hD]
        simp only [kerConj, ContinuousLinearMap.comp_apply, hper, e2, hf₁def]
        rfl
      simp only [hint]
      have hch := GlobalTheory.T.integral_symplectic_preimage_eq (F := Ext (n + n + g)) γ D (fun y => K t (z ᵥ* (den γ (τ b))⁻¹)
        (per (moeb γ (τ b)) y) (f₁ (per (moeb γ (τ b)) y)))
      rw [ContinuousLinearEquiv.integral_comp_comm, hch]
      rfl
    rw [hfun]
    have h2 := htend.comp (fun z : Fin g → ℂ => z ᵥ* (den γ (τ b))⁻¹)
      (contDiff_vecMul _).continuous
    have h3 := Φ.uniformContinuous.comp_tendstoLocallyUniformly h2
    have e5 : Φ ∘ (f₁ ∘ fun z : Fin g → ℂ => z ᵥ* (den γ (τ b))⁻¹) = f₂ := by
      funext z
      simp [hf₁def, Function.comp, vecMul_inv_vecMul _ hD, hΦ, hΨ, frameMap_inv_apply n _ hD]
    rw [← e5]
    exact h3
end GlobalTheory.TorsionForm.HeatConj
