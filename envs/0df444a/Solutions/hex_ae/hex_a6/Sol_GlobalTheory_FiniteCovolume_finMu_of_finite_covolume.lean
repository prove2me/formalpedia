-- Prove2me | solution 1 for GlobalTheory.FiniteCovolume.finMu_of_finite_covolume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:52.272457+00:00
-- url     : https://prove2.me/submissions/36b0a525-84de-443e-a24c-a0dadc3b28b7

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuOfFiniteCovolume
import Theorems.hex_a2.hex_30.Thm_GlobalTheory_FiniteCovolume_measure_le_of_cover
import Theorems.hex_ea.hex_b0.Thm_GlobalTheory_FiniteCovolume_isUStab_inv
import Theorems.hex_31.hex_5f.Thm_GlobalTheory_FiniteCovolume_embGL_val
import Theorems.hex_83.hex_9b.Thm_GlobalTheory_FiniteCovolume_isUnitaryC_of_isUStab
import Theorems.hex_83.hex_ac.Thm_GlobalTheory_FiniteCovolume_measurableSet_cellOver
import Theorems.hex_4c.hex_8e.Thm_GlobalTheory_FiniteCovolume_rmul_mem_cellOver
import Theorems.hex_34.hex_d1.Thm_GlobalTheory_FiniteCovolume_cpt_mem_cellOver
import Theorems.hex_9a.hex_04.Thm_GlobalTheory_FiniteCovolume_eq_of_lact_mem_cellOver
import Theorems.hex_0a.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_fundSet_holds
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.FiniteCovolume
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem mat_lact' {K : Type} [Field K] {Ψ : Finset (K →+* ℂ)} {r : ℕ} (γ : GL (Fin r) K) (x : Frame Ψ r) (τ : Ψ) :
    mat (lact γ x) τ = (γ : Matrix (Fin r) (Fin r) K).map τ.1 * mat x τ := by rfl
private theorem frame_ext_of_mat_eq {K : Type} [Field K] {Ψ : Finset (K →+* ℂ)} {r : ℕ} {x y : Frame Ψ r}
    (h : ∀ τ, mat x τ = mat y τ) : x = y :=
  funext fun τ => h τ
private theorem isUStab_mul' {r : ℕ} {G : Matrix (Fin r) (Fin r) E}
    {Λ : Submodule (𝓞 E) (Fin r → E)} {γ γ' : GL (Fin r) E} (h1 : IsUStab G Λ γ)
    (h2 : IsUStab G Λ γ') : IsUStab G Λ (γ * γ') := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1.1, h2.1]
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    exact (h2.2 x).trans (h1.2 _)
end GlobalTheory.FiniteCovolume
end

set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FiniteCovolume
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.FiniteCovolume
theorem _root_.solution :
    (∀ (r : ℕ) (X : Data E r) (H : Subgroup (X.Ψ → GL (Fin r) ℂ)), (∀ g, g ∈ H ↔ X.IsUnitaryC fun τ => (g τ : Matrix (Fin r) (Fin r) ℂ)) → ∀ [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure], ∃ Ω : Set H, MeasurableSet Ω ∧ ν Ω < ⊤ ∧ ∀ g : H, ∃ γ : GL (Fin r) E, IsUStab X.Gm X.Λ γ ∧ ∃ w ∈ Ω, ∀ τ : X.Ψ, (((g : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * (((w : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) → ((∀ (r : ℕ) (X : Data E r), ∃ H : Subgroup (X.Ψ → GL (Fin r) ℂ), ∀ g, g ∈ H ↔ X.IsUnitaryC fun τ => (g τ : Matrix (Fin r) (Fin r) ℂ)) ∧ (∀ (r : ℕ) (X : Data E r) (H : Subgroup (X.Ψ → GL (Fin r) ℂ)), (∀ g, g ∈ H ↔ X.IsUnitaryC fun τ => (g τ : Matrix (Fin r) (Fin r) ℂ)) → LocallyCompactSpace H ∧ SecondCountableTopology H ∧ ∀ x0, IsOrth X x0 → (∀ g : H, IsOrth X (X.lmulC (fun τ => ((g : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x0)) ∧ ∃ ι : Frame X.Ψ r → H, ContinuousOn ι {x | IsOrth X x} ∧ (∀ x, IsOrth X x → X.lmulC (fun τ => ((ι x : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x0 = x) ∧ ∀ g : H, ι (X.lmulC (fun τ => ((g : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x0) = g)) → (∀ (r : ℕ) (X : Data E r) (H : Subgroup (X.Ψ → GL (Fin r) ℂ)), (∀ g, g ∈ H ↔ X.IsUnitaryC fun τ => (g τ : Matrix (Fin r) (Fin r) ℂ)) → ∀ [MeasurableSpace H] [BorelSpace H] (x0 : Frame X.Ψ r), IsOrth X x0 → ∃ ν : Measure H, ν.IsMulLeftInvariant ∧ IsFiniteMeasureOnCompacts ν ∧ ∀ φ : Frame X.Ψ r → ℝ≥0∞, Measurable φ → (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, φ (rmul x b) = φ x) → ∫⁻ g, φ (X.lmulC (fun τ => ((g : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x0) ∂ν = ∫⁻ z, φ (cpt X x0 z) ∂muF X x0) → (∀ (r : ℕ) (X : Data E r), PropDisc X) → (∀ (r : ℕ) (X : Data E r), FinMu X) := by
  intro hA hB hC hD r X
  classical
  obtain ⟨H, hH⟩ := hB.1 r X
  obtain ⟨hLC, hSC, -⟩ := hB.2 r X H hH
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hx0 : IsOrth X (x0F X) := fun τ => (X.signature τ).choose_spec.2
  have hfs : FundSetStatement (E := E) := fundSet_holds
  obtain ⟨FF, hFF⟩ := hfs r X (x0F X) hx0 (hD r X)

  obtain ⟨ν, hνinv, hνfin, hνint⟩ := hC r X H hH (x0F X) hx0
  have := hνinv
  have := hνfin
  refine ⟨x0F X, hx0, FF, hFF, ?_⟩
  have : LocallyCompactSpace H := hLC
  have : SecondCountableTopology H := hSC
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  have : Countable (Matrix (Fin r) (Fin r) E) := inferInstanceAs (Countable (Fin r → Fin r → E))
  have : Countable (GL (Fin r) E) := Units.val_injective.countable
  obtain ⟨Ω, hΩm, hΩfin, hΩcov⟩ := hA r X H hH (MeasureTheory.Measure.haar)
  have hcell : MeasurableSet (cellOver X (x0F X) FF) :=
    measurableSet_cellOver X hx0 hFF.1 hFF.2.1
  have hfc : Continuous fun g : H =>
      X.lmulC (fun τ => (((g : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ))
        (x0F X) := by
    refine continuous_pi fun τ => ?_
    show Continuous fun g : H =>
      (((g : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * mat (x0F X) τ
    exact (Units.continuous_val.comp ((continuous_apply τ).comp continuous_subtype_val)).matrix_mul
      continuous_const
  have hT : MeasurableSet ((fun g : H =>
      X.lmulC (fun τ => (((g : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ))
        (x0F X)) ⁻¹' cellOver X (x0F X) FF) := hfc.measurable hcell
  have hφ := hνint ((cellOver X (x0F X) FF).indicator 1) (measurable_one.indicator hcell)
    (fun x _ b hb => by simp only [Set.indicator_apply, rmul_mem_cellOver X hb, Pi.one_apply])
  clear hA hB hC hD hfs hνint
  have hR : ∫⁻ z, (cellOver X (x0F X) FF).indicator 1 (cpt X (x0F X) z) ∂muF X (x0F X) =
      muF X (x0F X) FF := by
    rw [← lintegral_indicator_one hFF.1]
    congr 1
    funext z
    simp only [Set.indicator_apply, cpt_mem_cellOver X hx0, Pi.one_apply]
  have hL : ∫⁻ g, (cellOver X (x0F X) FF).indicator 1 (X.lmulC (fun τ =>
      (((g : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) (x0F X)) ∂ν =
      ν ((fun g : H => X.lmulC (fun τ =>
        (((g : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) (x0F X)) ⁻¹'
          cellOver X (x0F X) FF) := by
    rw [← lintegral_indicator_one hT]
    congr 1

  let ρ : X.Γ → H := fun δ => ⟨embGL X.Ψ δ.1, (hH _).2 (isUnitaryC_of_isUStab X (X.Γ_stab _ δ.2))⟩
  have hρ : ∀ δ : X.Γ, ((ρ δ : H) : X.Ψ → GL (Fin r) ℂ) = embGL X.Ψ δ.1 := fun δ => rfl

  obtain ⟨S, hS⟩ := X.Γ_index
  let σ : GL (Fin r) E → H := fun s => if hs : IsUStab X.Gm X.Λ s⁻¹ then
    ⟨embGL X.Ψ s⁻¹, (hH _).2 (isUnitaryC_of_isUStab X hs)⟩ else 1
  have hνΩ : ν Ω < ⊤ := by
    rw [MeasureTheory.Measure.isMulLeftInvariant_eq_smul ν MeasureTheory.Measure.haar,
      MeasureTheory.Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hΩfin
  have hΩ'm : MeasurableSet (⋃ s ∈ S, (fun w => σ s * w) '' Ω) := by
    refine Finset.measurableSet_biUnion S fun s _ => ?_
    rw [Set.image_mul_left]
    exact measurable_const_mul _ hΩm
  have hcov : ∀ g : H, ∃ i : X.Γ, ∃ w ∈ ⋃ s ∈ S, (fun w => σ s * w) '' Ω, g = ρ i * w := by
    intro g
    obtain ⟨γ, hγ, w, hw, hgw⟩ := hΩcov g
    obtain ⟨s, hsS, hsΓ⟩ := hS γ⁻¹ (isUStab_inv hγ)
    have hδ : γ * s ∈ X.Γ := by
      have := X.Γ.inv_mem hsΓ
      rwa [mul_inv_rev, inv_inv, inv_inv] at this
    have hsu : IsUStab X.Gm X.Λ s⁻¹ := by
      have he : s⁻¹ = (γ * s)⁻¹ * γ := by group
      rw [he]
      exact isUStab_mul' (X.Γ_stab _ (X.Γ.inv_mem hδ)) hγ
    refine ⟨⟨γ * s, hδ⟩, σ s * w, Set.mem_iUnion₂.2 ⟨s, hsS, w, hw, rfl⟩, ?_⟩
    have hσ : ((σ s : H) : X.Ψ → GL (Fin r) ℂ) = embGL X.Ψ s⁻¹ := by
      simp only [σ, dif_pos hsu]
    apply Subtype.ext
    funext τ
    apply Units.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Pi.mul_apply, Pi.mul_apply, Units.val_mul, Units.val_mul, hσ,
      hρ, embGL_val, embGL_val, hgw τ, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Units.val_mul,
      mul_inv_cancel_right]
  have hfmul : ∀ (i : X.Γ) (w : H),
      X.lmulC (fun τ => ((((ρ i * w : H) : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) :
        Matrix (Fin r) (Fin r) ℂ)) (x0F X) =
      lact i.1 (X.lmulC (fun τ => (((w : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) :
        Matrix (Fin r) (Fin r) ℂ)) (x0F X)) := by
    intro i w
    refine frame_ext_of_mat_eq fun τ => ?_
    rw [mat_lact']
    show ((((ρ i * w : H) : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
        mat (x0F X) τ = (i.1 : Matrix (Fin r) (Fin r) E).map τ.1 *
        ((((w : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * mat (x0F X) τ)
    rw [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, hρ, embGL_val, Matrix.mul_assoc]
  have huniq : ∀ (w : H) (i j : X.Γ),
      ρ i * w ∈ (fun g : H => X.lmulC (fun τ =>
        (((g : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) (x0F X)) ⁻¹'
          cellOver X (x0F X) FF →
      ρ j * w ∈ (fun g : H => X.lmulC (fun τ =>
        (((g : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) (x0F X)) ⁻¹'
          cellOver X (x0F X) FF → i = j := by
    intro w i j hi hj
    rw [Set.mem_preimage, hfmul] at hi hj
    exact Subtype.ext (eq_of_lact_mem_cellOver X hFF i.2 j.2 hi hj)
  calc muF X (x0F X) FF
      = ∫⁻ z, (cellOver X (x0F X) FF).indicator 1 (cpt X (x0F X) z) ∂muF X (x0F X) := hR.symm
    _ = _ := hφ.symm
    _ = _ := hL
    _ ≤ ν (⋃ s ∈ S, (fun w => σ s * w) '' Ω) := measure_le_of_cover ν ρ hT hΩ'm hcov huniq
    _ ≤ ∑ s ∈ S, ν ((fun w => σ s * w) '' Ω) := measure_biUnion_finset_le S _
    _ = ∑ s ∈ S, ν Ω := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Set.image_mul_left, measure_preimage_mul]
    _ < ⊤ := ENNReal.sum_lt_top.2 fun s _ => hνΩ
end GlobalTheory.FiniteCovolume
