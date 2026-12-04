-- Prove2me | solution 1 for GlobalTheory.HolChartLift.exists_hol_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:58.835485+00:00
-- url     : https://prove2.me/submissions/6a2b7a0c-2549-4427-a8e4-bb409bb000a9

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_00.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_IsStrictDom
import Definitions.hex_7b.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfC
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodEqTriangularOrthonormal
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_c2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsHolomorphicPeriodsAdapted
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Theorems.hex_c5.hex_4d.Thm_GlobalTheory_HolChartLift_exists_hol_chart
import Theorems.hex_09.hex_e4.Thm_GlobalTheory_HolChartLift_exists_frames_of_holPeriods
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_b9.hex_10.Thm_GlobalTheory_AdaptedPeriods_exists_holPeriods_adapted
import Theorems.hex_58.hex_56.Thm_GlobalTheory_FrameNorm_frBor_of_triangular_period
import Theorems.hex_50.hex_39.Thm_GlobalTheory_FrameSign_im_neg_of_isPeriod
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_db.hex_d9.Thm_GlobalTheory_TorsionHolomorphic_differentiableOn_matrix_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d2.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_mem_dom_iff
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up
namespace GlobalTheory.HolChartLift
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → ∀ (A : Type) [CommRing A] [Algebra c.F A] (yA : FrPt Xo c A) (m : ℕ) (B : Set (Fin m → ℂ)) (φ : (Fin m → ℂ) → (A →ₐ[c.F] CAt σ)) (y : (Fin m → ℂ) → FrPt Xo c (CAt σ)), IsOpen B → (∀ a, DifferentiableOn ℂ (fun b => toC (φ b a)) B) → (∀ b ∈ B, FrMap (φ b) yA (y b)) → ∀ b₀ ∈ B, ∀ (k : U.Comp) (x₀ : (U.X k).dom) (t₀ : Ix Dw → (CAt σ)ˣ), FrBor t₀ (U.un k x₀) (y b₀) → ∃ (B₁ : Set (Fin m → ℂ)) (z : (Fin m → ℂ) → V (nd (U.X k))), IsOpen B₁ ∧ b₀ ∈ B₁ ∧ B₁ ⊆ B ∧ DifferentiableOn ℂ z B₁ ∧ z b₀ = 0 ∧ ∀ b ∈ B₁, ∃ (hb : cpt (U.X k) x₀.1 (z b) ∈ (U.X k).dom) (t : Ix Dw → (CAt σ)ˣ), FrBor t (U.un k ⟨_, hb⟩) (y b) := by
  intro E _ _ _ H Dw l Xo c σ r U hσ hU A _ _ yA m B φ y hB hφ hy b₀ hb₀ k x₀ t₀ ht₀
  obtain ⟨hr, hty, -, hfib, -, g, e, F, ik, ψ, hef, hun⟩ := hU
  obtain ⟨-, hmul, hinv, -⟩ := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c (CAt σ)
  have hmove : ∀ (x x' : (U.X k).dom), ∀ γ ∈ (U.X k).Γ, ∀ β ∈ Bor (U.X k).Ψ r, x'.1 = rmul (lact γ x.1) β →
      ∃ t, FrBor t (U.un k x) (U.un k x') := fun x x' γ hγ β hβ h =>
    (hfib k k x x').2 ⟨γ, hγ, β, hβ, by rw [h]⟩
  obtain ⟨B₁, k', P, hB₁, hb₁, hs₁, hP, hyP⟩ :=
    GlobalTheory.AdaptedPeriods.exists_holPeriods_adapted E H Dw l Xo c σ g e F A yA m B φ y hB hφ hy b₀ hb₀
  obtain ⟨P₁, hP₁, hP₁', hx₁, -⟩ := hun k x₀
  obtain rfl : ik k = k' := F.disj _ _ _ _ hP₁' (hP.1 b₀ hb₁) (hx₁.symm.trans (ht₀.1.symm.trans (hyP b₀ hb₁).1))
  obtain ⟨B₂, x', hB₂, hb₂, hs₂, hx'd, hx'⟩ := GlobalTheory.HolChartLift.exists_frames_of_holPeriods c σ e _ (U.X k) (ψ k) hσ
    (F.sig _).1 (F.sig _).2 hr (hty k).1 (hty k).2 (hef k)
    (GlobalTheory.FrameSign.im_neg_of_isPeriod E H Dw l c σ g e _ r (U.X k) (ψ k) hσ hr (hty k).1 (hty k).2 (hef k)
      x₀.1 x₀.2 P₁ hP₁ hP₁') hB₁ P hP hb₁
  have key : ∀ b ∈ B₂, ∃ (h : x' b ∈ (U.X k).dom) (t : Ix Dw → (CAt σ)ˣ), FrBor t (U.un k ⟨_, h⟩) (y b) := by
    intro b hb
    obtain ⟨x, hx, hper, β, hβ, hxβ⟩ := hx' b hb
    have hd : x' b ∈ (U.X k).dom := hxβ ▸ OrthogonalFrameDomain.rmul_mem_dom _ hx hβ
    obtain ⟨P₀, hP₀, hP₀', hux, hud, -⟩ := hun k ⟨x, hx⟩
    have hPS : ∀ a, P₀ a = Matrix.mulVec 1 (P b a) := fun a => by
      rw [Matrix.one_mulVec]
      exact funext fun j => (hP₀ a j).trans (hper a j).symm
    obtain ⟨t, ht, -⟩ := GlobalTheory.FrameNorm.frBor_of_triangular_period E H Dw l Xo c σ g e F _ (P b) P₀ 1 (y b)
      (U.un k ⟨x, hx⟩) (hP.1 b (hs₂ hb)) hP₀' hPS
      (fun j j' h => by
        obtain rfl : j = j' := by
          by_contra hne
          exact h (Matrix.one_apply_ne hne)
        exact ⟨rfl, le_rfl⟩)
      (hyP b (hs₂ hb)).1 hux (hyP b (hs₂ hb)).2 hud
    obtain ⟨t', ht'⟩ := hmove ⟨x, hx⟩ ⟨_, hd⟩ 1 (one_mem _) β hβ (by rw [PairUnfoldPf.lact_one]; exact hxβ)
    exact ⟨hd, _, hmul _ _ _ _ _ (hinv _ _ _ ht') ht⟩
  obtain ⟨hd₀, t₁, ht₁⟩ := key b₀ hb₂
  obtain ⟨γ, hγ, β, hβ, hx₀⟩ := (hfib k k ⟨_, hd₀⟩ x₀).1 ⟨_, hmul _ _ _ _ _ ht₁ (hinv _ _ _ ht₀)⟩
  have hx₀' : x₀.1 = rmul (lact γ (x' b₀)) β := eq_of_heq (Sigma.mk.inj hx₀).2
  have hdom : ∀ b ∈ B₂, rmul (lact γ (x' b)) β ∈ (U.X k).dom := fun b hb =>
    OrthogonalFrameDomain.rmul_mem_dom _ ((PairUnfoldPf.lact_mem_dom_iff _ hγ _).2 (key b hb).1) hβ
  have hdiff : DifferentiableOn ℂ (fun b => rmul (lact γ (x' b)) β) B₂ := by
    refine differentiableOn_pi.2 fun τ => differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun j => ?_
    exact GlobalTheory.TorsionHolomorphic.differentiableOn_matrix_mul
      (fun b => (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat (x' b) τ) (fun _ => mat β τ) B₂
      (GlobalTheory.TorsionHolomorphic.differentiableOn_matrix_mul _ (fun b => mat (x' b) τ) B₂
        (fun _ _ => differentiableOn_const _)
        fun p q => differentiableOn_pi.1 (differentiableOn_pi.1 (differentiableOn_pi.1 hx'd τ) p) q)
      (fun _ _ => differentiableOn_const _) a j
  obtain ⟨B₃, z, hB₃, hb₃, hs₃, hz, hz₀, hzc⟩ := GlobalTheory.HolChartLift.exists_hol_chart (U.X k) hB₂ _ hdom hdiff hb₂
  rw [← hx₀'] at hzc
  refine ⟨B₃, z, hB₃, hb₃, fun b hb => hs₁ (hs₂ (hs₃ hb)), hz, hz₀, fun b hb => ?_⟩
  obtain ⟨hc, β', hβ', hsplit⟩ := hzc b hb
  obtain ⟨hd, t, ht⟩ := key b (hs₃ hb)
  obtain ⟨s, hs⟩ := hmove ⟨_, hd⟩ ⟨_, hdom b (hs₃ hb)⟩ γ hγ β hβ rfl
  obtain ⟨s', hs'⟩ := hmove ⟨_, hc⟩ ⟨_, hdom b (hs₃ hb)⟩ 1 (one_mem _) β' hβ'
    (by rw [PairUnfoldPf.lact_one]; exact hsplit)
  exact ⟨hc, _, hmul _ _ _ _ _ (hmul _ _ _ _ _ hs' (hinv _ _ _ hs)) ht⟩
end GlobalTheory.HolChartLift
