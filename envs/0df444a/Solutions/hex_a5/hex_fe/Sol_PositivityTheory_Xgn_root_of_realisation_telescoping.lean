-- Prove2me | solution 1 for PositivityTheory.Xgn.root_of_realisation_telescoping
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:17:09.952865+00:00
-- url     : https://prove2.me/submissions/dd110550-0e99-4e3d-8f3b-546db46174bf

import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_4a.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RootOfRealisationTelescoping
import Theorems.hex_30.hex_85.Thm_PositivityTheory_Xgn_RealisationRoots_h_inv_of_deg
import Theorems.hex_83.hex_81.Thm_PositivityTheory_Xgn_RealisationRoots_smooth_log
import Theorems.hex_a5.hex_77.Thm_PositivityTheory_Xgn_RealisationRoots_tendsto_words
import Theorems.hex_66.hex_6f.Thm_PositivityTheory_Xgn_RealisationRoots_tendsto_congr_pts
import Theorems.hex_c8.hex_96.Thm_PositivityTheory_Xgn_RealisationRoots_telescope
import Theorems.hex_35.hex_47.Thm_PositivityTheory_Xgn_RealisationRoots_telescope_add
import Theorems.hex_82.hex_8e.Thm_PositivityTheory_Xgn_RealisationRoots_mono_roots
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_resExists
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_11.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_a
import Theorems.hex_e9.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_h
import Theorems.hex_e1.hex_d0.Thm_PositivityTheory_Xgn_points_integral_small_limit
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_inv
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory.Xgn.RealisationRoots
namespace PositivityTheory.Xgn
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.PB.Inputs → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (M : GlobalTheory.CompanionTheory.Ar.Top.RootModel Ψ N) (S : GlobalTheory.CompanionTheory.Ar.PB.AnSys (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N) (Option (Ψ × Fin N))) (Re : GlobalTheory.CompanionTheory.Ar.PB.Realis S M.P) (τ : Ψ) (i₀ : Fin N) (F : Type) [Field F] [NumberField F] (φ : F →+* M.Ω) (A : HermLine M.ι) (Sf : FlatHerm M.y φ A), OverInt M.y φ → IsSmoothHerm A → (i₀ : ℕ) + 1 = N → 0 < S.t₀ → A.a = ∑ i, M.xdeg (τ, i) → (∀ (σ : Ψ) (i : Fin N), M.xdeg (σ, i) + (Re.ref (some (σ, i))).a = if h : 0 < (i : ℕ) then (Re.ref (some (σ, ⟨i - 1, by omega⟩))).a else 0) → (∀ t, 0 < t → t ≤ S.t₀ → ∀ (σ : Ψ) (i : Fin N), ∀ z ∈ mcPts M.P, (M.x t (σ, i)).h z * (Re.line (some (σ, i)) t).h z = if h : 0 < (i : ℕ) then (Re.line (some (σ, ⟨i - 1, by omega⟩)) t).h z else 1) → (∀ x, Re.π x ∈ S.open' → -Real.log (A.h (Re.R.lift x x)) = Real.log ((Re.ref (some (τ, i₀))).h (Re.R.lift x x)) + S.ph (some (τ, i₀)) (Re.π x)) → ∃ R : RootFlat M τ, R.ht = Sf.ht := by
  intro hI Ψ _ _ N M S Re τ i₀ F _ _ φ A Sf hO hA hi ht₀ hdeg hxd hxh hph
  let T : ℝ → HermLine M.ι := fun t => GlobalTheory.CompanionTheory.Ar.PB.combLine (fun i : Fin N => M.x t (τ, i)) fun _ => 1
  have hTh : ∀ t z, (T t).h z = ∏ i, (M.x t (τ, i)).h z := fun t z => by
    simp only [T, GlobalTheory.CompanionTheory.Ar.PB.combLine_h, zpow_one]
  have hTs : ∀ t, IsSmoothHerm (T t) := fun t => by
    unfold IsSmoothHerm
    rw [show (T t).h = fun z => ∏ i, (M.x t (τ, i)).h z from funext (hTh t)]
    exact contDiffOn_prod fun i _ => M.x_smooth t (τ, i)
  have hTa : ∀ t, (T t).a = A.a := fun t => by
    funext k
    simp only [T, GlobalTheory.CompanionTheory.Ar.PB.combLine_a, one_mul, hdeg, Finset.sum_apply, M.x_deg]
  let G : ℝ → HermLine M.ι := fun t => A.tensor (T t).inv
  have hGh : ∀ t z, (G t).h z = A.h z * ((T t).h z)⁻¹ := fun t z => rfl
  have hGs : ∀ t, IsSmoothHerm (G t) := fun t => isSmoothHerm_tensor hA (isSmoothHerm_inv (hTs t))
  have hG0 : ∀ t, (G t).a = 0 := fun t => by
    change A.a + -(T t).a = 0
    rw [hTa, add_neg_cancel]
  have hinv : A.inv.a = (Re.ref (some (τ, i₀))).a := by
    have := telescope_add (fun i => M.xdeg (τ, i)) (fun i => (Re.ref (some (τ, i))).a) (hxd τ) i₀ hi
    change -A.a = _
    rw [hdeg]
    exact neg_eq_of_add_eq_zero_right this
  have hw : ∀ w : Fin (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N) → Option (Ψ × Fin N),
      Tendsto (fun t => ptsIntegral M.P (pot fun j => Re.line (w j) t)
      (fun z => Real.log ((G t).h z))) (𝓝[>] 0) (𝓝 0) := by
    intro w
    refine tendsto_congr_pts M.P ht₀ _ (fun t h0 h1 z hz => ?_)
      (PositivityTheory.Xgn.points_integral_small_limit hI M.K M.ι _ _ S M.P Re (some (τ, i₀)) A.inv w (isSmoothHerm_inv hA) hinv fun x hx => by
        rw [← hph x hx]
        exact Real.log_inv _)
    have h2 := telescope (fun i => (M.x t (τ, i)).h z) (fun i => (Re.line (some (τ, i)) t).h z)
      (fun i => hxh t h0 h1 τ i z hz) i₀ hi
    rw [← hTh] at h2
    rw [hGh, inv_eq_of_mul_eq_one_right h2,
      Real.log_mul (A.pos z hz.1).ne' ((Re.line (some (τ, i₀)) t).pos z hz.1).ne']
    change _ = -(Real.log (A.h z)⁻¹ - _)
    rw [Real.log_inv]
    ring
  refine ⟨{ F := F, φ := φ, overInt := hO, A := A, A_smooth := hA, S := Sf, deg := hdeg.symm
            v := fun t z => Real.log ((G t).h z)
            v_inv := fun t c z hc => by rw [h_inv_of_deg (hG0 t) c z hc]
            v_smooth := fun t => smooth_log (hGs t)
            prod := fun t _ z hz => ?_
            small := fun m hm => ?_ }, rfl⟩
  · rw [Real.exp_neg, Real.exp_log ((G t).pos z hz.1), hGh, ← hTh, mul_inv, inv_inv,
      mul_inv_cancel_left₀ (A.pos z hz.1).ne']
  · refine tendsto_words hI.resExists Re.R Re.arith ht₀ Re.line M.x G Re.line_smooth M.x_smooth hGs hG0
      (fun r => ⟨some r, ?_⟩) hw Finset.univ _ (fun j _ => mono_roots M m _ hm j)
      fun j hj => (hj (Finset.mem_univ j)).elim
    by_cases h : 0 < (r.2 : ℕ)
    · exact Or.inl ⟨_, fun t h0 h1 z hz => by
        have := hxh t h0 h1 r.1 r.2 z hz
        rwa [dif_pos h] at this⟩
    · exact Or.inr fun t h0 h1 z hz => by
        have := hxh t h0 h1 r.1 r.2 z hz
        rwa [dif_neg h] at this
end PositivityTheory.Xgn
