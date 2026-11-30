-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.CSnc.Loc.le_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:02:10.297166+00:00
-- url     : https://prove2.me/submissions/bccf4edd-ac42-4fa8-bf69-78f1baeb7c86

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
import Theorems.hex_61.hex_25.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_smooth_continuousAt
import Theorems.hex_59.hex_d4.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_theta_mul
import Theorems.hex_cd.hex_17.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_Loc_mem_iff
import Theorems.hex_97.hex_2b.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_Loc_theta
import Theorems.hex_4d.hex_46.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_le_of_isBigO
import Theorems.hex_99.hex_24.Thm_PositivityTheory_UnitarySelfGeneration_GMon_isBigO_coord
import Theorems.hex_ed.hex_2b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holoOn_of_compat
import Theorems.hex_83.hex_a4.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_compat
import Theorems.hex_fa.hex_83.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_tendsto_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ} {n : ℕ} {W : Fin n → Set X}
namespace PositivityTheory.UnitarySelfGeneration.CSnc
namespace Loc
theorem _root_.solution (hL : IsPotential A L) (hs : IsSection A L s) {x x' : X}
    {ψ ψ' : OpenPartialHomeomorph X (Fin e → ℂ)} {σ σ' : Fin n → Option (Fin e)} {mm mm' : Fin e → ℕ}
    (h : Loc A L s W x ψ σ mm) (h' : Loc A L s W x' ψ' σ' mm') {y : X} (hy : y ∈ ψ.source) (hy' : y ∈ ψ'.source)
    {k : Fin n} {i i' : Fin e} (hk : σ k = some i) (hk' : σ' k = some i') (hyW : y ∈ W k)
    (hg : ∀ k', k' ≠ k → y ∉ W k') : mm' i' ≤ mm i := by
  have hi : ψ y i = 0 := by
    obtain ⟨j, hj, h0⟩ := (h.mem_iff hy k).mp hyW
    rw [hk] at hj
    rwa [Option.some.inj hj]
  refine le_of_isBigO ψ hy hi ?_
  have h1 : s x =Θ[𝓝 y] s x' := by
    have e1 : (fun w => ‖s x w‖) =ᶠ[𝓝 y] fun w => Real.exp (L.φ x w - L.φ x' w) * ‖s x' w‖ := by
      filter_upwards [ψ.open_source.mem_nhds hy, ψ'.open_source.mem_nhds hy'] with w h1 h2
      have := hs.2 x x' w ⟨h.2.2.1 h1, h'.2.2.1 h2⟩
      rw [Real.exp_neg, Real.exp_neg] at this
      rw [Real.exp_sub]
      have p1 := (Real.exp_pos (L.φ x w)).ne'
      have p2 := (Real.exp_pos (L.φ x' w)).ne'
      field_simp at this ⊢
      linarith
    have e2 := e1.isTheta.trans (theta_mul (Real.exp_pos _).ne'
      ((smooth_continuousAt (L.isOpen_U x) (hL.1 x) (h.2.2.1 hy)).sub
        (smooth_continuousAt (L.isOpen_U x') (hL.1 x') (h'.2.2.1 hy'))).rexp.tendsto)
    exact isTheta_norm_left.mp (isTheta_norm_right.mp e2)
  have h2 : (fun w => ψ' w i') =O[𝓝 y] fun w => ψ w i := by
    have ha : AnalyticAt ℂ ((fun w => ψ' w i') ∘ ψ.symm) (ψ y) :=
      holo_compat h.1 (holoOn_of_compat h'.1 (G := fun v => v i') subset_rfl fun _ _ =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => ℂ) i').analyticAt _) (ψ.map_source hy)
        (by rwa [ψ.left_inv hy])
    obtain ⟨C, hC⟩ := GMon.isBigO_coord i ha hi (by
      filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hy),
        tendsto_symm ψ hy (ψ'.open_source.mem_nhds hy')] with v h1 h2 h3
      obtain ⟨j, hj, h0⟩ := (h'.mem_iff h2 k).mp ((h.mem_iff (ψ.map_target h1) k).mpr
        ⟨i, hk, by rwa [ψ.right_inv h1]⟩)
      rw [hk'] at hj
      rwa [← Option.some.inj hj] at h0)
    refine IsBigO.of_bound C ?_
    filter_upwards [(ψ.continuousAt hy).eventually hC, ψ.open_source.mem_nhds hy] with w h1 h2
    simpa only [Function.comp_apply, ψ.left_inv h2] using h1
  exact (((h.theta hy hk hg).symm.trans h1).trans (h'.theta hy' hk' hg)).isBigO.trans (h2.pow _)
end Loc
end PositivityTheory.UnitarySelfGeneration.CSnc
