-- Prove2me | solution 1 for LevelTowerAlt.riemann_lattice_eigen_projections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:05:20.354914+00:00
-- url     : https://prove2.me/submissions/d2dcfc23-31e1-4866-b5df-5b225faf722b

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_c1.hex_2a.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeEigenProjections
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_db.hex_28.Thm_LevelTowerAlt_eigComp_eq
import Theorems.hex_68.hex_8b.Thm_LevelTowerAlt_ip_orth
import Theorems.hex_3b.hex_18.Thm_LevelTowerAlt_precomp_injective
import Theorems.hex_55.hex_5e.Thm_LevelTowerAlt_proj_act
import Theorems.hex_bf.hex_38.Thm_LevelTowerAlt_proj_eig_self
import Theorems.hex_8e.hex_66.Thm_LevelTowerAlt_proj_mem
import Theorems.hex_d6.hex_a4.Thm_LevelTowerAlt_span_top
import Theorems.hex_83.hex_7e.Thm_LevelTowerAlt_sum_proj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (R : RiemLat E g Λ), Function.Injective R.P ∧ Submodule.span ℝ (Set.range R.P) = ⊤ ∧ (∀ s : 𝓞 E →+* ℂ, (∀ x, eigComp R.B s x ∈ eigSp R.B s) ∧ (∀ x ∈ eigSp R.B s, eigComp R.B s x = x) ∧ (∀ (c : ℂ) x y, eigComp R.B s (c • x + y) = c • eigComp R.B s x + eigComp R.B s y) ∧ ∀ a x, eigComp R.B s (R.B a x) = s a • eigComp R.B s x) ∧ (∀ x, ∑ s : E →+* ℂ, eigComp R.B (s.comp (algebraMap (𝓞 E) E)) x = x) ∧ ∀ s s' : 𝓞 E →+* ℂ, s ≠ s' → ∀ x ∈ eigSp R.B s, ∀ y ∈ eigSp R.B s', R.ip x y = 0 := by
  intro E _ _ _ g Λ _ _ Ψ _ R
  refine ⟨LevelTowerAlt.precomp_injective R, LevelTowerAlt.span_top R,
    fun s => ⟨fun x => ?_, fun x hx => ?_, fun c x y => ?_, fun a x => ?_⟩, fun x => ?_,
    fun s s' hss' x hx y hy => LevelTowerAlt.ip_orth R hss' hx hy⟩
  · rw [LevelTowerAlt.eigComp_eq]
    exact LevelTowerAlt.proj_mem _ _ _
  · rw [LevelTowerAlt.eigComp_eq]
    exact LevelTowerAlt.proj_eig_self hx
  · simp only [LevelTowerAlt.eigComp_eq, map_add, map_smul]
  · simp only [LevelTowerAlt.eigComp_eq]
    exact LevelTowerAlt.proj_act _ _ _ _
  · simp only [LevelTowerAlt.eigComp_eq]
    conv_rhs => rw [← LevelTowerAlt.sum_proj R.B x]
    exact Fintype.sum_equiv (LevelTowerAlt.embEquiv E) _ _ (fun _ => rfl)
end LevelTowerAlt
