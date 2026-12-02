-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec.norm_act_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:25:39.672253+00:00
-- url     : https://prove2.me/submissions/29243878-40e3-4308-a111-8fb4cdd12291

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_97.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBounds
import Theorems.hex_1d.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_norm_sq_sum_orth
import Theorems.hex_cd.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_comp_bijective
import Theorems.hex_ea.hex_dd.Thm_GlobalTheory_CompanionTheory_Relay_riemann_lattice_eigen_projection
import Theorems.hex_9b.hex_07.Thm_GlobalTheory_T_riemann_lattice_eigen_projection
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
theorem _root_.solution (R : RiemLat E g Λ) {a : 𝓞 E} {vr : ℝ} (hvr : 0 < vr)
    (ha : ∀ s : E →+* ℂ, ‖s (a : E)‖ ≤ vr) (x : Λ) : ‖per R (a • x)‖ ≤ vr * ‖per R x‖ := by
  obtain ⟨-, -, h3, h4, h5⟩ := GlobalTheory.T.riemann_lattice_eigen_projection E g Λ Unit R
  let u : (E →+* ℂ) → Tan R := fun s => eigComp R.B (s.comp (algebraMap (𝓞 E) E)) (R.P x)
  let w : (E →+* ℂ) → Tan R := fun s => eigComp R.B (s.comp (algebraMap (𝓞 E) E)) (R.B a (R.P x))
  have hu : ∑ s, u s = per R x := h4 (R.P x)
  have hw : ∑ s, w s = per R (a • x) := by
    have : per R (a • x) = R.B a (R.P x) := R.act a x
    rw [this]
    exact h4 _
  have hwu : ∀ s, w s = (s (a : E)) • u s := fun s => (h3 _).2.2.2 a (R.P x)
  have hne : ∀ s s' : E →+* ℂ, s ≠ s' →
      s.comp (algebraMap (𝓞 E) E) ≠ s'.comp (algebraMap (𝓞 E) E) :=
    fun s s' h e => h ((comp_bijective (E := E)).1 e)
  have hou : Pairwise fun s s' => inner ℂ (u s) (u s') = (0 : ℂ) := fun s s' h =>
    h5 _ _ (hne s s' h) _ ((h3 _).1 _) _ ((h3 _).1 _)
  have how : Pairwise fun s s' => inner ℂ (w s) (w s') = (0 : ℂ) := fun s s' h =>
    h5 _ _ (hne s s' h) _ ((h3 _).1 _) _ ((h3 _).1 _)
  have e1 := norm_sq_sum_orth u hou
  have e2 := norm_sq_sum_orth w how
  rw [hu] at e1
  rw [hw] at e2
  have key : ‖per R (a • x)‖ ^ 2 ≤ (vr * ‖per R x‖) ^ 2 := by
    rw [e2, mul_pow, e1, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hwu s, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha s) 2) (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp key
end GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
