-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZetaAlongK.continuousOn_ig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:46:16.498004+00:00
-- url     : https://prove2.me/submissions/484b32f2-412b-4af2-930d-f9b990c3c0c7

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_03.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralOfEpsteinConv
import Theorems.hex_bc.hex_43.Thm_GlobalTheory_CompanionTheory_ZetaAlongK_firstCountable_gl
import Theorems.hex_59.hex_37.Thm_GlobalTheory_CompanionTheory_ZetaAlongK_norm_ig
import Theorems.hex_d7.hex_4a.Thm_GlobalTheory_CompanionTheory_ZetaAlongK_continuous_ig
import Theorems.hex_09.hex_38.Thm_GlobalTheory_CompanionTheory_ZetaAlongK_continuous_ig_param
import Theorems.hex_40.hex_95.Thm_GlobalTheory_CompanionTheory_ZetaAlongK_eventually_near

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZetaAlongK
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.ZetaAlongK
theorem _root_.solution {Ψ : (ι → 𝔸[k]) → ℂ} (hΨ : Continuous Ψ) (ω : HeckeCharacter k)
    {i : ι} {C : Set (GL ι 𝔸[k])} (h : Maj Ψ i C) :
    ContinuousOn (fun y : ℂ × GL ι 𝔸[k] => ∫ t, ig Ψ ω i y t ∂ideleMeasure k)
      ({s | 1 < s.re} ×ˢ C) := by
  have := firstCountable_gl (k := k) (ι := ι)
  rintro ⟨s₀, m₀⟩ ⟨hs₀, hm₀⟩
  have hs₀' : 1 < s₀.re := hs₀
  obtain ⟨f, hf, hb⟩ := h ((1 + s₀.re) / 2) (s₀.re + 1) (by linarith)
  have hnear := eventually_near (C := C) (m₀ := m₀) (s₀ := s₀) (a := (1 + s₀.re) / 2) (b := s₀.re + 1)
    (by linarith) (by linarith)
  refine continuousWithinAt_of_dominated (bound := f) ?_ ?_ hf ?_
  · exact Eventually.of_forall fun y => (continuous_ig hΨ ω i y).aestronglyMeasurable
  · filter_upwards [hnear] with y hy
    refine Eventually.of_forall fun t => ?_
    rw [norm_ig]
    exact hb _ hy.1 hy.2.1 _ hy.2.2 t
  · exact Eventually.of_forall fun t => (continuous_ig_param hΨ ω i t).continuousWithinAt
end GlobalTheory.CompanionTheory.ZetaAlongK
