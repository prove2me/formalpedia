-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.dense_nonvan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:48:43.942148+00:00
-- url     : https://prove2.me/submissions/8a86e579-fb2b-4536-86a9-e8eeaf5e922d

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Definitions.hex_b8.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_JPull
import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RHolmap
import Definitions.hex_d2.hex_b8.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_NonvanishingDense
import Definitions.hex_06.hex_71.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RPluri
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_14.hex_58.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_DenseNonvan
import Theorems.hex_61.hex_34.Thm_PositivityTheory_UnitarySelfGeneration_isClosed_res
import Theorems.hex_e5.hex_e3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_eval_ne_so
import Theorems.hex_61.hex_ca.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_minors_of_so
import Theorems.hex_92.hex_5c.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_of_minors
import Theorems.hex_34.hex_de.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_symm
import Theorems.hex_68.hex_92.Thm_PositivityTheory_UnitarySelfGeneration_nonvanishing_dense
import Theorems.hex_77.hex_1f.Thm_PositivityTheory_UnitarySelfGeneration_r_onto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open HolomorphicMinorCharts
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e : ℕ}
    (R : AnLogRes P J e) (hP : IsArithVar P (e + 1)) {g : MRing ι} {a : K → ℕ} (hg : IsMultiHomog g a) (hgP : g ∉ P) :
    Dense {x | eval (R.lift x x) (map (Int.castRingHom ℂ) g) ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro N hN ⟨x₀, hx₀⟩
  obtain ⟨x, hxN, hxJ⟩ : ∃ x ∈ N, R.lift x x ∉ mcPts J := by
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := R.A.cover x₀
    have h1 := ((R.A.chart j).isOpen_inter_preimage_symm hN).measure_pos MeasureTheory.volume
      ⟨R.A.chart j x₀, (R.A.chart j).map_source hj, by rwa [Set.mem_preimage, (R.A.chart j).left_inv hj]⟩
    exact h1.ne' (MeasureTheory.measure_mono_null (fun w hw => Set.mem_inter hw.1 (h _ hw.2)) (R.null j))
  have hc := isClosedMap_snd_of_compactSpace _
    ((isClosed_res R).inter (hN.isClosed_compl.preimage continuous_fst))
  have hz := R.mem x x (R.mem_U x)
  have h1 := nonvanishing_dense K ι P (e + 1) g hP hgP hz
  obtain ⟨z, hz1, hz2, hz3⟩ := mem_closure_iff.mp h1 _ hc.isOpen_compl (by
    rintro ⟨⟨x', w⟩, ⟨h2, h3⟩, h4⟩
    obtain rfl : w = R.lift x x := h4
    obtain rfl := R.inj x x' hxJ (so_symm (so_of_minors h2 (R.mem _ _ (R.mem_U _)).1 hz.1))
    exact h3 hxN)
  obtain ⟨x', hx'⟩ := r_onto K ι P J e R hP z hz2
  refine ⟨x', ?_, fun h => hz3 ((eval_ne_so hg hx').mp h)⟩
  by_contra h
  exact hz1 ⟨(x', z), ⟨minors_of_so hx', h⟩, rfl⟩
end PositivityTheory.UnitarySelfGeneration
