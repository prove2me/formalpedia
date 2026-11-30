-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_dense_compl_A_9b94b8d6c80b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:51.003447+00:00
-- url     : https://prove2.me/submissions/388b3b16-5da9-4bd1-8493-0a7fae8df715

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
import Theorems.hex_36.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_sameOrbit_symm_9194be8d135d
import Theorems.hex_c6.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_liftF_orbit_b205ff2d724a
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMDatum D Ω κ)
attribute [local instance] cs
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
theorem _root_.solution : Dense {q : d.R.X | liftF d q ∈ mcPts (ι := GlobalTheory κ) d.J}ᶜ := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨y, hy⟩
  by_contra hempty
  have hWA : ∀ w ∈ W, liftF d w ∈ mcPts (ι := GlobalTheory κ) d.J := fun w hw => by
    by_contra h
    exact hempty ⟨w, hw, h⟩
  obtain ⟨j, hj⟩ := d.R.A.cover y
  have hTo : IsOpen ((d.R.A.chart j).target ∩ (d.R.A.chart j).symm ⁻¹' W) :=
    (d.R.A.chart j).isOpen_inter_preimage_symm hW
  have hTne : ((d.R.A.chart j).target ∩ (d.R.A.chart j).symm ⁻¹' W).Nonempty :=
    ⟨_, (d.R.A.chart j).map_source hj, by rw [Set.mem_preimage, (d.R.A.chart j).left_inv hj]; exact hy⟩
  have hpos := hTo.measure_pos volume hTne
  have hsub : (d.R.A.chart j).target ∩ (d.R.A.chart j).symm ⁻¹' W ⊆
      (d.R.A.chart j).target ∩ (d.R.A.chart j).symm ⁻¹' {x | d.R.lift x x ∈ mcPts d.J} := by
    rintro u ⟨hu, huW⟩
    exact ⟨hu, mem_mcPts_of_sameOrbit d.R.homog (sameOrbit_symm (liftF_orbit d _)) (hWA _ huW)⟩
  exact hpos.ne' (measure_mono_null hsub (d.R.null j))
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
