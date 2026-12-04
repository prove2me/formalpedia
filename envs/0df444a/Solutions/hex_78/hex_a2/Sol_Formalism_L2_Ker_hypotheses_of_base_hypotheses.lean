-- Prove2me | solution 1 for Formalism.L2.Ker.hypotheses_of_base_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:48:26.503407+00:00
-- url     : https://prove2.me/submissions/32776abe-6a45-45d2-b0a7-aa2c879a5cac

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Theorems.hex_48.hex_d2.Thm_Formalism_L2_Ker_ambient_of_hypotheses
import Theorems.hex_0f.hex_bf.Thm_Formalism_L2_Ker_gluing_lattice_eq
import Theorems.hex_1a.hex_ef.Thm_Formalism_L2_Ker_lattice_integral_gluing
import Theorems.hex_d4.hex_61.Thm_Formalism_L2_Ker_finite_index_of_fg
import Theorems.hex_70.hex_1b.Thm_Formalism_L2_Ker_period_lattice_finitely_generated
import Theorems.hex_5c.hex_b6.Thm_Formalism_L2_Ker_level_structure_counting
import Theorems.hex_5d.hex_93.Thm_Formalism_BasicNotions_factNEven


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
namespace Formalism.L2.Ker
theorem _root_.solution : HypOfHyp0 := by
  intro D L hT Gi Gl K Y cX ex t h hfree u μ i hi
  obtain ⟨hAA, h⟩ := h
  have h1 := level_structure_counting D L hT Gi Gl K Y cX ex t u μ
  have h2 : ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)), Formalism.L2.Col.IsSdLat ((t.rd u μ).N i c) ∧
      Formalism.L2.Col.IsSdLat ((t.rd u μ).N (i + 1) c') ∧ ∀ x, IntOff (t.O u μ).S ((t.rd u μ).Xi i c c' x) := fun c c' => by
    by_cases hp : (t.rd u μ).pin (i + 1) c'
    · exact h u μ i hi c c' hp
    · exact hfree u μ i hi c c' hp
  obtain ⟨a1, a2⟩ := ambient_of_hypotheses D t.X t.seam t.cc t.δ t.B t.χ t.cD
  refine ⟨a1, h1, fun c c' => ?_⟩
  obtain ⟨s1, s2, hx⟩ := h2 c c'
  obtain ⟨i1, i2, i3⟩ := finite_index_of_fg _ _ _ _ (t.X.embC t.amb.σ₀) t.amb.δ t.amb.AA (t.rd u μ).SS ((t.rd u μ).N i c) ((t.rd u μ).N (i + 1) c')
    (t.rd u μ).lev h1.1 (period_lattice_finitely_generated _ _ _ _ _ _ _ _ _ s2.1.fg s1.1.span_eq_top hAA)
  have hA : TaylorLogMetric.admitted D _ _ (t.seam.lat ((t.rd u μ).N i c)) (t.seam.lat ((t.rd u μ).N (i + 1) c')) := by
    rw [← t.O_lat, ← t.O_lat]
    exact ⟨factNEven _ _, factNEven _ _, ((t.O u μ).lat i c).2, ((t.O u μ).lat (i + 1) c').2⟩
  exact ⟨a2 _ _ _ _, gluing_lattice_eq D t.X t.seam t.cc t.δ t.B t.χ t.cD t.seam_ok _ _ _ _,
    lattice_integral_gluing D t.X t.seam t.cc t.δ t.B t.χ t.cD t.seam_ok t.cc_ok t.δ_ok _ _ _ _ hA, i1, i2, i3, hx⟩
end Formalism.L2.Ker
