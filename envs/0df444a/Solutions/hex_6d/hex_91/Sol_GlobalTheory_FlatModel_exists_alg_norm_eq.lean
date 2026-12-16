-- Prove2me | solution 1 for GlobalTheory.FlatModel.exists_alg_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:25:14.900114+00:00
-- url     : https://prove2.me/submissions/3044bb4c-8364-4f17-a8ee-a84d71fb68b0

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_2b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingStatementHolds
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel
theorem _root_.solution (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) (hx : x ≠ 0) :
    ∃ a : PadicAlgCl p, ‖(a : ℂ_[p])‖ = ‖x‖ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, dist x (a : ℂ_[p]) < ‖x‖ := by
    have hd := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p))
    have hmem : x ∈ closure (Set.range ((↑) : PadicAlgCl p → ℂ_[p])) := by
      rw [hd.closure_range]; trivial
    obtain ⟨y, ⟨a, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hmem ‖x‖ hx'
    exact ⟨a, hy⟩
  refine ⟨a, ?_⟩
  rw [dist_eq_norm] at ha
  have hlt : ‖(a : ℂ_[p]) - x‖ < ‖x‖ := by rwa [norm_sub_rev]
  have hne : ‖x‖ ≠ ‖(a : ℂ_[p]) - x‖ := ne_of_gt hlt
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [add_sub_cancel, max_eq_left hlt.le] at this
  exact this
