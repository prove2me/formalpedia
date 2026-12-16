-- Prove2me | solution 2 for GlobalTheory.FlatModel.exists_alg_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:32:47.619576+00:00
-- url     : https://prove2.me/submissions/bb53a75d-9a24-454b-b5a2-ba55a2962726

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_2b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingStatementHolds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
namespace GlobalTheory.FlatModel
theorem _root_.solution (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) (hx : x ≠ 0) :
    ∃ a : PadicAlgCl p, ‖(a : ℂ_[p])‖ = ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨a, ha⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt x hpos
  refine ⟨a, ?_⟩
  rw [dist_eq_norm] at ha
  have h1 : ‖(a : ℂ_[p])‖ ≤ max ‖x‖ ‖x - (a : ℂ_[p])‖ := by
    have := IsUltrametricDist.norm_add_le_max x (-(x - (a : ℂ_[p])))
    rwa [norm_neg, show x + -(x - (a : ℂ_[p])) = (a : ℂ_[p]) by ring] at this
  have h2 : ‖x‖ ≤ max ‖(a : ℂ_[p])‖ ‖x - (a : ℂ_[p])‖ := by
    have := IsUltrametricDist.norm_add_le_max (a : ℂ_[p]) (x - (a : ℂ_[p]))
    rwa [show (a : ℂ_[p]) + (x - (a : ℂ_[p])) = x by ring] at this
  rw [max_eq_left ha.le] at h1
  refine le_antisymm h1 ?_
  rcases le_max_iff.1 h2 with h | h
  · exact h
  · exact absurd h (not_le.2 ha)
end GlobalTheory.FlatModel
