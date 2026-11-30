-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.exists_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:32:17.190059+00:00
-- url     : https://prove2.me/submissions/4219a6df-9978-4b4a-b168-d30eba5b4e91

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF
theorem _root_.solution {U : Set I.Ginf} (hU : U ∈ 𝓝 (1 : I.Ginf)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ g : I.Ginf, (∀ v i j, ‖(uMat (g v) - 1) i j‖ ≤ κ) → g ∈ U := by
  let f : I.Ginf → (InfinitePlace I.F → Fin I.n → Fin I.n → ℂ) := fun g v => uMat (g v)
  have hf : IsInducing f := IsInducing.piMap fun v => (Formalism.REAL.isClosedEmbeddingMatrix I.n (I.ε v)).1.isInducing
  rw [hf.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨κ, hκ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV
  refine ⟨κ, hκ, fun g hg => hVU (hb ?_)⟩
  rw [mem_closedBall_iff_norm]
  exact (pi_norm_le_iff_of_nonneg hκ.le).2 fun v => (pi_norm_le_iff_of_nonneg hκ.le).2 fun i =>
    (pi_norm_le_iff_of_nonneg hκ.le).2 fun j => hg v i j
end CompanionTheory.D.gk.RF
