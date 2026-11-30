-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.coordCount_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:50:36.185206+00:00
-- url     : https://prove2.me/submissions/fd36be00-2725-4ba0-936c-a8e9038d18dd

import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Theorems.hex_9f.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_gramFac_X
import Theorems.hex_a8.hex_eb.Thm_P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_gramFac_X__bdc5cb3ab4dc
import Theorems.hex_16.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_coordCount_rec
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_ac.hex_cb.Thm_Formalism_BasicNotions_factXm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree Cc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (hC : 1 ≤ C₀) :
    (∀ i ≤ D.R.m, CoordCount (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (msRho D u C₀ (D.R.N i)) (coordinateLogBound D u C₀ (D.R.N i))) ∧
    CoordCount D.sp.X' 1 (msRho D u C₀ (D.R.N D.R.m - 1)) (coordinateLogBound D u C₀ (D.R.N D.R.m - 1)) := by
  refine ⟨fun i hi ↦ coordCount_rec D u C₀ hC _ _ _ ?_ (D.sp.X_rank i hi) (gramFac_X D i hi), ?_⟩
  · have := D.R.k_ge
    unfold Ranks.N
    omega
  · have hN : D.R.N D.R.m - 1 = D.R.rankX' := by
      have := Formalism.BasicNotions.factXm D.R
      omega
    refine coordCount_rec D u C₀ hC _ _ _ ?_ (by rw [D.sp.X'_rank, hN]) (gramFac_X' D)
    rw [hN]
    unfold Ranks.rankX' Ranks.r
    have := D.R.k_ge
    omega
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
