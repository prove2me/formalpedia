-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_of__eq_4c48d1b82b19
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:46.142896+00:00
-- url     : https://prove2.me/submissions/b107b968-e0c0-4a3c-a010-b0906910bb82

import Mathlib
import Definitions.hex_6d.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FlagPivot
import Definitions.hex_97.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerRatioTrdeg
import Definitions.hex_6e.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GenericMinors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PlueckerData
theorem _root_.solution {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type}
    [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type}
    [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D)
    (x : Ω) : Pl.ofΩ x = algebraMap Ω (GenFrac Ω Ψ D.N) x := by
  rw [PlueckerData.ofΩ, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply Ω (MvPolynomial (Ψ × Fin D.N × Fin D.N) Ω) (GenFrac Ω Ψ D.N)]
end PlueckerData
end GroundTheory.Heights₂.Heights.LowerBoundFree
