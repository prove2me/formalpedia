-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx1.TC.CD.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:34:29.751591+00:00
-- url     : https://prove2.me/submissions/b850ac75-e914-4d43-a814-791ac732df68

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_65.hex_62.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_slice_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx1 Formalism.FourierDecayAlt.P.NFx1.TC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)}
namespace Formalism.FourierDecayAlt.P.NFx1.TC
namespace CD
theorem _root_.solution {T S : (Mx k r → E) → Mx k r → E} (hT : CD k r i T) (hS : CD k r i S) :
    CD k r i (fun f => T (S f)) := by
  refine ⟨fun U₀ Φ h => hT.pres U₀ _ (hS.pres U₀ Φ h),
    fun D hD f f₂ h x hx => hT.loc D hD _ _ (hS.loc D hD f f₂ h) x hx, ?_⟩
  intro U₀ hU Φ hΦ x hx hg v
  refine (hT.comm U₀ hU (fun c => S (Φ c)) (hS.pres U₀ Φ hΦ) x hx hg v).trans ?_
  refine hT.loc {g | (x.1, g) ∈ U₀} (slice_open hU x.1) _ _ ?_ x.2 (Set.mem_inter hg hx)
  intro y hy
  exact hS.comm U₀ hU Φ hΦ (x.1, y) hy.2 hy.1 v
end CD
end Formalism.FourierDecayAlt.P.NFx1.TC
