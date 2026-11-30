-- Prove2me | solution 1 for Formalism.L2.Host.Frame.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:27:40.614617+00:00
-- url     : https://prove2.me/submissions/2b950dbd-312e-4d46-b07a-475ac6727471

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.Frame
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
namespace Formalism.L2.Host.Frame
theorem _root_.solution (H : Formalism.BasicNotions.Host R) : Nonempty (Frame H) := by
  let j : H.E →ₐ[ℚ] Qb := IsAlgClosed.lift
  let _ : Algebra H.E Qb := j.toRingHom.toAlgebra
  let _ : Algebra H.E ℂ := H.φ₀.toAlgebra
  have : Algebra.IsAlgebraic H.E Qb := by
    have : IsScalarTower ℚ H.E Qb := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
    have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
    exact Algebra.IsAlgebraic.tower_top (K := ℚ) H.E
  let ι : Qb →ₐ[H.E] ℂ := IsAlgClosed.lift
  exact ⟨⟨j, ι.toRingHom, fun x => ι.commutes x⟩⟩
end Formalism.L2.Host.Frame
