-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.meas_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:33:17.357966+00:00
-- url     : https://prove2.me/submissions/aaa0651d-7b88-4dae-b81d-6c605067bc5a

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_bd.hex_cf.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_bessel_cont
import Theorems.hex_67.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_measurableSet_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r} {σ : Mx k r → (H →L[ℂ] H)}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {ψ : Mx k r → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {B : H → Wp}
    (hσ : IsURepOn (UH (Hpk k r)) σ) (hB : IsBesselMapSm z ψ σ π B) {u : H} (hu : IsSmoothVec (k := k) (r := r) σ u) :
    Measurable (Set.indicator {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)} (fun x => ‖B (σ (Matrix.of x) u)‖)) := by
  classical
  have hc := bessel_cont hσ hB hu
  rw [← Set.piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (Formalism.MainNotions.BesselShellMomentBounds.measurableSet_UH _ _)
  exact hc.norm
end Formalism.MainNotions.LowestKTypeMultiplicity
