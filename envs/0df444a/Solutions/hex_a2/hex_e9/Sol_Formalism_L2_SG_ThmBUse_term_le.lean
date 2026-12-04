-- Prove2me | solution 1 for Formalism.L2.SG.ThmBUse.term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:12:31.275671+00:00
-- url     : https://prove2.me/submissions/2b7c5929-e86a-4603-bd2e-cc94d5b63f78

import Mathlib
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmBUse
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
  {Cl Nu : Type} (N : PN.NGData τ D.host.E D.R.rS Cl Nu)
namespace Formalism.L2.SG.ThmBUse
theorem _root_.solution {T T' A : ℕ} {Ch Cg b Cw Cj : ℝ} (Bd : BData D Ch Cg T T' b 0) (hCw : 0 ≤ Cw)
    (hJ0 : ∀ γ, 0 ≤ N.jacobianSquareBound γ) (hW : WtTie X N T T' A Cw) (hJ : JacobianSquareDominatedAtPoints X N Bd Cj)
    (γ : PN.Pts D.host.E D.R.rS) (w : Point D.host.E (D.R.rS + 1)) (hγ : PN.IsPt X N γ)
    (hw : RowsConc.toPts w = γ) (hb : IsRowPt D T T' w) :
    ENNReal.ofReal (Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ * N.n γ * (N.NG γ * N.ND γ) ^ (A * (D.R.rS + 1) ^ 2) * N.jacobianSquareBound γ) ≤
      ENNReal.ofReal Cw * ENNReal.ofReal Cj *
        (ENNReal.ofReal (wPt D w * ptWeightG D (rhoReal D) T T' w.1 *
          normWt D T T' w ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) * JSq D Bd w) := by
  have h1 : ENNReal.ofReal (Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ * N.n γ * (N.NG γ * N.ND γ) ^ (A * (D.R.rS + 1) ^ 2)) ≤
      ENNReal.ofReal Cw * ENNReal.ofReal (wPt D w * ptWeightG D (rhoReal D) T T' w.1 *
        normWt D T T' w ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) := by
    rw [← ENNReal.ofReal_mul hCw]
    exact ENNReal.ofReal_le_ofReal (hW γ w hγ hw hb)
  rw [ENNReal.ofReal_mul' (hJ0 γ)]
  calc _ ≤ (ENNReal.ofReal Cw * ENNReal.ofReal (wPt D w * ptWeightG D (rhoReal D) T T' w.1 *
          normWt D T T' w ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2))) * (ENNReal.ofReal Cj * JSq D Bd w) :=
        mul_le_mul' h1 (hJ γ w hγ hw hb)
    _ = _ := by ring
end Formalism.L2.SG.ThmBUse
