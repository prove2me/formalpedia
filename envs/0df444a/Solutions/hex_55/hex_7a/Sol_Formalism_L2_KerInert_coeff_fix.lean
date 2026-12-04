-- Prove2me | solution 1 for Formalism.L2.KerInert.coeff_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:18:53.08719+00:00
-- url     : https://prove2.me/submissions/c198c9aa-b15f-46cd-8bd8-75fd61b483d0

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.KerInert
theorem _root_.solution {α : WW p} (hα : (Formalism.MainNotions.FormalGroupSystem.sigW p)^[2] α = α) (i : ℕ) :
    α.coeff i ^ (p ^ 2) = α.coeff i := by
  have h2 : Formalism.MainNotions.FormalGroupSystem.sigW p (Formalism.MainNotions.FormalGroupSystem.sigW p α) = α := hα
  have h3 := congrArg (fun x : WW p => x.coeff i) h2
  have e : ∀ x : WW p, (Formalism.MainNotions.FormalGroupSystem.sigW p x).coeff i = x.coeff i ^ p := fun x =>
    WittVector.coeff_frobenius_charP (p := p) x i
  rw [e, e, ← pow_mul, ← sq] at h3
  exact h3
end Formalism.L2.KerInert
