-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.noZero_Xsp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:22:24.045637+00:00
-- url     : https://prove2.me/submissions/e5ac8f0c-4cd1-4649-9993-d0d9b79d677a

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
variable {p : ℕ} (G : GAtP p)
namespace Formalism.MainNotions.G.CmpJ.PCard
theorem _root_.solution [IsFractionRing G.O G.Kf] : NoZeroSMulDivisors G.O G.P.Xsp := by
  refine ⟨fun {c x} hx => ?_⟩
  by_cases hc : c = 0
  · exact Or.inl hc
  refine Or.inr (MvPolynomial.ext _ _ fun m => ?_)
  have h1 := congrArg (MvPolynomial.coeff m) hx
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_zero, Algebra.smul_def] at h1
  rw [MvPolynomial.coeff_zero]
  exact (mul_eq_zero.1 h1).resolve_left fun h0 => hc (IsFractionRing.injective G.O G.Kf (by rw [h0, map_zero]))
end Formalism.MainNotions.G.CmpJ.PCard
