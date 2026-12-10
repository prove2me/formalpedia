-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tg_segMon_wh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:12:51.523557+00:00
-- url     : https://prove2.me/submissions/25a4be51-90f0-41ca-bcee-506a4baf6b8d

import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
import Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_00.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_mul
import Theorems.hex_6f.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_mul
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
variable (O : Type) [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (j : Fin (numSeg X.TT)) (A : MonH X) (ω : (X.TT × Bool) × Fin (X.m + 1) → ℕ) :
    IsWeightedHomogeneous ω (segMon O X j A) (tgWM X j A ω) := by
  have h1 : IsWeightedHomogeneous ω (∏ i : Fin (segS X.TT j), ∏ c : Fin (X.m + 1),
      ((MvPolynomial.X ((topOdd X j i, true), c) : RHH O X) ^ A ((topOdd X j i, true), c) *
        MvPolynomial.X ((topOdd X j i, false), c) ^ A ((topOdd X j i, false), c)))
      (∑ i : Fin (segS X.TT j), ∑ c : Fin (X.m + 1),
        (A ((topOdd X j i, true), c) • ω ((topOdd X j i, true), c) +
          A ((topOdd X j i, false), c) • ω ((topOdd X j i, false), c))) :=
    IsWeightedHomogeneous.prod _ _ _ (fun i _ => IsWeightedHomogeneous.prod _ _ _ (fun c _ =>
      ((isWeightedHomogeneous_X _ ω _).pow _).mul ((isWeightedHomogeneous_X _ ω _).pow _)))
  have h2 : IsWeightedHomogeneous ω (∏ c : Fin (X.m + 1),
      ((MvPolynomial.X ((topEnd X j, true), c) : RHH O X) ^ A ((topEnd X j, true), c) *
        MvPolynomial.X ((topEnd X j, false), c) ^ A ((topEnd X j, false), c)))
      (∑ c : Fin (X.m + 1), (A ((topEnd X j, true), c) • ω ((topEnd X j, true), c) +
          A ((topEnd X j, false), c) • ω ((topEnd X j, false), c))) :=
    IsWeightedHomogeneous.prod _ _ _ (fun c _ =>
      ((isWeightedHomogeneous_X _ ω _).pow _).mul ((isWeightedHomogeneous_X _ ω _).pow _))
  exact h1.mul h2
end Formalism.MainNotions.ColumnSystems.Pf
