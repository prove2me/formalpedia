-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.genRegroupT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:23:58.080677+00:00
-- url     : https://prove2.me/submissions/0faeb1b1-eb4f-4392-bb62-9e9bd95df23a

import Definitions.hex_c2.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeMapsOfFunctorComparison
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_32.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ProdSmulPowT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {n' k n : ℕ} (TT : Finset (Fin n'))
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (F : TT × Bool → MvPolynomial (Fin k × Fin n) K) :
    ∏ x, blockEmb K x (F x) =
      ∏ s : TT, rename (fun v : Bool × (Fin k × Fin n) => ((s, v.1), v.2)) (∏ b, blockEmb K b (F (s, b))) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun b _ =>
    (MvPolynomial.rename_rename (R := K) (fun v : Fin k × Fin n => (b, v))
      (fun v : Bool × (Fin k × Fin n) => ((s, v.1), v.2)) (F (s, b))).symm
end Formalism.MainNotions.flipOneThree.Pf
