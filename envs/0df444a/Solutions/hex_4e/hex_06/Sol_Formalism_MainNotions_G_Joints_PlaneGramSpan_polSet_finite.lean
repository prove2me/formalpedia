-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.polSet_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:21:54.84414+00:00
-- url     : https://prove2.me/submissions/c3dcc075-0434-4c80-b7d3-03fae0459069

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution {N r : ℕ} (d : Fin N → ℕ) : {m : Fin N × Fin r →₀ ℕ | ∀ i, multideg m i = d i}.Finite := by
  refine (Set.finite_Icc (0 : Fin N × Fin r →₀ ℕ) (Finsupp.equivFunOnFinite.symm fun x => d x.1)).subset ?_
  intro m hm
  refine ⟨fun x => Nat.zero_le _, fun x => ?_⟩
  show m x ≤ d x.1
  rw [← hm x.1]
  unfold multideg
  exact Finset.single_le_sum (f := fun c => m (x.1, c)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.2)
end Formalism.MainNotions.G.Joints.PlaneGramSpan
