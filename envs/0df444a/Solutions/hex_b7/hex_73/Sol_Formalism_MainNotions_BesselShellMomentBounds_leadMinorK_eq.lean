-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.leadMinorK_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:57:12.982714+00:00
-- url     : https://prove2.me/submissions/9058ceab-fbbe-4cbe-a29f-da4655bb3d87

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
variable {K : Type} [Field K]
variable {d : ℕ}
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution {R : Type} [CommRing R] (A : Matrix (Fin d) (Fin d) R) (l : ℕ) (hl : l ≤ d) :
    leadMinorK A l hl = leadingPrincipalMinor A l := by
  unfold leadMinorK leadingPrincipalMinor
  let e : Fin l ≃ {i : Fin d // (i : ℕ) < l} :=
    { toFun := fun a => ⟨Fin.castLE hl a, a.2⟩
      invFun := fun i => ⟨i.1.1, i.2⟩
      left_inv := fun a => rfl
      right_inv := fun i => rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl
end Formalism.MainNotions.BesselShellMomentBounds
