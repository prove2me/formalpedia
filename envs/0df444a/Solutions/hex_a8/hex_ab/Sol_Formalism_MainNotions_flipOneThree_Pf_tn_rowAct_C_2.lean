-- Prove2me | solution 2 for Formalism.MainNotions.flipOneThree.Pf.tn_rowAct_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:05:01.191994+00:00
-- url     : https://prove2.me/submissions/bda4fae4-5b7a-429b-a0fc-4a679d3cef4f

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
theorem solution {K : Type} [CommRing K] {r n : ℕ} (g : Matrix (Fin r) (Fin r) K) (c : K) :
    rowAct K (n := n) g (C c) = C c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
