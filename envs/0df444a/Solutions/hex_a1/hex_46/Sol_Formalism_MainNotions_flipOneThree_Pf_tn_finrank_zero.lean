-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.tn_finrank_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:14:31.609428+00:00
-- url     : https://prove2.me/submissions/33812a96-48c3-4c7f-9971-16424d2cf16c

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
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (Kf : Type) [Field Kf] (k n : ℕ) : Module.finrank Kf (dualWeyl Kf k n 0) = 1 := by
  have h : dualWeyl Kf k n 0 = Submodule.span Kf {1} := by
    ext f
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hf
      refine ⟨coeff 0 f, ?_⟩
      conv_rhs => rw [tn_const k n f hf]
      rw [smul_eq_C_mul, mul_one]
    · rintro ⟨a, rfl⟩
      rw [smul_eq_C_mul, mul_one]
      exact tn_C_mem k n a
  rw [h, finrank_span_singleton one_ne_zero]
end Formalism.MainNotions.flipOneThree.Pf
