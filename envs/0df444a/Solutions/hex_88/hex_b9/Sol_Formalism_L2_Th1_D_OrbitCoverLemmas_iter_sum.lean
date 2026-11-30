-- Prove2me | solution 1 for Formalism.L2.Th1.D.OrbitCoverLemmas.iter_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:56:21.844134+00:00
-- url     : https://prove2.me/submissions/856acaef-3152-4f1f-bc4c-7efd7e0c6be2

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_81.hex_5c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_GramExists
import Definitions.hex_6f.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NormLeInvOfLtOne
import Definitions.hex_55.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_GramMatrixExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 UnrOK)
open Formalism.L2.Th1.D.OrbitCoverLemmas
namespace Formalism.L2.Th1.D.OrbitCoverLemmas
theorem _root_.solution {K : Type} [Field K] (σ : K →+* K) (k : ℕ) {ι : Type} [Fintype ι] (f g : ι → K) :
    σ^[k] (∑ r, f r * g r) = ∑ r, σ^[k] (f r) * σ^[k] (g r) := by
  have hpw : ∀ x, σ^[k] x = (σ ^ k) x := fun x => by rw [RingHom.coe_pow]
  rw [hpw, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← hpw, iterate_map_mul]
end Formalism.L2.Th1.D.OrbitCoverLemmas
