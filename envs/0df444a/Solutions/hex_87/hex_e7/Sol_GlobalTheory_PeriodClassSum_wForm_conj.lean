-- Prove2me | solution 1 for GlobalTheory.PeriodClassSum.wForm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:08.729037+00:00
-- url     : https://prove2.me/submissions/bb43c7c7-9a89-4220-a590-4d68fa3d4716

import Mathlib
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodClassSum
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke
open scoped Matrix ComplexOrder
variable {C ι : Type} [Fintype C] [Fintype ι] (w : C → ℕ) (G : Matrix ι ι ℂ)
variable {G}
namespace GlobalTheory.PeriodClassSum
theorem _root_.solution (hG : G.IsHermitian) (a b : C → ι → ℂ) : starRingEnd ℂ (wForm w G b a) = wForm w G a b := by
  unfold wForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, map_inv₀, map_natCast, starRingEnd_apply, ← Matrix.star_dotProduct, Matrix.star_mulVec, hG.eq,
    ← Matrix.dotProduct_mulVec]
end GlobalTheory.PeriodClassSum
