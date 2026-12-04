-- Prove2me | solution 1 for GlobalTheory.PeriodClassSum.isFormsOf_formsLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:41.877481+00:00
-- url     : https://prove2.me/submissions/528ede91-eb53-4b52-a79f-fa343e139741

import Mathlib
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
import Theorems.hex_46.hex_76.Thm_GlobalTheory_PeriodClassSum_ipAt_eq
import Theorems.hex_76.hex_59.Thm_GlobalTheory_PeriodClassSum_gramAt_form
import Theorems.hex_e1.hex_7f.Thm_GlobalTheory_PeriodClassSum_coordAt_sum
import Theorems.hex_0a.hex_9c.Thm_GlobalTheory_PeriodClassSum_gramAt_posDef
import Theorems.hex_0b.hex_34.Thm_Formalism_L2_DIV_frameOfSpec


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
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok)
namespace GlobalTheory.PeriodClassSum
theorem _root_.solution (hG : ∀ v : InfinitePlace K, (S.gramV.map v.embedding).PosDef) (N : Submodule (𝓞 K) S.EqFun) :
    IsFormsOf S h N (formsLat S h N) (LinearEquiv.refl _ _) := by
  refine ⟨fun _ => Iff.rfl, fun v (x : S.EqFun) => ?_⟩
  have hm := (frameOfSpec _ _ (gramAt_posDef S h v (hG v))).2
  have h1 := gramAt_form S h v (Formalism.HermitianLatticesTheory.vecAt (S.hB h) v x) (Formalism.HermitianLatticesTheory.vecAt (S.hB h) v x)
  rw [← hm, metOf, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec] at h1
  show _ = S.ipAt h v x x
  rw [ipAt_eq, coordAt_sum S h v x]
  refine Eq.trans ?_ h1
  rw [Formalism.HermitianLatticesTheory.normAt, Formalism.HermitianLatticesTheory.cnorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  rfl
end GlobalTheory.PeriodClassSum
