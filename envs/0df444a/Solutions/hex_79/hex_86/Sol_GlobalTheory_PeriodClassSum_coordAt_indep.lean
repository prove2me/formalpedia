-- Prove2me | solution 1 for GlobalTheory.PeriodClassSum.coordAt_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:12.544672+00:00
-- url     : https://prove2.me/submissions/ae31bc72-9885-44d1-a832-8c45d0ad4293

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok)
namespace GlobalTheory.PeriodClassSum
theorem _root_.solution (v : InfinitePlace K) :
    LinearIndependent ℂ fun i => fun p : S.Cl × S.ιV => coordAt S v (S.hB h i : S.D → S.V) p.1 p.2 := by
  letI := h.fintypeCl
  letI : Algebra K ℂ := v.embedding.toAlgebra
  let f : S.EqFun →ₗ[K] (S.Cl × S.ιV → K) := LinearMap.pi fun p =>
    S.bV.coord p.2 ∘ₗ LinearMap.proj (S.outSec.rep p.1) ∘ₗ S.EqFun.subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro φ hφ
    apply (S.res h).injective
    rw [map_zero]
    apply Subtype.ext
    funext c
    exact S.bV.forall_coord_eq_zero_iff.1 fun k => congrFun hφ (c, k)
  exact (linearIndependent_algebraMap_comp_iff (S := ℂ)).2 ((S.hB h).linearIndependent.map' f hf)
end GlobalTheory.PeriodClassSum
