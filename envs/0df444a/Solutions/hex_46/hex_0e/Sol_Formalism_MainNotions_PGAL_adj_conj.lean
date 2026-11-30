-- Prove2me | solution 1 for Formalism.MainNotions.PGAL.adj_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:54:16.198747+00:00
-- url     : https://prove2.me/submissions/9a4f1a7e-b232-466d-989a-1c0a85652680

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Theorems.hex_7b.hex_27.Thm_Formalism_MainNotions_PGAL_cj_cj
import Theorems.hex_ee.hex_7b.Thm_Formalism_MainNotions_PGAL_cj_inner
import Theorems.hex_ac.hex_d4.Thm_Formalism_MainNotions_PGAL_mapS_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.MainNotions.PGAL
theorem _root_.solution (A B : HLat K) (hB : ∀ v, IsUnit (B.X v).det) (s : K →+* ℂ)
    (hs : ComplexEmbedding.conjugate s ≠ s) (φ : A.V →ₗ[K] B.V) (y : EuclideanSpace ℂ B.ι) :
    LinearMap.adjoint (mapS A B (ComplexEmbedding.conjugate s) φ) (cj y) = cj (LinearMap.adjoint (mapS A B s φ) y) := by
  refine ext_inner_right ℂ fun w => ?_
  rw [LinearMap.adjoint_inner_left]
  conv_lhs => rw [← cj_cj w]
  conv_rhs => rw [← cj_cj w]
  rw [mapS_conj A B hB s hs, cj_inner, cj_inner, LinearMap.adjoint_inner_left]
end Formalism.MainNotions.PGAL
