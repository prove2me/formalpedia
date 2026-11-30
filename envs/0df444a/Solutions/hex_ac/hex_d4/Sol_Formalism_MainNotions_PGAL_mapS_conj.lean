-- Prove2me | solution 1 for Formalism.MainNotions.PGAL.mapS_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:14.178524+00:00
-- url     : https://prove2.me/submissions/b56d265c-f65c-4269-b15b-09a4da38071e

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
import Theorems.hex_16.hex_dd.Thm_Formalism_MainNotions_PGAL_frS_det
import Theorems.hex_ab.hex_f3.Thm_Formalism_MainNotions_PGAL_map_conj_inv
import Theorems.hex_c0.hex_56.Thm_Formalism_MainNotions_PGAL_frS_conj
import Theorems.hex_50.hex_9c.Thm_Formalism_MainNotions_PGAL_toEuc_cj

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
    (hs : ComplexEmbedding.conjugate s ≠ s) (φ : A.V →ₗ[K] B.V) (v : EuclideanSpace ℂ A.ι) :
    mapS A B (ComplexEmbedding.conjugate s) φ (cj v) = cj (mapS A B s φ v) := by
  unfold mapS
  rw [← toEuc_cj, frS_conj A s hs, frS_conj B s hs, map_conj_inv _ (frS_det B hB s), Matrix.map_mul, Matrix.map_mul]
  congr 3
end Formalism.MainNotions.PGAL
