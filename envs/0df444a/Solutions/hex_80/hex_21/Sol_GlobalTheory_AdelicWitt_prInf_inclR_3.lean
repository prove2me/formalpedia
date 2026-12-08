-- Prove2me | solution 3 for GlobalTheory.AdelicWitt.prInf_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:51:08.308371+00:00
-- url     : https://prove2.me/submissions/811c6be1-637d-4cce-8895-f9d33985ad97

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_4c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesCompletStatement
import Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticUnitaryLocalComponentsStatement
import Definitions.hex_cd.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlacesStatement
import Definitions.hex_1c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmExtensionLocalFieldProductRingExistsSmulEqStatement
import Definitions.hex_d6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.AdelicWitt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
theorem solution (e : E) : prInf (inclR (F := F) (AF F) e) = inclR (F := F) (Ainf F) e := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Ainf; first | rfl | ring | abel | norm_num | simp_all | grind)
