-- Prove2me | solution 1 for GlobalTheory.GLHaar.muG_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:40:15.282785+00:00
-- url     : https://prove2.me/submissions/be14ebd1-2bfc-41a3-bcc5-662b7d939ae8

import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
import Theorems.hex_de.hex_c1.Thm_GlobalTheory_GLHaar_muG_leftInv
import Theorems.hex_82.hex_4a.Thm_GlobalTheory_GLHaar_muG_finite
import Theorems.hex_76.hex_46.Thm_GlobalTheory_GLHaar_muG_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLHaar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open scoped ENNReal NNReal
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [MeasurableSpace (glG E a)] [BorelSpace (glG E a)] (ν : Measure (Lie E a)) [hν : ν.IsAddHaarMeasure]
namespace GlobalTheory.GLHaar
theorem _root_.solution : (muG ν : Measure (glG E a)).IsHaarMeasure :=
  haveI := muG_leftInv ν
  haveI := muG_finite ν
  haveI := muG_pos ν
  { }
end GlobalTheory.GLHaar
