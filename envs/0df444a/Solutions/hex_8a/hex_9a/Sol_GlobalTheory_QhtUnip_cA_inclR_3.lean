-- Prove2me | solution 3 for GlobalTheory.QhtUnip.cA_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:22:42.511048+00:00
-- url     : https://prove2.me/submissions/93aa89fd-699b-4815-8960-c88f37279717

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetAdaptedBasisStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEqStatement
import Definitions.hex_61.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
open GlobalTheory GlobalTheory.QhtUnip
theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (e : E) :
    cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
