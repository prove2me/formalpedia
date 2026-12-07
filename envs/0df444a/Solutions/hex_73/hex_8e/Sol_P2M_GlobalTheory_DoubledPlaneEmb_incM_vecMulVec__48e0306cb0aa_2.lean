-- Prove2me | solution 2 for P2M_GlobalTheory_DoubledPlaneEmb_incM_vecMulVec__48e0306cb0aa
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:25:04.198839+00:00
-- url     : https://prove2.me/submissions/28127381-c230-4e9f-be5f-066c287f419e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_aa.hex_56.Thm_GlobalTheory_ThetaExpandInv_incM_vecMulVec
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {a b : ℕ} (u : Fin a → E) (v : Fin b → E) :
    incM F (vecMulVec u v) = vecMulVec (incV F u) (incV F v) := by
  first
  | exact (GlobalTheory.ThetaExpandInv.incM_vecMulVec u v)
  | (intros; exact (GlobalTheory.ThetaExpandInv.incM_vecMulVec u v))
  | (apply GlobalTheory.ThetaExpandInv.incM_vecMulVec <;> first | assumption | infer_instance)
