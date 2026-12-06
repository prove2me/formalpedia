-- Prove2me | solution 1 for GlobalTheory.FinLatHeis.realIdF_mul_of_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:27:03.402225+00:00
-- url     : https://prove2.me/submissions/4ad6b4fe-588a-447d-8ca2-a23c445d5a71

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfFinite
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairAction
import Definitions.hex_7d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerRepNormalizesHeisenbergFinite
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_HeisThetaF_smul_eq_zero_of_infPartF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
noncomputable section
open GlobalTheory GlobalTheory.FinLatHeis
open GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
namespace GlobalTheory.FinLatHeis
theorem _root_.solution {z : AEF F E} (hz : infPartF F E z = 0) : realIdF F E * z = 0 := by
  rw [realIdF, ← Algebra.smul_def]
  exact GlobalTheory.HeisThetaF.smul_eq_zero_of_infPartF hz
end GlobalTheory.FinLatHeis
