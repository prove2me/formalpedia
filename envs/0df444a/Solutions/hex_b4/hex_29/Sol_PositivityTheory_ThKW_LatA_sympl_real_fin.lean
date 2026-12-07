-- Prove2me | solution 1 for PositivityTheory.ThKW.LatA.sympl_real_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T13:21:45.634875+00:00
-- url     : https://prove2.me/submissions/4235aac7-db65-4cb3-b263-3ce2067ba378

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_b1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSelfOfTrivial
import Definitions.hex_1b.hex_ba.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SumFourEqTrace
import Theorems.hex_a0.hex_13.Thm_GlobalTheory_HeisThetaF_smul_eq_zero_of_map_infPartF
import Theorems.hex_1f.hex_17.Thm_GlobalTheory_HeisThetaF_symplOHF_smul_left
import Theorems.hex_86.hex_41.Thm_GlobalTheory_HeisThetaF_symplOHF_smul_right
import Theorems.hex_8a.hex_eb.Thm_GlobalTheory_HeisThetaF_symplOHF_zero_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
open GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LatA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
theorem solution (u : WOF F E nS nT) {x : WOF F E nS nT} (hx : x.map (infPartF F E) = 0) :
    symplOHF σ JS JT ξ₀ (pairA F 1 0 • u) x = 0 := by
  rw [GlobalTheory.HeisThetaF.symplOHF_smul_left, ← GlobalTheory.HeisThetaF.symplOHF_smul_right,
    GlobalTheory.HeisThetaF.smul_eq_zero_of_map_infPartF hx, GlobalTheory.HeisThetaF.symplOHF_zero_right]
