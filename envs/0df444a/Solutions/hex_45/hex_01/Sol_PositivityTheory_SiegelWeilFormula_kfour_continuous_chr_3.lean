-- Prove2me | solution 3 for PositivityTheory.SiegelWeilFormula.kfour.continuous_chr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:59:43.465583+00:00
-- url     : https://prove2.me/submissions/9e9a08bd-70fe-4445-8bc2-0d90856c839d

import Mathlib
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_fe.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_ContinuousChr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
theorem solution {ψ : AddChar (AF F) ℂ} (hψ : Continuous ψ) {b : GL (Fin n ⊕ Fin n) E}
    (T : Matrix (Fin n) (Fin n) (AE F E)) :
    Continuous fun β : nA σ Y b => ψ (-(Algebra.trace (AF F) (AE F E) (Matrix.trace (T * β.1)))) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Algebra.trace; try unfold Matrix.trace; first | fun_prop | continuity | measurability | simp_all | aesop)
