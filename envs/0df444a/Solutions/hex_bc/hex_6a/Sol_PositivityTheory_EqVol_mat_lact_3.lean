-- Prove2me | solution 3 for PositivityTheory.EqVol.mat_lact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:21:32.088617+00:00
-- url     : https://prove2.me/submissions/333107cb-de0d-4e95-850a-d955554e4593

import Definitions.hex_42.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowEqOneOfIsIntegralOfMulComplexConjEqOneAlt
import Definitions.hex_63.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootOfUnityEqOneOfSubOneMemSpan
import Definitions.hex_f2.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemIdealSmulTopIffForallDual
import Definitions.hex_87.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealInfSmulTopOfProjective
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_4d.hex_bc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Ψ : Finset (E →+* ℂ)}
omit [NumberField E] [IsCMField E]
theorem solution (γ : GL (Fin r) E) (x : Frame Ψ r) (τ : Ψ) :
    mat (lact γ x) τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold map; try unfold mat; first | rfl | omega | ring | norm_num | simp_all | grind)
