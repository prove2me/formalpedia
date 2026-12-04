-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.wt_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:02:06.20333+00:00
-- url     : https://prove2.me/submissions/590a7ab1-09f6-4699-befd-d9c55019ba03

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Theorems.hex_af.hex_3f.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_absV_unit
import Theorems.hex_43.hex_ae.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_mem_KGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
namespace CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
theorem _root_.solution (s : ℝ) {m : ℕ} {g : GL (Fin m) (Cv v)} (h : g ∈ KGL v m) : wt s g = 1 := by
  obtain ⟨u, hu⟩ := (mem_KGL.1 h).det
  rw [wt, hu, absV_unit, Real.one_rpow, Complex.ofReal_one]
end CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
