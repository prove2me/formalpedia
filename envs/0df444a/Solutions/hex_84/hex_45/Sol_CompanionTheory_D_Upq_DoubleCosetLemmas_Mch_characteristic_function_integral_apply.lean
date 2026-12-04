-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.characteristic_function_integral_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:44:17.723192+00:00
-- url     : https://prove2.me/submissions/017d9579-b94d-40f9-b781-27c55d7a716c

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Theorems.hex_e6.hex_e8.Thm_P2M_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_intM_iff__6342b8352b1f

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
open Classical
namespace CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
theorem _root_.solution {n c : ℕ} (y : Matrix (Fin n) (Fin c) (Cv v)) :
    phi0 v n c y = if IntM 𝒪 y then 1 else 0 := by
  unfold phi0
  by_cases h : IntM 𝒪 y
  · rw [if_pos h, Set.indicator_of_mem (show y ∈ {x | ∀ i j, Valued.v (x i j) ≤ 1} from intM_iff'.1 h)]; rfl
  · rw [if_neg h, Set.indicator_of_notMem
      (show y ∉ {x | ∀ i j, Valued.v (x i j) ≤ 1} from fun h' => h (intM_iff'.2 h'))]
end CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
