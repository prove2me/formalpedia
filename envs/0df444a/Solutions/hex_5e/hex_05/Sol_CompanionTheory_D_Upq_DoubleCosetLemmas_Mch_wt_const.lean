-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.wt_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:02.53185+00:00
-- url     : https://prove2.me/submissions/67815af7-ed14-4a51-94d0-544d3c656f51

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_c2.hex_6b.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_absV_pow
import Theorems.hex_2d.hex_8e.Thm_GlobalTheory_WeylGL_tor_val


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
theorem _root_.solution {m l : ℕ} {ϖ : Cv v} (h0 : ϖ ≠ 0) :
    wt ((l : ℝ) / 2) (tor h0 fun _ : Fin m => -1) = ((absV v ϖ⁻¹ ^ ((m * l : ℝ) / 2) : ℝ) : ℂ) := by
  rw [wt, tor_val, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, absV_pow,
    _root_.zpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul (absV_nonneg _), mul_div_assoc]
end CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
