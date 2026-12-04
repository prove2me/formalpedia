-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MainEqCut.pg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:16:07.828423+00:00
-- url     : https://prove2.me/submissions/5fed7002-a2dd-48e9-a1a2-e44fdf1e373f

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MainEqCut
open Finset
variable {Cl Nu : Type}
namespace Formalism.L2.SG.Pf.MainEqCut
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {Cl Cg CT : ℝ} (hK : Formalism.MainNotions.NonGenericAndKTwoTheorems.KTwoParameterConditions D large₂ Cl Cg CT) {X : HidaSetting D}
    (Y : Full X) (hTC : ∀ i : Fin 2, Fintype.card {v : Y.TR.Pl // Fintype.card (Y.TR.Fq v) = D.host.g i} = D.R.f) :
    PgC Y ≤ (4 : ℝ) ^ D.R.f := by
  have hL : 0 < large₂.sc.L := by
    unfold Formalism.BasicNotions.Scale.L
    exact Real.rpow_pos_of_pos (by linarith [large₂.sc.one_lt_alt]) _
  have hb : 1 < large₂.sc.b := by
    unfold Formalism.BasicNotions.Scale.b
    have := Real.add_one_lt_exp (ne_of_gt hL); linarith
  have hk5 : 5 ≤ D.R.k := by have := D.R.two_le_m; have := D.R.m_add_three_le_k; omega
  have hk : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk5
  have hkb : (5 : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := by nlinarith
  have h8 : (3 : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hkb 8)
  have hg : ∀ i : Fin 2, (1 : ℝ) + 3 / (D.host.g i : ℝ) ≤ 2 := by
    intro i
    have h3 : (3 : ℝ) ≤ D.host.g i := h8.trans (hK.2.1 i).1
    have : 3 / (D.host.g i : ℝ) ≤ 1 := (div_le_one (by linarith)).2 h3
    linarith
  have h2 := Formalism.L2.SG.Pf.SatGram.prod_two (fun v => Fintype.card (Y.TR.Fq v)) (D.host.g 0) (D.host.g 1)
    D.host.g_ne (fun v => Y.TR.card_q v) (fun q : ℕ => (1 + 3 / (q : ℝ)))
  unfold PgC
  rw [h2, hTC 0, hTC 1]
  have e : (4 : ℝ) ^ D.R.f = 2 ^ D.R.f * 2 ^ D.R.f := by rw [← mul_pow]; norm_num
  rw [e]
  have p0 : 0 ≤ (1 : ℝ) + 3 / (D.host.g 0 : ℝ) := by positivity
  have p1 : 0 ≤ (1 : ℝ) + 3 / (D.host.g 1 : ℝ) := by positivity
  exact mul_le_mul (pow_le_pow_left₀ p0 (hg 0) _) (pow_le_pow_left₀ p1 (hg 1) _) (by positivity) (by positivity)
end Formalism.L2.SG.Pf.MainEqCut
