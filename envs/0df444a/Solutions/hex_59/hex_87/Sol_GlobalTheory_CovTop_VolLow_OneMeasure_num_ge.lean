-- Prove2me | solution 1 for GlobalTheory.CovTop.VolLow.OneMeasure.num_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-11T05:01:48.192132+00:00
-- url     : https://prove2.me/submissions/6a324eb4-369a-4d27-917e-deb57d3850fc

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Definitions.hex_a5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceConjMemArithmeticGroup
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_97.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureDetOneFactorNearIdentityLe
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMeasureUnitaryDetOneFactorNearIdentity
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolLow GlobalTheory.CovTop.VolLow.OneMeasure
open Filter Topology
namespace GlobalTheory.CovTop.VolLow.OneMeasure
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) (ε K : ℝ) (hε : 0 < ε) (hK : 3 / (4 * ε) ≤ K) :
    ε ^ (N ^ 2 - 1) / (N : ℝ) ^ (N - 1) ≤
      K * (9 / 10 * ((2 : ℝ) ^ (N * (N - 1) / 2))⁻¹ * ((3 / 2 * ε) ^ (N ^ 2) / (N : ℝ) ^ (N - 1))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  set k := N * (N - 1) / 2 with hk
  have h1 : 2 * k + 1 ≤ N ^ 2 := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have : 2 * k ≤ (M + 1) * (M + 1 - 1) := Nat.mul_div_le _ _
    rw [Nat.add_sub_cancel] at this
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, N ^ 2 = M + 1 := ⟨N ^ 2 - 1, by omega⟩
  have h2 : 3 / 2 * (2 : ℝ) ^ k ≤ (3 / 2) ^ (M + 1) := by
    calc 3 / 2 * (2 : ℝ) ^ k ≤ 3 / 2 * ((3 / 2 : ℝ) ^ 2) ^ k := by gcongr; norm_num
      _ = (3 / 2) ^ (2 * k + 1) := by rw [← pow_mul, pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hM, Nat.add_sub_cancel]
  calc ε ^ M / (N : ℝ) ^ (N - 1) ≤ (81 / 80) * (ε ^ M / (N : ℝ) ^ (N - 1)) :=
        le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = 3 / (4 * ε) * (9 / 10 * ((2 : ℝ) ^ k)⁻¹ * ((3 / 2 * 2 ^ k) * ε ^ (M + 1) / (N : ℝ) ^ (N - 1))) := by
        field_simp; ring
    _ ≤ _ := by rw [mul_pow]; gcongr
end GlobalTheory.CovTop.VolLow.OneMeasure
