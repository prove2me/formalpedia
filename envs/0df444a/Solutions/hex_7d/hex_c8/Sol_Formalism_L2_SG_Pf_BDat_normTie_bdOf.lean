-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BDat.normTie_bdOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:12:34.083183+00:00
-- url     : https://prove2.me/submissions/cd46dcaa-049d-43c6-88dc-466986dd59f0

import Mathlib
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_39.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesSh
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Theorems.hex_5c.hex_32.Thm_Formalism_L2_SG_Pf_BDat_jSqG_le_MM
import Theorems.hex_9d.hex_5f.Thm_P2M_Formalism_L2_SG_Pf_BDat_m_eq__6519e2311206
import Theorems.hex_0a.hex_c4.Thm_Formalism_L2_SG_Pf_BDat_card_Tau
import Theorems.hex_4e.hex_10.Thm_Formalism_L2_SG_Pf_BDat_expo_le
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB
open scoped ENNReal
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDat
open scoped Classical
open Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.BDat
theorem _root_.solution {large₂ : SizeData₂ D} {C1 Ca Ch Cg Cβ Cb Cn Cfac Ire : ℝ} {u u' : D.what₂.Word} {θ : ℝ}
    {hT : 0 < Tr D u} {hT' : 0 < Tr D u'} (I : AmpIn large₂ C1 Ca u u' θ hT hT')
    (hok : ∀ τ, LocOk D Ch Cg (I.L τ) (lamSH D.R (D.hc τ)) (kaRe D) (large₂.sc.b ^ Cβ) (kaRe D))
    (hCfac : 0 ≤ Cfac) (hIre : 0 ≤ Ire) (hβ : 0 ≤ Cβ)
    (hNF : ENNReal.ofReal Cfac * ∏ τ, MMv D u u' (I.A τ) (I.sec τ) ≤
      ENNReal.ofReal (large₂.sc.b ^ (Cn * (D.R.m : ℝ) ^ 2 * D.R.f) * Ire)) :
    Formalism.L2.SG.ThmBUse.NormTie (bdOf I.toInputs hok) 1 (Cfac * ∏ τ, (I.K τ * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2))) Cb
      (Real.exp ((max 0 Cb * Cβ + |Ca| + |Cn|) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 5 * D.R.f * Real.log large₂.sc.b) * Ire) := by
  have hb1 : 1 < large₂.sc.b := by unfold Scale.b; exact Real.one_lt_exp_iff.2 (by
    have := large₂.sc.one_lt_alt; unfold Scale.L; exact lt_of_lt_of_le zero_lt_one (Real.one_le_rpow this.le large₂.sc.eps_pos.le))
  have hb0 : 0 < large₂.sc.b := by linarith
  have hlog : 0 ≤ Real.log large₂.sc.b := (Real.log_pos hb1).le
  have hcard : (Fintype.card D.what₂.Tau : ℝ) = D.R.f := by exact_mod_cast card_Tau D
  have hm := m_eq' D
  set c : ℝ := large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hb0 _
  have hK0 : 0 ≤ ∏ τ, I.K τ := Finset.prod_nonneg fun τ _ => (I.hK τ).le
  have hprod : ∏ τ, (I.K τ * c) = (∏ τ, I.K τ) * c ^ Fintype.card D.what₂.Tau := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  set E : ℝ := Real.exp (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 5 * (Fintype.card D.what₂.Tau : ℝ) *
    Real.log (large₂.sc.b ^ Cβ)) with hE
  set B : ℝ := large₂.sc.b ^ (Cn * (D.R.m : ℝ) ^ 2 * D.R.f) with hB
  have hcpow : 0 ≤ c ^ Fintype.card D.what₂.Tau := pow_nonneg hc0.le _
  have hMM := jSqG_le_MM I hok

  have hreal : c ^ Fintype.card D.what₂.Tau * E * B ≤
      Real.exp ((max 0 Cb * Cβ + |Ca| + |Cn|) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 5 * D.R.f * Real.log large₂.sc.b) := by
    rw [hc, hE, hB, Real.log_rpow hb0, Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hb0, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hcard, hm]
    have := expo_le (Real.log large₂.sc.b) (D.R.f : ℝ) (D.R.m : ℝ) Ca Cn Cb Cβ hlog (Nat.cast_nonneg _)
      (by have := D.R.two_le_m; exact_mod_cast (by omega : 1 ≤ D.R.m)) hβ
    nlinarith [this]
  unfold Formalism.L2.SG.ThmBUse.NormTie
  rw [one_mul, hprod, ENNReal.ofReal_mul hCfac, ENNReal.ofReal_mul hK0]
  calc ENNReal.ofReal Cfac * (ENNReal.ofReal (∏ τ, I.K τ) * ENNReal.ofReal (c ^ Fintype.card D.what₂.Tau)) *
        (ENNReal.ofReal E * jSqG D (bdOf I.toInputs hok))
      = ENNReal.ofReal (c ^ Fintype.card D.what₂.Tau) * ENNReal.ofReal E *
          (ENNReal.ofReal Cfac * (ENNReal.ofReal (∏ τ, I.K τ) * jSqG D (bdOf I.toInputs hok))) := by ring
    _ ≤ ENNReal.ofReal (c ^ Fintype.card D.what₂.Tau) * ENNReal.ofReal E *
          (ENNReal.ofReal Cfac * ∏ τ, MMv D u u' (I.A τ) (I.sec τ)) := by gcongr
    _ ≤ ENNReal.ofReal (c ^ Fintype.card D.what₂.Tau) * ENNReal.ofReal E * ENNReal.ofReal (B * Ire) := by gcongr
    _ = ENNReal.ofReal (c ^ Fintype.card D.what₂.Tau * E * B * Ire) := by
        rw [← ENNReal.ofReal_mul hcpow, ← ENNReal.ofReal_mul (mul_nonneg hcpow (Real.exp_pos _).le),
          ← mul_assoc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hreal hIre)
end Formalism.L2.SG.Pf.BDat
