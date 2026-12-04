-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BDat.jointAmplitude_bound_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:36:31.768275+00:00
-- url     : https://prove2.me/submissions/6f2840b4-bf58-449b-9190-db0c6ba0be5a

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
import Theorems.hex_1b.hex_c5.Thm_Formalism_L2_SG_Pf_BDat_orbSqO_le_bdOf
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_fe.hex_b5.Thm_Formalism_L2_SG_Pf_WFL_CayPair_PB
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.QuantumDeterminants
variable {D : D7}
namespace Formalism.L2.SG.Pf.BDat
theorem _root_.solution {τ₀ Rw I₀ H H₁ : Type} [Fintype I₀] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : Formalism.FourierDecayAlt.PB.Terms τ₀ Rw I₀ H H₁)
    {Cl Nu : Type} (N : Formalism.FourierDecayAlt.PN.NGData τ₀ D.host.E D.R.rS Cl Nu) {large₂ : SizeData₂ D} {C1 Ca Ch Cg b : ℝ}
    {u u' : D.what₂.Word} {θ : ℝ} {hT : 0 < Tr D u} {hT' : 0 < Tr D u'} (I : AmpIn large₂ C1 Ca u u' θ hT hT')
    (hok : ∀ τ, LocOk D Ch Cg (I.L τ) (lamSH D.R (D.hc τ)) (kaRe D) b (kaRe D))
    (hka : 0 < Formalism.MainNotions.S.Bridge.kaS D) {Cfac : ℝ} (hCfac : 0 ≤ Cfac)
    (hF : JointAmplitudeFactorization X N large₂ C1 I.W I.A (D.mem u).A.T (D.mem u').A.T Cfac) :
    Formalism.L2.SG.ThmBUse.JacobianSquareDominatedAtPoints X N (bdOf I.toInputs hok)
      (Cfac * ∏ τ, (I.K τ * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2))) := by
  intro γ w hγ hw hb
  rcases le_or_gt (N.jacobianSquareBound γ) 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0]; exact bot_le
  obtain ⟨g, p, θ', νR, hloc, hJ2⟩ := hF γ w hγ hw hb h0
  have hc : ∀ τ, 0 ≤ I.K τ * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2) := fun τ =>
    mul_nonneg (I.hK τ).le (Real.rpow_nonneg (by have := large₂.sc.one_lt_alt; unfold Scale.b; positivity) _)
  have hplace : ∀ τ, ENNReal.ofReal (hsNormSq ((I.A τ).J (νR τ) (g τ))) ≤
      ENNReal.ofReal (I.K τ * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2)) *
        orbSq ((bdOf I.toInputs hok).L τ) ((bdOf I.toInputs hok).f τ) (ptLoc D τ w) := by
    intro τ
    obtain ⟨h1, h2, h3, h4⟩ := hloc τ
    refine (I.hJ τ (g τ) (p τ) h1 (θ' τ) h2 (νR τ) h3).trans ?_
    rw [← h4]
    gcongr
    exact orbSqO_le_bdOf I.toInputs hok hka τ (p τ)
  calc ENNReal.ofReal (N.jacobianSquareBound γ) ≤ ENNReal.ofReal Cfac * ∏ τ, ENNReal.ofReal (hsNormSq ((I.A τ).J (νR τ) (g τ))) := hJ2
    _ ≤ ENNReal.ofReal Cfac * ∏ τ, (ENNReal.ofReal (I.K τ * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2)) *
          orbSq ((bdOf I.toInputs hok).L τ) ((bdOf I.toInputs hok).f τ) (ptLoc D τ w)) := by
        gcongr with τ
        exact hplace τ
    _ = ENNReal.ofReal (Cfac * ∏ τ, (I.K τ * large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2))) * JSq D (bdOf I.toInputs hok) w := by
        rw [Finset.prod_mul_distrib, ENNReal.ofReal_mul hCfac, ENNReal.ofReal_prod_of_nonneg (fun τ _ => hc τ), mul_assoc]
        rfl
end Formalism.L2.SG.Pf.BDat
