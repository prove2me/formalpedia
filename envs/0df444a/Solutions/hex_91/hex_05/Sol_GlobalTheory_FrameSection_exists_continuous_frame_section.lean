-- Prove2me | solution 1 for GlobalTheory.FrameSection.exists_continuous_frame_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:40:15.557474+00:00
-- url     : https://prove2.me/submissions/67d80239-407d-487e-8048-83f0e18acb41

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
import Definitions.hex_da.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousFrameSection
import Theorems.hex_6f.hex_d5.Thm_GlobalTheory_FrameSection_sec_spec
import Theorems.hex_44.hex_f0.Thm_GlobalTheory_FrameSection_secMat_cont
import Theorems.hex_2e.hex_9c.Thm_GlobalTheory_FrameSection_ptMatN_bigPt_eq
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open GlobalTheory GlobalTheory.FrameSection
variable {k r : ℕ}
namespace GlobalTheory.FrameSection
theorem _root_.solution :
    ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
      [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
      (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r), D.IsBaseFrame Bs ν' m₀ →
      ∃ γ : (Fin (r + 1) → ℂ) → B.Mat k r,
        ContinuousOn γ {c | (∀ a, c a ≠ 0) ∧ Tz k r Bs.z * Tz k r Bs.z' < Complex.normSq (c (Fin.last r))} ∧
        ∀ c : Fin (r + 1) → ℂ, (∀ a, c a ≠ 0) → Tz k r Bs.z * Tz k r Bs.z' < Complex.normSq (c (Fin.last r)) →
          γ c ∈ B.GV k r ∧ Zhat k r Bs.z Bs.z' (γ c) = D.ptMatN (TBB.bigPt r c) (r + 1) ∧
            D.IsDFrame Bs ν' m₀ (γ c) := by
  intro k r Wp Wq _ _ _ _ _ _ Bs ν' m₀ hbase
  refine ⟨secMat k r Bs.z Bs.z' ν' m₀ 1, (secMat_cont ν' Bs.T_pos Bs.T'_pos m₀ 1).mono fun c hc => hc.1, ?_⟩
  intro c hc hG
  rw [ptMatN_bigPt_eq]
  exact sec_spec Bs ν' m₀ hbase 1 c hc rfl hG
end GlobalTheory.FrameSection
