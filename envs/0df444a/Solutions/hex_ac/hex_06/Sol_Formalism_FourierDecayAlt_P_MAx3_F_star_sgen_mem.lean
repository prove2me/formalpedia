-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.star_sgen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:10:26.6775+00:00
-- url     : https://prove2.me/submissions/14dab291-2478-4499-b2d2-c1e176d49f09

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_fd.hex_bd.Thm_Formalism_FourierDecayAlt_P_MAx3_F_star_sc
import Theorems.hex_49.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx3_F_star_pP
import Theorems.hex_49.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx3_F_star_pbP
import Theorems.hex_9a.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx1_star_sc
import Theorems.hex_cb.hex_e6.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_star_sc
import Theorems.hex_45.hex_97.Thm_Formalism_FourierDecayAlt_P_Mx1_star_sc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
variable (P : M.Par) (D : DAlg P.r)
variable {P D}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution {L : LevelData (A P D) P.r} (hL : IsModelLevel P D L) :
    ∀ y ∈ sgen P D L, star y ∈ Algebra.adjoin ℂ (sgen P D L) := by
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, -⟩ := hL
  have hs : ∀ y ∈ sgen P D L, y ∈ Algebra.adjoin ℂ (sgen P D L) := fun y hy => Algebra.subset_adjoin hy
  rintro y (((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩)
  · have : star (L.p l) = -(L.pb l) := by
      rw [hp, hpb]; show star (sc P D (D.pP l)) = -sc P D (D.pbP l)
      rw [star_sc, star_pP]; unfold sc; simp
    rw [this]; exact neg_mem (hs _ (by simp [sgen]))
  · have : star (L.c l) = L.cb l := by
      rw [hc, hcb]; show star (sc P D (D.cP l)) = sc P D (D.cbP l); rw [star_sc]; rfl
    rw [this]; exact hs _ (by simp [sgen])
  · have : star (L.ci l) = L.cbi l := by
      rw [hci, hcbi]; show star (sc P D (D.ciP l)) = sc P D (D.cbiP l); rw [star_sc]; rfl
    rw [this]; exact hs _ (by simp [sgen])
  · have : star (L.pb l) = -(L.p l) := by
      rw [hp, hpb]; show star (sc P D (D.pbP l)) = -sc P D (D.pP l)
      rw [star_sc, star_pbP]; unfold sc; simp
    rw [this]; exact neg_mem (hs _ (by simp [sgen]))
  · have : star (L.cb l) = L.c l := by
      rw [hc, hcb]; show star (sc P D (D.cbP l)) = sc P D (D.cP l); rw [star_sc]; rfl
    rw [this]; exact hs _ (by simp [sgen])
  · have : star (L.cbi l) = L.ci l := by
      rw [hci, hcbi]; show star (sc P D (D.cbiP l)) = sc P D (D.ciP l); rw [star_sc]; rfl
    rw [this]; exact hs _ (by simp [sgen])
end Formalism.FourierDecayAlt.P.MAx3.F
