-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.conj_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:35:23.588416+00:00
-- url     : https://prove2.me/submissions/5aff3ebc-6cda-4448-a5e1-5dd785f7e414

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
import Theorems.hex_ab.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_G_conjS_gL
import Theorems.hex_21.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Xw_mem
import Theorems.hex_e2.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_frame_memB
import Theorems.hex_e8.hex_f4.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_frame_memB
import Theorems.hex_74.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Xw_rep
import Theorems.hex_d4.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_lvec_NF
import Theorems.hex_94.hex_61.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_letter_rep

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (hTT : 0 ≤ P.TT) (l : ℕ) (j : M.Ty P → SmQ P.r P.TT) (w : List ℝ) (Y s : ℝ) :
    ∃ 𝒵 : Ix (Fin (w.length + 1)) → A P (DQ P), (∀ e, 𝒵 e ∈ NormalFormTwo L (SB L) (w.length + 1) (w.length + 1)) ∧
    ∀ q bi, LE.conjS (baseQ P) (gL P l L w Y) (Xw P l L (ju P j) w) s q bi =
      evQ P (actA P (𝒵 (ixOf P (w.length + 1) bi).1) j (ixOf P (w.length + 1) bi).2) q := by
  obtain ⟨𝒳, h1, h2⟩ := Xw_rep hL hLaw l j w
  have hE : (frW P l L w).ee (Y : ℂ) ∈ UB L (Fin w.length) := (frame_memB hL hLaw l (wordP w)).1 (Y : ℂ)
  refine ⟨lvec L ((Y : ℂ) + s) ((Y : ℂ) + s) ((frW P l L w).ee (Y : ℂ)) 𝒳,
    lvec_NF hL hLaw _ _ _ hE 𝒳 h1, fun q bi => ?_⟩
  obtain ⟨b, i⟩ := bi
  rw [G.conjS_gL P hTT hL w Y s _ (G.Xw_mem P l L j w) q b i]
  exact letter_rep hL hLaw _ _ _ 𝒳 j _ h2 q b i
end Formalism.FourierDecayAlt.P.MAx3.I4
