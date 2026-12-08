-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitIso.glSplit_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:19:42.652554+00:00
-- url     : https://prove2.me/submissions/cd3d5039-e645-41c9-ba0e-521916b3ee44

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_3e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteConjugacyExists
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_ce.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G8FiniteAuxiliaryStatement
import Definitions.hex_b3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonInert
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_53.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatement
import Theorems.hex_7c.hex_fb.Thm_GlobalTheory_CompanionTheory_SplitIso_map_thetaGL_comp
import Theorems.hex_28.hex_76.Thm_GlobalTheory_CompanionTheory_SplitIso_glSplit_fst
import Theorems.hex_f8.hex_4e.Thm_GlobalTheory_CompanionTheory_SplitIso_glSplit_snd
import Theorems.hex_fb.hex_22.Thm_GlobalTheory_CompanionTheory_SplitIso_eval_comp_cjv
import Theorems.hex_f2.hex_c7.Thm_GlobalTheory_CompanionTheory_SplitIso_evb_comp_cjv
import Theorems.hex_00.hex_df.Thm_Formalism_UG_Final_SplitIso
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitIso
open GlobalTheory.SplitPts GlobalTheory.CompanionTheory.CjEx GlobalTheory.CompanionTheory.EulerV
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {v : PlF E}
namespace GlobalTheory.CompanionTheory.SplitIso
theorem _root_.solution (hC : CjEx) (n : ℕ) {w : Above v} (hs : IsSplitAt w.1) (g : GL (Fin n) (Av v)) :
    glSplit n w hs (thetaGL n (cjv v) g) =
      (thetaGL n (RingHom.id _) (glSplit n w hs g).2, thetaGL n (RingHom.id _) (glSplit n w hs g).1) := by
  refine Prod.ext ?_ ?_
  · show (glSplit n w hs (thetaGL n (cjv v) g)).1 = thetaGL n (RingHom.id _) (glSplit n w hs g).2
    rw [glSplit_fst, glSplit_snd, ev, map_thetaGL_comp, eval_comp_cjv hC hs]
  · show (glSplit n w hs (thetaGL n (cjv v) g)).2 = thetaGL n (RingHom.id _) (glSplit n w hs g).1
    rw [glSplit_fst, glSplit_snd, ev, map_thetaGL_comp, evb_comp_cjv hC hs]
end GlobalTheory.CompanionTheory.SplitIso
