-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.FTH.ftLoc_eq_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T10:48:56.824321+00:00
-- url     : https://prove2.me/submissions/653863a0-7d16-4688-85b8-2e313d6f3040

import Definitions.hex_d9.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousBw
import Definitions.hex_3e.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FtLocEqKer
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open Formalism.IndefR.Eqv (psiT eq_thetaC)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.FTH
open PositivityTheory.Rg.Sw.Glob.FTP
open Classical
variable {D : D7} {n m : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.FTH
theorem _root_.solution (ε : Fin m → Bool) (t : ℝ) (f : (Fin m → Fin n → ℂ) → ℂ) (v : Fin m → Fin n → ℂ) :
    ftLoc ε t f v = ∫ u, f u * ker ε t v u := rfl
end PositivityTheory.Rg.Sw.Glob.FTH
