-- Prove2me | solution 1 for GlobalTheory.Unf.FB.UniRad.psiBes_eq_psiUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:58:42.167622+00:00
-- url     : https://prove2.me/submissions/a757f37d-8794-4d4e-9e0c-ede97e2c5640

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_aa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentRadicalSurjectsUnitriangularCharact
import Theorems.hex_e3.hex_ee.Thm_GlobalTheory_Unf_FB_UniRad_besselAnisotropicEmbedding_fixes_basePoint
import Theorems.hex_74.hex_84.Thm_GlobalTheory_Unf_FB_UniRad_simpleSum_eq_upSum
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.Unf.FB.UniRad
variable {D : D7} {σ : ℕ} (B : BesLev D σ)
namespace GlobalTheory.Unf.FB.UniRad
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {n : GA D B.V} (h : GA D B.A) (u : UX D (σ + 1))
    (e : mt B.V (n * embA B.d B.o h) ⬝ x0 B = x0 B ⬝ u.1.1) :
    psiBes ψ B.d 1 (vecB B.o B.ζ) n = psiUni ψ u.1 := by
  rw [mt_mul, Matrix.mul_assoc, besselAnisotropicEmbedding_fixes_basePoint] at e
  rw [psiBes, simpleSum_eq_upSum B e, map_one, one_mul, psiUni]
end GlobalTheory.Unf.FB.UniRad
