-- Prove2me | solution 1 for GlobalTheory.T.det_flagTangentConjugateMatrixChange_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:27:55.542065+00:00
-- url     : https://prove2.me/submissions/ccc100ee-73cc-4066-af67-7b0db8afbea7

import Mathlib
import Definitions.hex_af.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFlagTangentConjugateMatrixChangeEqOne
import Mathlib
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
import Definitions.hex_ea.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFlagTangentConjugateMatrixChangeEqOneStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_0a.hex_de.Thm_GlobalTheory_KSChgDet_det_ksChg_eq_one
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} (K : Type) [Field K] (g : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) K), (∀ σ, (g σ).det = 1) → ∀ (o : Fin Dw.dim ≃ HIx Dw (psiSet H)), (Matrix.of fun i j => FlagTan.ksChg (psiSet H) g ((Pi.single (o j) 1 : HIx Dw (psiSet H) → K)) (o i)).det = 1 := by
  first | exact @GlobalTheory.KSChgDet.det_ksChg_eq_one | exact GlobalTheory.KSChgDet.det_ksChg_eq_one | (intros; apply GlobalTheory.KSChgDet.det_ksChg_eq_one <;> assumption)
end _root_.GlobalTheory.T
