-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelConj.pj_mul_pj_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:36:14.206271+00:00
-- url     : https://prove2.me/submissions/189a3cf5-37ce-45f6-8458-b77a964660d7

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
import Theorems.hex_f6.hex_40.Thm_GlobalTheory_CompanionTheory_SiegelConj_pr_mul_pr_eq_zero
import Theorems.hex_e3.hex_70.Thm_GlobalTheory_CompanionTheory_SiegelConj_par_data
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_4a.hex_2a.Thm_PositivityTheory_ThKEst_Sieg_realAd_inf
import Theorems.hex_07.hex_16.Thm_PositivityTheory_ThKEst_Sieg_realAd_snd
import Theorems.hex_3b.hex_fa.Thm_PositivityTheory_ThKR_fr_adMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelConj
open GlobalTheory.Orb (archMat archMat_apply archMat_eq_archEquiv)
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' realAd_inf realAd_snd)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (realAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.SiegelConj
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {p : GAd σ J}
    (hp : p ∈ minPar σ J X) {α β : Idx r} (hr : rk β < rk α) :
    Pj σ J X Y α * (matHom _ σ J p).1 * Pj σ J X Y β = 0 := by
  obtain ⟨B, L, h1, h2, h3, h4⟩ := par_data h hJ hW hp
  have hfr := fr_adMat h hJ hW
  exact pr_mul_pr_eq_zero hfr.xx hfr.yx hfr.xy h1 h2 h3 h4 hr
end GlobalTheory.CompanionTheory.SiegelConj
