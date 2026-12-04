-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.cutRed_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:04:14.644968+00:00
-- url     : https://prove2.me/submissions/148ee500-37bd-4598-9acd-a855c29d1205

import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Theorems.hex_7c.hex_9f.Thm_PositivityTheory_Rg_BcB_E1_img_top
import Theorems.hex_0c.hex_20.Thm_PositivityTheory_Rg_BcB_E1_img_img_inv
import Theorems.hex_51.hex_12.Thm_PositivityTheory_Rg_BcB_E1_finrank_img
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB.D1
open GroundTheory.Automorphic.Reduction
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution (h1 : DegRat) (h2 : CellCover) (h3 : CutBox) (h4 : RedBasic) (h5 : RedCell) : CutRed := by
  intro E _ _ _ n
  obtain ⟨Ω₀, hΩ, hc⟩ := h2 E n
  obtain ⟨C, hC0, hC⟩ := h3 E n Ω₀ hΩ
  obtain ⟨C', hC0', hC'⟩ := h5 E n Ω₀ hΩ
  refine ⟨C' * (1 + C * (2 * n + 1)), by positivity, fun τ hτ g hg => ?_⟩
  obtain ⟨γ, m, o, ho, e⟩ := hc g
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have a := hC (fun i => (m i : ℝ)) o ho ((2 * n + 1) * τ) (by positivity) (fun W hW => by
    rw [← e, ← img_img_inv γ W, h1]
    refine (hg.1 _).trans ?_
    rw [finrank_img, hW, prof]
    push_cast
    nlinarith) (by
    rw [← e, ← img_top γ, h1]
    nlinarith [hg.2])
  rw [← (h4 E n).1 γ g, e]
  refine (hC' _ o ho).2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0'
  have : 0 ≤ C * n := by positivity
  nlinarith
end PositivityTheory.Rg.BcB.E1
