-- Prove2me | solution 1 for GlobalTheory.SW.InvKill.exists_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:38:21.32617+00:00
-- url     : https://prove2.me/submissions/24636ec1-dde9-4640-9078-91b0dcff2fad

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolynomialEqAevalPairingsStatement
import Definitions.hex_38.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivPairingEqZeroOfIsHeatStatement
import Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
import Theorems.hex_3b.hex_fe.Thm_GlobalTheory_SW_InvKill_eval_aeval_lin
import Theorems.hex_f4.hex_3c.Thm_GlobalTheory_SW_InvKill_polyDeriv_bi
import Theorems.hex_07.hex_23.Thm_GlobalTheory_SW_InvKill_exists_absorb
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_SW_InvKill_absorb_invariant
import Theorems.hex_ad.hex_a3.Thm_GlobalTheory_SW_InvKill_dotProduct_act
import Theorems.hex_9a.hex_0f.Thm_GlobalTheory_SW_InvKill_differentiable_gauss
import Theorems.hex_2b.hex_1f.Thm_GlobalTheory_SW_InvKill_gauss_act
import Theorems.hex_ef.hex_0c.Thm_GlobalTheory_SW_InvKill_lift_single_act
import Theorems.hex_16.hex_85.Thm_GlobalTheory_SW_InvKill_invFam_eval
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_49.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_I2_jof_polyDeriv_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.InvKill
noncomputable section
open MvPolynomial
variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] {n r g p q : ℕ}
namespace GlobalTheory.SW.InvKill
theorem _root_.solution (idx : Fin g ≃ T × Fin r) (ρ : Fin q ⊕ Fin p → Fin r)
    (NA NB : T → Bool → Fin r → Fin r → ℂ)
    (hA : ∀ τ i c, NA τ (!i.isLeft) c (ρ i) = 0) (hB : ∀ τ i c, NB τ (!i.isRight) c (ρ i) = 0)
    {P : J → Harm.Poly ℂ T q p (Fin n)} (hP : InvFam P) (c : T → ℂ)
    (M : T → Matrix (Fin r) (Fin r) ℂ) (d : Harm.Var T q p (Fin n) → Fin n → Fin g → ℂ)
    (hd : ∀ t i k, d (t, i, k) = Pi.single k (Pi.single (idx.symm (t, ρ i)) 1)) :
    ∃ R : MvPolynomial (Ell T n r) ℂ,
      (∀ u : T → Matrix (Fin n) (Fin n) ℂ, (∀ t, u t ∈ Matrix.unitaryGroup (Fin n) ℂ) →
        ∀ y, eval (act (uc u) y) R = eval y R) ∧
      ∀ F : (Ell T n r → ℂ) → ℂ, Differentiable ℂ F →
        ∑ j, polyDeriv (P j) d (fun z => polyDeriv (barP (P j)) d (fun w =>
          gauss c M (lift idx NA z + lift idx NB w) * F (lift idx NA z + lift idx NB w)) 0) 0 =
        polyDeriv R (crdDir _) F 0 := by
  obtain ⟨R, hR⟩ := exists_absorb (differentiable_gauss (n := n) c M)
    (∑ j, aeval (fun l => lin (lift idx NA (d l))) (P j) *
      aeval (fun l => lin (lift idx NB (d l))) (barP (P j)))
  refine ⟨R, fun u hu => absorb_invariant (differentiable_gauss c M) hR _ _
    (dotProduct_act (uc u)) (fun y => ?_) (gauss_act c M hu), fun F hF => ?_⟩
  · simp only [map_sum, map_mul, eval_aeval_lin]
    refine invFam_eval hP hu _ _ _ _ (fun t i k => ?_) fun t i k => ?_
    · simp only [hd]
      convert lift_single_act idx NA t (ρ i) _ (hA t i) k (uc u) y
    · simp only [hd]
      convert lift_single_act idx NB t (ρ i) _ (hB t i) k (uc u) y
  · rw [← hR F hF, I2.jof_polyDeriv_sum]
    exact Finset.sum_congr rfl fun j _ =>
      polyDeriv_bi ((differentiable_gauss c M).fun_mul hF) _ _ _ _ _
end GlobalTheory.SW.InvKill
