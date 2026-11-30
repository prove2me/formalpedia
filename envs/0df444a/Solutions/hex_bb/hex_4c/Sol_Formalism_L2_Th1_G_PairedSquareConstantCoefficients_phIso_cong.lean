-- Prove2me | solution 1 for Formalism.L2.Th1.G.PairedSquareConstantCoefficients.phIso_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:23:18.31595+00:00
-- url     : https://prove2.me/submissions/3389c64e-d72e-4fc9-9bb5-9f5dc105f29a

import Definitions.hex_8a.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementS
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_63.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ConstantCoeffCMulSqSum
import Theorems.hex_0c.hex_40.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_isPt_X
import Theorems.hex_59.hex_ed.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_biadd_formal_mul_zero
import Theorems.hex_09.hex_84.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_flin_reindex
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a3.hex_d0.Thm_Formalism_L2_Th1_C_Pts_isPt_X
import Theorems.hex_d0.hex_b9.Thm_Formalism_L2_Th1_C_gramFormula
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
variable {K : Type} [Field K]
variable [CharZero K]
namespace Formalism.L2.Th1.G.PairedSquareConstantCoefficients
theorem _root_.solution (R : Subring K) {l linv ph : PowerSeries K} (hF : Frame R l linv ph)
    (h1 : F1 R l linv ph) {O : Type} [CommRing O] [StarRing O] (τ : O →+* K)
    (hE : ∀ α, EndInt R l linv (τ α)) (hB : ∀ z : O, star z = z → IsBinomScalar R (τ z))
    (hN : ∀ α : O, PhNormAt R l linv ph (τ α) (τ (star α)))
    (hA : ∀ α : O, AdjAt R l linv ph (τ α) (τ (star α)))
    {m ν : Type} [Fintype m] [Fintype ν] [DecidableEq ν] (g : ν → O) (δ : m → ν → O)
    (hδ : ∀ a b, ∑ i, star (δ i a) * δ i b = if a = b then g a else 0) :
    Cong R (phIso τ l linv ph δ) (phSum (fun a => τ (g a)) ph) := by
  have e : ν ≃ Fin (Fintype.card ν) := Fintype.equivFin ν
  have key := gramFormula K R l linv ph hF O τ hE hB h1 hN hA m (Fintype.card ν)
    (fun i j => δ i (e.symm j)) ν (fun j => MvPowerSeries.X (e.symm j)) (fun j => isPt_X R _)
  have e1 : (∑ i, PowerSeries.subst (flin l linv (fun j => τ (δ i (e.symm j)))
      (fun j => (MvPowerSeries.X (e.symm j) : MvPowerSeries ν K))) ph) = phIso τ l linv ph δ := by
    unfold phIso
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [flin_reindex l linv e.symm (fun a => τ (δ i a)) (fun a => MvPowerSeries.X a)]
  have e2 : (∑ j, τ (∑ i, star (δ i (e.symm j)) * δ i (e.symm j)) •
      PowerSeries.subst (MvPowerSeries.X (e.symm j) : MvPowerSeries ν K) ph) =
      phSum (fun a => τ (g a)) ph := by
    unfold phSum
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hδ, if_pos rfl]
  have e3 : (∑ j, ∑ j' ∈ Finset.univ.filter (fun j' => j < j'),
      be0 l linv ph (fmul l linv (τ (∑ i, star (δ i (e.symm j')) * δ i (e.symm j)))
        (MvPowerSeries.X (e.symm j) : MvPowerSeries ν K)) (MvPowerSeries.X (e.symm j'))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' hj' => ?_
    have hne : e.symm j' ≠ e.symm j := fun hh =>
      (ne_of_gt (Finset.mem_filter.1 hj').2) (e.symm.injective hh)
    rw [hδ, if_neg hne, map_zero]
    exact biadd_formal_mul_zero hF.1 hF.2.2 _ (MvPowerSeries.constantCoeff_X _)
  rw [e1, e2, e3, add_zero] at key
  exact key
end Formalism.L2.Th1.G.PairedSquareConstantCoefficients
