-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.CapPs.cap_conj_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:50.10352+00:00
-- url     : https://prove2.me/submissions/8ce92eab-4444-4386-ac64-51f9964f572f

import Definitions.hex_4b.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiCapelliStatement
import Definitions.hex_67.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CapPhi
import Definitions.hex_b0.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ProdOfFnSmul
import Definitions.hex_d6.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasPsA
import Definitions.hex_f9.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPsB
import Definitions.hex_f5.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ChainHSlice
import Theorems.hex_a2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_qdet_conj
import Theorems.hex_66.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_qdet_eq_gen
import Theorems.hex_f9.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_isGlRep_iff_glRelR
import Theorems.hex_05.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapAd_capelliC_ad
import Theorems.hex_9b.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_isGlRep_negE
import Theorems.hex_4e.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_negE_apply
import Theorems.hex_10.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_phiS_eqOn
import Theorems.hex_59.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPhi_qdet_eq
import Theorems.hex_22.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CasPsA_conj_single_eq
import Theorems.hex_b1.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_congr
import Theorems.hex_df.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_smulX
import Theorems.hex_76.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_sumX
import Theorems.hex_81.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_S7_cap_phiM
import Theorems.hex_cf.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_lhol_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.S7.CapPs
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ
local notation "𝕋" => Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ} [CompactSpace (KG ε)]
namespace ReciprocityTheory.ChartRestriction.DS.S7.CapPs
theorem _root_.solution (μ : Fin n → ℤ) (lam : Fin n → ℝ) (hμ : IsMu lam μ) (Y : ℂ) (A B : 𝕄) (hAB : A * B = 1)
    (hBA : B * A = 1) {z : 𝕄} (hz : A * z * B ∈ OmegaSet n) :
    Formalism.QuantumDeterminants.qdetOp negL (Y + ((n : ℂ) - 1) / 2) (fun y => PhiM μ (A * y * B)) z =
      Formalism.QuantumDeterminants.capP (fun s => (lam s : ℂ)) Y * PhiM μ (A * z * B) := by
  have hA : ∀ a b (F : 𝕄 → ℂ) (G : smoothS n), Set.EqOn F G (OmegaSet n) →
      Set.EqOn ((fun a b (G : 𝕄 → ℂ) => fun w => -Lhol (A * Matrix.single a b 1 * B) G w) a b F)
        (((∑ c, ∑ d, (A c a * B b d) • CapPhi.negE c d : Module.End ℂ (smoothS n)) G : smoothS n) : 𝕄 → ℂ)
        (OmegaSet n) := by
    intro a b F G h w hw
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, CapPhi.negE_apply _ _ _ hw]
    rw [lhol_congr h hw, CasPsA.conj_single_eq, GPs.lhol_sumX]
    simp only [GPs.lhol_sumX, GPs.lhol_smulX, Finset.sum_neg_distrib, smul_neg]
  rw [qdet_conj A B hAB hBA, qdet_eq_gen _ _ hA _ _ _ (CapPhi.phiS_eqOn μ) hz,
    CapAd.capelliC_ad _ ((isGlRep_iff_glRelR _).mp CapPhi.isGlRep_negE) A B hBA hAB,
    ← CapPhi.qdet_eq _ _ _ (CapPhi.phiS_eqOn μ) hz, cap_phiM μ lam hμ Y hz]
end ReciprocityTheory.ChartRestriction.DS.S7.CapPs
