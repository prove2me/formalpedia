-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_specFirst_eq_zero_iff_daad34c39e31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:28:20.505799+00:00
-- url     : https://prove2.me/submissions/2f8909cd-486a-421a-b72f-a9502e87f57a

import Mathlib
import Definitions.hex_5c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ComplexFibreIdealBot
import Definitions.hex_de.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Characterised
import Definitions.hex_53.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsIncIdealNeBotDim
import Definitions.hex_fb.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PSpecFirstMemIncIdeal
import Definitions.hex_bb.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_AevalGenericIdealIff
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Theorems.hex_be.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExtend_proof_14040d77a0cf
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5
import Theorems.hex_78.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ComplexChowFormToChowForm_proof_775875bd000c
import Theorems.hex_8a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreIdeal_proof_d302268479b9
import Theorems.hex_ea.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_specFirst_eq_27ac14c10d3e
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_49.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_SpecFirstMemIncIdeal_proof_7bce0fa7429b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open GroundTheory.Heights₂.Heights.ComplexFibreCycle
namespace GroundTheory.Heights₂.Heights.ComplexFibreCycle
theorem _root_.solution (hNe : SpecFirstNe.Statement) (hBot : IncIdealNeBotDim.Statement)
    (hDim : ConeDimOfChowForm.Statement) {n e : ℕ} {W : Ideal (MvPolynomial (Fin n) ℂ)}
    {g : MvPolynomial (Fin (e + 1) × Fin n) ℂ} (hW : IsProjPrime W) (hg : IsChowForm W (e + 1) g)
    (u : Fin n → ℂ) : IndefiniteRowSideFullHecke.ArithBezout.specFirst u g = 0 ↔ linForm u ∈ W := by
  rw [← ObjectsChow.specFirst_eq]
  constructor
  · intro h
    by_contra hu
    exact hNe ℂ n e W g u hW hg hu h
  · intro hu
    have hbot : incIdeal W e = ⊥ := by
      by_contra hne
      have h1 := hBot ℂ n e W hW hne
      rw [hDim ℂ n (e + 1) W g hW hg] at h1
      have h2 : ((e + 1 : ℕ) : ℕ∞) ≤ ((e : ℕ) : ℕ∞) := by exact_mod_cast h1
      have h3 : e + 1 ≤ e := by exact_mod_cast h2
      omega
    have h := SpecFirstMemIncIdeal.proof ℂ n e W W g u hg le_rfl hu
    rwa [hbot, Ideal.mem_bot] at h
end GroundTheory.Heights₂.Heights.ComplexFibreCycle
