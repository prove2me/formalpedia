-- Prove2me | solution 1 for GlobalTheory.SepPer.Model.exists_pays
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:51:59.316098+00:00
-- url     : https://prove2.me/submissions/d01e40cc-d678-4aea-b0b1-8f7dbda87158

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowBesZeroE
import Definitions.hex_11.hex_90.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DecayAtOfPos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_06.hex_4b.Thm_GlobalTheory_SplitOffPlaces_sqrt_sq
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.ChainFr GlobalTheory.SepRows Matrix
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.SepPer GlobalTheory.SepPer.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SepPer.Model
theorem _root_.solution (D : D7) (Q : ℝ) : ∃ N, Pays D Q N := by
  set K : ℝ := Real.exp Q * ((D.R.r : ℝ) ^ 2 * Fintype.card D.what₂.Tau * (D.host.g 0 * D.host.g 1 : ℕ) * rdisc D) with hK
  have hK0 : 0 ≤ K := by unfold rdisc at hK; rw [hK]; positivity
  have hm : D.R.m ≠ 0 := by have := D.R.two_le_m; omega
  set t : ℝ := 1 / (2 * (K + 1)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  set s : ℝ := t ^ D.R.m / 2 with hs
  have hs0 : 0 < s := by positivity
  set R : ℝ := 2 * Real.exp (Q + (6 * ((D.R.r : ℝ) + 1) + 9) * Fintype.card D.what₂.Tau) with hR
  have hR0 : 0 < R := by positivity
  have e : s ^ Fintype.card D.what₂.Tau * Real.sqrt (((R + 2) / s ^ Fintype.card D.what₂.Tau) ^ 2) = R + 2 := by
    rw [Real.sqrt_sq (by positivity)]; field_simp
  refine ⟨((R + 2) / s ^ Fintype.card D.what₂.Tau) ^ 2, s, hs0, ?_, ?_, by rw [e]; linarith, by rw [e]; linarith⟩
  · have := pow_le_one₀ ht0.le ht1 (n := D.R.m); rw [hs]; linarith
  · have e2 : (2 * s) ^ ((1 : ℝ) / D.R.m) = t := by
      rw [hs, mul_div_cancel₀ _ (two_ne_zero), one_div, Real.pow_rpow_inv_natCast ht0.le hm]
    rw [e2, ← mul_assoc, ← hK, ht, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
end GlobalTheory.SepPer.Model
