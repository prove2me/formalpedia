-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.finiteModel_of_heckeEstimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:14.927458+00:00
-- url     : https://prove2.me/submissions/fe14b44e-d105-4fe0-8fde-3c3a240f535e

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_bb.hex_9c.Thm_Formalism_MainNotions_product_first_zeroth_parts_T_ne
import Theorems.hex_9a.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_mem_MramI
import Theorems.hex_7b.hex_ab.Thm_Formalism_MainNotions_product_first_zeroth_parts_ram_of
import Theorems.hex_ec.hex_ee.Thm_Formalism_MainNotions_product_first_zeroth_parts_Gs_apply
import Theorems.hex_f6.hex_01.Thm_Formalism_MainNotions_product_first_zeroth_parts_Gs_GsD
import Theorems.hex_49.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_Gs_ram
import Theorems.hex_96.hex_d3.Thm_Formalism_MainNotions_product_first_zeroth_parts_FF_DGs
import Theorems.hex_24.hex_0b.Thm_Formalism_MainNotions_product_first_zeroth_parts_FF_ram
import Theorems.hex_3a.hex_2e.Thm_Formalism_MainNotions_product_first_zeroth_parts_FF_iso
import Theorems.hex_a0.hex_e0.Thm_Formalism_MainNotions_product_first_zeroth_parts_FFlist
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (hF : FiSt D u) (hM : DiaMul D u) (hX : CrossDia D u) (hU : UnfAll D u)
include hF hM hX hU
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (C : ℝ) (h4 : Conclusion4 D u C) : division_rows_rational_lattice D u := by
  refine ⟨fun i hi v φ hφ => FF_DGs hF hM hX hU hi v hφ, Gs_GsD hM,
    fun i hi v φ hφ => FF_ram hF hM hX hU hi v hφ,
    fun i hi v φ hφ ψ hψ => FF_iso hF hM hX hU hi v hφ hψ, fun i hi φ hφ ψ hψ => ?_, fun i hi v => ?_⟩
  · have h := (FFlist hF hM hX hU hi (Finset.univ : Finset (D.mem u).A.vT).toList φ hφ ψ hψ).2
    rw [Finset.length_toList, Finset.card_univ, (D.mem u).A.card_vT, ← pow_mul, mul_comm (D.R.N i)] at h
    exact h
  · obtain ⟨⟨c, hc, hn, _⟩, hdia, hram⟩ := h4 i hi v
    have hT : (0 : ℝ) < ((D.mem u).A.T : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.pos
    have hc0 : D.what₂.embLL c ≠ 0 := by
      intro h0
      have := hn D.what₂.embLL
      rw [h0, norm_zero] at this
      exact absurd this (Real.rpow_pos_of_pos hT _).ne
    have ha : ((D.mem u).A.T : ℂ) ^ (D.R.N i - 1) ≠ 0 := pow_ne_zero _ (T_ne D u)
    have ha' : ((D.mem u).A.T : ℂ) ^ (D.R.N (i + 1) - 1) ≠ 0 := pow_ne_zero _ (T_ne D u)
    refine ⟨(D.what₂.embLL c * ((D.mem u).A.T : ℂ) ^ (D.R.N i - 1))⁻¹ * ((D.mem u).A.T : ℂ) ^ (D.R.N (i + 1) - 1),
      mul_ne_zero (inv_ne_zero (mul_ne_zero hc0 ha)) ha', fun φ hφ => ?_⟩
    have hi' : i ≤ D.R.m := hi.le
    have hφF := (mem_MramI.mp hφ).1
    have hG := Gs_ram hF hM hX hU hi' v hφ
    have rG := ram_of hF hM hX hU i hi' v _ hG
    have hKφ := hram φ hφ
    have hKG : KT D u i (Gs D u i v φ) = Gs D u (i + 1) v (KT D u i φ) := by
      rw [Gs_apply, Gs_apply, map_sum]
      exact Finset.sum_congr rfl (fun a _ => by rw [map_smul, hdia a φ hφF])
    have hχ := rG.2.1
    have e1 : Uop D u (i + 1) v (KT D u i (Dop D u i v (Gs D u i v φ))) =
        (D.what₂.embLL c * ((D.mem u).A.T : ℂ) ^ (D.R.N i - 1)) • Gs D u (i + 1) v (KT D u i φ) := by
      rw [hc _ (mem_MramI.mp hχ).1, rG.2.2.2.2.2, map_smul, hKG, smul_smul]
    have e2 := (ram_of hF hM hX hU (i + 1) hi v _ (hram _ hχ)).2.2.2.2.1
    rw [e1, map_smul, ← FF_DGs hF hM hX hU hi v hKφ, ← FF_DGs hF hM hX hU hi' v hφ] at e2
    rw [mul_smul, ← e2, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc0 ha), one_smul]
end Formalism.MainNotions.product_first_zeroth_parts
