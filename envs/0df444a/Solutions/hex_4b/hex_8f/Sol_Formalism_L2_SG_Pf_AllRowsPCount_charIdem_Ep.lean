-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.charIdem_Ep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:31.94829+00:00
-- url     : https://prove2.me/submissions/634d5d7c-569f-4f9c-ae81-51986b5ffcea

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_e6.hex_74.Thm_Formalism_L2_SG_Pf_AllRowsPCount_chij_mul
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_SG_Pf_AllRowsPCount_chij_norm
import Theorems.hex_54.hex_5d.Thm_Formalism_L2_SG_Pf_AllRowsPCount_cjc_ne
import Theorems.hex_58.hex_c7.Thm_Formalism_L2_SG_Pf_AllRowsPCount_res_Ep_coeff
import Theorems.hex_bc.hex_3d.Thm_Formalism_L2_SG_Pf_AllRowsPCount_chij_one
import Theorems.hex_65.hex_8d.Thm_Formalism_L2_SG_Pf_AllRowsPCount_res_Ep_idem
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_fe.hex_c6.Thm_PI_ScRefExists_ApP_inv_mem
import Theorems.hex_0d.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_inv_mem
import Theorems.hex_87.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_mul_inv
import Theorems.hex_0f.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_inv_mem
import Theorems.hex_14.hex_0f.Thm_WlocSk_Grp_inv_mem
import Theorems.hex_1a.hex_c9.Thm_WlocSk_Grp_mul_inv
import Theorems.hex_c0.hex_26.Thm_WlocSk_Grp_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
  (p : (Σ k : Fin 2, D.nd.PlG k) → Prop)
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution : Formalism.MainNotions.S.IsCharIdemFin (res (Sub p) (Ep P ψ p)) := by
  have hcoef := res_Ep_coeff P ψ p
  have hc0 := cjc_ne (D := D) p

  have hχinv : ∀ x ∈ Uj P p, (chij P ψ p ((x : Sub p) : G0g D.nd))⁻¹ *
      (chij P ψ p (((x⁻¹ : Sub p)) : G0g D.nd))⁻¹ = 1 := by
    intro x hx
    rw [← mul_inv, ← chij_mul P ψ p _ _ hx ((Uj P p).inv_mem hx), Subgroup.coe_inv, mul_inv_cancel, chij_one,
      inv_one]
  have hterm : ∀ x : Sub p, (res (Sub p) (Ep P ψ p)).coeff x * (res (Sub p) (Ep P ψ p)).coeff (x⁻¹ * 1) =
      if x ∈ Uj P p then cjc p * cjc p else 0 := by
    intro x
    rw [mul_one, hcoef, hcoef]
    by_cases hx : x ∈ Uj P p
    · rw [if_pos hx, if_pos ((Uj P p).inv_mem hx), if_pos hx]
      calc (chij P ψ p ((x : Sub p) : G0g D.nd))⁻¹ * cjc p * ((chij P ψ p ((x⁻¹ : Sub p) : G0g D.nd))⁻¹ * cjc p)
          = ((chij P ψ p ((x : Sub p) : G0g D.nd))⁻¹ * (chij P ψ p ((x⁻¹ : Sub p) : G0g D.nd))⁻¹) *
            (cjc p * cjc p) := by ring
        _ = cjc p * cjc p := by rw [hχinv x hx, one_mul]
    · rw [if_neg hx, if_neg hx, zero_mul]

  have hsum : (res (Sub p) (Ep P ψ p) * res (Sub p) (Ep P ψ p)).coeff 1 =
      cjc p * cjc p * (Nat.card (Uj P p) : ℂ) := by
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
      Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : (res (Sub p) (Ep P ψ p)).coeff 1 = cjc p := by
    rw [hcoef, if_pos (Uj P p).one_mem, Subgroup.coe_one, chij_one, inv_one, one_mul]
  have hc : cjc p * (Nat.card (Uj P p) : ℂ) = 1 := by
    have h := congrArg (fun f => MonoidAlgebra.coeff f 1) (res_Ep_idem P ψ p)
    rw [hsum, h1] at h
    exact mul_left_cancel₀ hc0 (by rw [mul_one, ← mul_assoc, h])
  refine ⟨Uj P p, fun a => chij P ψ p a, fun a ha b hb => ?_, fun a _ => chij_norm P ψ p a, fun a => ?_⟩
  · show chij P ψ p ((a * b : Sub p) : G0g D.nd) = _
    rw [Subgroup.coe_mul]
    exact chij_mul P ψ p a b ha hb
  · rw [hcoef]
    split_ifs
    · rw [div_eq_mul_inv, eq_inv_of_mul_eq_one_left hc]
    · rfl
end Formalism.L2.SG.Pf.AllRowsPCount
