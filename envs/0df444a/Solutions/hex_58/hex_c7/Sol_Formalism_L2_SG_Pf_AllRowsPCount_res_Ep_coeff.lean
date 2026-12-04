-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.res_Ep_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:12:54.039882+00:00
-- url     : https://prove2.me/submissions/9539ee03-301f-4334-b7d7-689051c8d1e8

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_2c.hex_53.Thm_Formalism_L2_SG_Pf_AllRowsPCount_res_coeff
import Theorems.hex_cf.hex_09.Thm_Formalism_L2_SG_Pf_AllRowsPCount_Fv_coeff
import Theorems.hex_71.hex_f1.Thm_Formalism_L2_SG_Pf_AllRowsTr_pA_coeff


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
theorem _root_.solution (a : Sub p) :
    (res (Sub p) (Ep P ψ p)).coeff a = if a ∈ Uj P p then (chij P ψ p a)⁻¹ * cjc p else 0 := by
  rw [res_coeff, Ep, pA_coeff]
  split_ifs with hU
  · have hU' : ∀ kv, p kv → PJ D.R.k (D.R.m / 2 - 1) (cj P (a : G0g D.nd) kv) := hU
    rw [chij, cjc, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun kv _ => ?_
    by_cases hp : p kv
    · rw [if_pos hp, if_pos hp, if_pos hp, Fv_coeff, if_pos (hU' kv hp), div_eq_mul_inv]
    · rw [if_neg hp, if_neg hp, if_neg hp, a.2 kv hp, MonoidAlgebra.coeff_one_one, inv_one, one_mul]
  · have hU' : ¬ ∀ kv, p kv → PJ D.R.k (D.R.m / 2 - 1) (cj P (a : G0g D.nd) kv) := hU
    push_neg at hU'
    obtain ⟨kv, hp, hJ⟩ := hU'
    refine Finset.prod_eq_zero (Finset.mem_univ kv) ?_
    rw [if_pos hp, Fv_coeff, if_neg hJ]
end Formalism.L2.SG.Pf.AllRowsPCount
