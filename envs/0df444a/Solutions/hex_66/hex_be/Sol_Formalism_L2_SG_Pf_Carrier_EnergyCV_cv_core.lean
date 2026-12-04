-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyCV.cv_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:17:24.917363+00:00
-- url     : https://prove2.me/submissions/f196931b-cb67-42d2-9898-8297086b3851

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
import Theorems.hex_42.hex_4b.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_kapC_nonneg
import Theorems.hex_0c.hex_99.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_ae_weight
import Theorems.hex_c8.hex_4d.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_phiE_apply
import Theorems.hex_28.hex_73.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_map_phiE
import Theorems.hex_b6.hex_06.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_const_eq
import Theorems.hex_7e.hex_2c.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_goodC_meas
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open scoped ENNReal NNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyCV
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
  Formalism.L2.SG.Pf.Carrier.EnergyPlace
namespace Formalism.L2.SG.Pf.Carrier.EnergyCV
theorem _root_.solution {r : ℕ} (k : ℕ) (hk : 1 ≤ k) (T T' : ℝ) (lam : Fin r → ℝ) (hlam : ∀ a, 0 < lam a)
    (F : (Fin r → ℂ) × ℂ → ℝ) :
    ∫⁻ c in GoodC (r := r) T T',
        ENNReal.ofReal (Gv T T' (Matrix.diagonal c) ^ (k - 1) * JacV (Matrix.diagonal c) * F (phiC lam c))
        ∂(dcC (r := r)) =
      ENNReal.ofReal (2 ^ (r + 1) * ∏ a : Fin r, (lam a ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 1)))⁻¹) *
        ∫⁻ q, ENNReal.ofReal (Formalism.QuantumDeterminants.bcWeight k r T T' q * F q) := by
  rw [← lintegral_indicator (goodC_meas T T'), lintegral_congr_ae (ae_weight k hk T T' lam hlam F)]
  have hfun : (fun c => ENNReal.ofReal (kapC k lam * (Formalism.QuantumDeterminants.bcWeight k r T T' (phiC lam c) * F (phiC lam c)))) =
      fun c => (fun q => ENNReal.ofReal (kapC k lam * (Formalism.QuantumDeterminants.bcWeight k r T T' q * F q))) (PhiE lam hlam c) := by
    funext c
    rw [phiE_apply]
  rw [hfun, ← lintegral_map_equiv (fun q => ENNReal.ofReal (kapC k lam * (Formalism.QuantumDeterminants.bcWeight k r T T' q * F q)))
    (PhiE lam hlam), map_phiE, lintegral_smul_measure]
  simp_rw [ENNReal.ofReal_mul (kapC_nonneg k lam hlam)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [show (∏ i, (cN lam i : ℝ≥0∞)) = ENNReal.ofReal (∏ i, 2 * ((muS lam i) ^ 2)⁻¹) from by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by have := muS_pos lam hlam i; positivity)]; rfl,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => by have := muS_pos lam hlam i; positivity),
    const_eq k lam hlam]
end Formalism.L2.SG.Pf.Carrier.EnergyCV
