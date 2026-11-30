-- Prove2me | solution 1 for GlobalTheory.CycRoots.ev_act_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:44:52.016286+00:00
-- url     : https://prove2.me/submissions/4bfba400-eff4-4d72-a9a7-7781a383649f

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCosetRepresentativesOfFiniteSubgroupPadicIStatement
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
import Theorems.hex_8b.hex_69.Thm_GlobalTheory_CycFr_act_X
import Theorems.hex_d2.hex_db.Thm_GlobalTheory_CycFr_bin_nat
import Theorems.hex_8b.hex_42.Thm_GlobalTheory_CycFr_dvd_bin_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr IsLocalRing
open GlobalTheory GlobalTheory.CycRoots
namespace GlobalTheory.CycRoots
theorem _root_.solution {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    [Algebra ℤ_[l] O] (ζ : O) (hζ : ζ ^ l = 1) (b : ZMod l) (φ : O⟦X⟧ →ₐ[O] O)
    (hφ : φ X = ζ ^ b.val - 1) (δ : ℤ_[l]) :
    φ (act O δ X) = ζ ^ (b * PadicInt.toZMod δ).val - 1 := by
  set d := (PadicInt.toZMod δ).val with hd
  have h1 : (l : ℤ_[l]) ^ 1 ∣ δ - (d : ℤ_[l]) := by
    rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, hd, ZMod.natCast_zmod_val,
      sub_self]
  have h2 := map_dvd φ (dvd_bin_sub (O := O) 1 δ d h1)
  have h3 : φ (1 + X) = ζ ^ b.val := by rw [map_add, map_one, hφ]; ring
  rw [map_sub, map_pow, h3, map_one, pow_one, ← pow_mul, mul_comm, pow_mul, hζ, one_pow, sub_self,
    zero_dvd_iff, map_sub, sub_eq_zero, bin_nat, map_pow, h3] at h2
  rw [act_X, map_sub, map_one, h2, ZMod.val_mul, ← pow_eq_pow_mod _ hζ, pow_mul]
end GlobalTheory.CycRoots
