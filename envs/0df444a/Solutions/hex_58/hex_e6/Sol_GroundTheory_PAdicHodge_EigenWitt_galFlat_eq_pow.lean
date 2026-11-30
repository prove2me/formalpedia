-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.galFlat_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:05:03.507154+00:00
-- url     : https://prove2.me/submissions/cb2ae126-4edb-4058-8484-cbbf66814131

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
import Theorems.hex_c0.hex_ed.Thm_GroundTheory_PAdicHodge_EigenWitt_exists_padicAlgCl_eq_of_pow_eq_one
import Theorems.hex_1e.hex_c0.Thm_GroundTheory_PAdicHodge_EigenWitt_untiltC_pow
import Theorems.hex_b1.hex_46.Thm_GroundTheory_PAdicHodge_EigenWitt_eq_of_untiltC_eq
import Theorems.hex_93.hex_10.Thm_GroundTheory_PAdicHodge_AInf_coe_untilt_gal
import Theorems.hex_7e.hex_51.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_eq_zero_iff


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution {σ : Gal(PadicAlgCl p/K)} {n a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (hσ : ∀ ζ : PadicAlgCl p, ζ ^ (p ^ n - 1) = 1 → σ ζ = ζ ^ a) {x : 𝒪♭} (hx : x ^ p ^ n = x) :
    galFlat σ x = x ^ a := by
  have hy : (galFlat σ x) ^ p ^ n = galFlat σ x := by rw [← map_pow, hx]
  have hxa : (x ^ a) ^ p ^ n = x ^ a := by rw [← pow_mul, mul_comm, pow_mul, hx]
  refine eq_of_untiltC_eq hn hy hxa ?_
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  by_cases h0 : untiltC x = 0
  · have hx0 : x = 0 := (untilt_eq_zero_iff (K := ℂ_[p])).1 h0
    rw [hx0, map_zero, zero_pow ha.ne']
  · have hux : untiltC x ^ p ^ n = untiltC x := by rw [← untiltC_pow, hx]
    have hux1 : untiltC x ^ (p ^ n - 1) = 1 := by
      have e : untiltC x ^ (p ^ n - 1) * untiltC x = 1 * untiltC x := by
        rw [← pow_succ, Nat.sub_add_cancel hpn, hux, one_mul]
      exact mul_right_cancel₀ h0 e
    have hm : 0 < p ^ n - 1 := by
      have := Nat.one_lt_pow hn.ne' hp.out.one_lt
      omega
    obtain ⟨ζ, hζ, hζ1⟩ := exists_padicAlgCl_eq_of_pow_eq_one hm hux1
    have e1 : untiltC (galFlat σ x) = σ • untiltC x := AInf.coe_untilt_gal σ x
    rw [e1, untiltC_pow, ← hζ, ← PadicComplex.coe_eq, gal_smul_coe, hσ ζ hζ1, PadicComplex.coe_eq,
      map_pow]
    rfl
end GroundTheory.PAdicHodge.EigenWitt
