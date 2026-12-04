-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.rootOfUnity_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:12:54.642968+00:00
-- url     : https://prove2.me/submissions/cc477331-b01f-45ed-9f18-8b155efcdf63

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Theorems.hex_9f.hex_2a.Thm_GroundTheory_PAdicHodge_ACris_pow_eq_pow_mod_of_pow_eq_one
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr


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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ζ : PadicAlgCl p} {m : ℕ} (hm : 0 < m) (hc : m.Coprime p)
    (hζ : ζ ^ m = 1) (n : ℕ) :
    (ζ ^ p ^ ((n + 1) * (m.totient - 1))) ^ p = ζ ^ p ^ (n * (m.totient - 1)) := by
  have hd : 1 ≤ m.totient := Nat.totient_pos.2 hm
  have hmod : p ^ m.totient % m = 1 % m := Nat.ModEq.pow_totient (Nat.Coprime.symm hc)
  have e1 : (ζ ^ p ^ ((n + 1) * (m.totient - 1))) ^ p =
      (ζ ^ p ^ (n * (m.totient - 1))) ^ p ^ m.totient := by
    rw [← pow_mul, ← pow_mul, ← pow_succ, ← pow_add]
    congr 2
    rw [add_mul, one_mul]
    omega
  have hx : (ζ ^ p ^ (n * (m.totient - 1))) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  rw [e1, pow_eq_pow_mod_of_pow_eq_one hx, hmod, ← pow_eq_pow_mod_of_pow_eq_one hx, pow_one]
end GroundTheory.PAdicHodge.ACris
