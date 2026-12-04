-- Prove2me | solution 1 for GlobalTheory.GO.EighthRoots.ne_conjP_eleven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:09:19.3771+00:00
-- url     : https://prove2.me/submissions/a71d866c-73d2-4c4d-83a4-2d2c8f5a07f9

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.EighthRoots
namespace GlobalTheory.GO.EighthRoots
theorem _root_.solution (E : Type) [Field E] [NumberField E] [StarRing E] (s : E) (hs : s ^ 2 = -2) (hc : star s = -s)
    (Q : HeightOneSpectrum (𝓞 E)) (hQ : ((11 : ℕ) : 𝓞 E) ∈ Q.asIdeal) : Q ≠ conjPrime₂ Q := by
  intro h
  have hint : IsIntegral ℤ s := IsIntegral.of_pow (n := 2) (by norm_num) (by
    rw [hs]
    exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := E) (x := -2))
  let t : 𝓞 E := ⟨s, hint⟩
  have ht : t ^ 2 = -2 := RingOfIntegers.ext hs
  have hct : cO E t = -t := RingOfIntegers.ext hc
  have h3 : cO E 3 = 3 := map_ofNat _ 3
  have hiff : 3 + t ∈ Q.asIdeal ↔ 3 - t ∈ Q.asIdeal := by
    conv_lhs => rw [h, mem_conjP, map_add, h3, hct, ← sub_eq_add_neg]
  have hprod : (3 + t) * (3 - t) ∈ Q.asIdeal := by
    have : (3 + t) * (3 - t) = ((11 : ℕ) : 𝓞 E) := by push_cast; linear_combination -ht
    rwa [this]
  have hboth : 3 + t ∈ Q.asIdeal ∧ 3 - t ∈ Q.asIdeal :=
    (Q.isPrime.mem_or_mem hprod).elim (fun a => ⟨a, hiff.1 a⟩) fun a => ⟨hiff.2 a, a⟩
  refine Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have : (1 : 𝓞 E) = 2 * ((3 + t) + (3 - t)) - ((11 : ℕ) : 𝓞 E) := by push_cast; ring
  rw [this]
  exact sub_mem (Ideal.mul_mem_left _ _ (add_mem hboth.1 hboth.2)) hQ
end GlobalTheory.GO.EighthRoots
