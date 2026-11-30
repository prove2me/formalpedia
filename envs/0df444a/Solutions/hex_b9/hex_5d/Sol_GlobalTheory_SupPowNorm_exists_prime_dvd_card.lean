-- Prove2me | solution 1 for GlobalTheory.SupPowNorm.exists_prime_dvd_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:22:03.675994+00:00
-- url     : https://prove2.me/submissions/50edf5d5-4990-40f2-97b8-8a6608005876

import Mathlib
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemSpanIntegers
import Definitions.hex_12.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemOfListProdMem
import Theorems.hex_5d.hex_1a.Thm_GlobalTheory_SupPowNorm_exists_mem_of_list_prod_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.SupPowNorm
open Formalism.IndefR.Arith
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.SupPowNorm
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 E) ∈ P.asIdeal ∧ p ∣ Nat.card (𝓞 E ⧸ P.asIdeal) := by
  have e : Nat.card (𝓞 E ⧸ P.asIdeal) = Ideal.absNorm P.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hN : Ideal.absNorm P.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 P.ne_bot
  have hmem : ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 E) ∈ P.asIdeal := Ideal.absNorm_mem _
  rw [← Nat.prod_primeFactorsList hN, Nat.cast_list_prod] at hmem
  obtain ⟨x, hx, hxP⟩ := exists_mem_of_list_prod_mem P _ hmem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp, hxP, e ▸ Nat.dvd_of_mem_primeFactorsList hp⟩
end GlobalTheory.SupPowNorm
