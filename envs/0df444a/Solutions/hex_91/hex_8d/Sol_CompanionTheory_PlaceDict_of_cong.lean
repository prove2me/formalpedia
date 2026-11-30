-- Prove2me | solution 1 for CompanionTheory.PlaceDict.of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:22.909835+00:00
-- url     : https://prove2.me/submissions/bbd3ee71-2810-4bd9-a001-d9f16f84ed31

import Mathlib
import Definitions.hex_e5.hex_a9.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen
import Theorems.hex_cb.hex_91.Thm_CompanionTheory_PlaceDict_val_eq_one
import Theorems.hex_d9.hex_e3.Thm_CompanionTheory_PlaceDict_frac
import Theorems.hex_e8.hex_29.Thm_CompanionTheory_PlaceDict_map_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
open CompanionTheory CompanionTheory.PlaceDict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace CompanionTheory.PlaceDict
theorem _root_.solution [Algebra.IsAlgebraic E Ω] (A : ValuationSubring Ω) (g : Ω ≃ₐ[E] Ω) {q : ℕ} (hq : q ≠ 0)
    (hg : ∀ b : 𝓞 Ω, g • b - b ^ q ∈ cen A) :
    g ∈ A.decompositionSubgroup E ∧ ∀ x ∈ A, g x - x ^ q ∈ A.nonunits := by
  have hiff : ∀ b : 𝓞 Ω, g • b ∈ cen A ↔ b ∈ cen A := fun b => by
    rw [← (cen_prime A).pow_mem_iff_mem (r := b) q (Nat.pos_of_ne_zero hq)]
    exact ⟨fun h => by simpa using (cen A).sub_mem h (hg b), fun h => by simpa using (cen A).add_mem (hg b) h⟩
  refine ⟨?_, fun x hx => ?_⟩
  · rw [MulAction.mem_stabilizer_iff]
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    refine ⟨fun h => ?_, fun h => map_mem A g⁻¹ (fun b hb => ?_) h⟩
    · simpa using map_mem A g (fun b => (hiff b).1) h
    · simpa using (hiff _).2 hb
  · obtain ⟨b, s, hs, e⟩ := frac E A hx
    have h1 := val_eq_one fun h => hs ((hiff s).1 h)
    have h2 := val_eq_one hs
    have key : (g x - x ^ q) * (((g • s : 𝓞 Ω) : Ω) * (s : Ω) ^ q) =
        (((g • b - b ^ q) * s ^ q - b ^ q * (g • s - s ^ q) : 𝓞 Ω) : Ω) := by
      have e1 : g x * g s = g b := by rw [← map_mul, e]
      show (g x - x ^ q) * (g s * (s : Ω) ^ q) = (g b - (b : Ω) ^ q) * (s : Ω) ^ q - (b : Ω) ^ q * (g s - (s : Ω) ^ q)
      rw [← e1, ← e]
      ring
    have h3 : ((g • b - b ^ q) * s ^ q - b ^ q * (g • s - s ^ q) : 𝓞 Ω) ∈ cen A :=
      (cen A).sub_mem ((cen A).mul_mem_right _ (hg b)) ((cen A).mul_mem_left _ (hg s))
    rw [mem_cen, ← key, map_mul, map_mul, map_pow, h1, h2, one_pow, one_mul, mul_one] at h3
    exact (A.mem_nonunits_iff).2 h3
end CompanionTheory.PlaceDict
