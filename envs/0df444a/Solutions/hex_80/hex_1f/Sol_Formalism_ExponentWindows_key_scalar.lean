-- Prove2me | solution 1 for Formalism.ExponentWindows.key_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:43:16.292721+00:00
-- url     : https://prove2.me/submissions/9bd8993a-172f-43d6-9950-a0fc35a12a57

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_f7.hex_d2.Thm_Formalism_ExponentWindows_dvd_of_dvd_mul_coprimeRat
import Theorems.hex_02.hex_4a.Thm_Formalism_ExponentWindows_pow_dvd_of_mul_C_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) (P₀ P₁ G R₀ α β g h z₀ : PowerSeries O)
    (c k n N : ℕ) (δ : O) (hs : IsSat ϖ P₀) (hcop : CoprimeRat ϖ P₀ R₀) (hG : G ≠ 0)
    (hα : P₁ = C (ϖ ^ c) * α + P₀ * β) (hnot : P₁ ∉ Ideal.span {C (ϖ ^ (c + 1)), P₀})
    (hrel : C (ϖ ^ N) * (C (ϖ ^ k) * (G * R₀ * (C (ϖ ^ n) * g + P₁ * h)) - G * R₀ * P₁ * C δ) =
      G * P₀ * z₀) :
    ϖ ^ (k + min n c) ∣ ϖ ^ c * δ := by
  apply pow_dvd_of_mul_C_mem ϖ hϖ P₀ P₁ hs c (k + min n c) δ hnot
  have h1 : C (ϖ ^ N) * (R₀ * (C (ϖ ^ k) * (C (ϖ ^ n) * g + P₁ * h) - P₁ * C δ)) = P₀ * z₀ := by
    apply mul_left_cancel₀ hG
    linear_combination hrel
  have h2 : P₀ ∣ R₀ * (C (ϖ ^ N) * (C (ϖ ^ k) * (C (ϖ ^ n) * g + P₁ * h) - P₁ * C δ)) :=
    ⟨z₀, by linear_combination h1⟩
  obtain ⟨t, ht⟩ := dvd_of_dvd_mul_coprimeRat ϖ P₀ R₀ _ hs hcop N h2
  rw [Ideal.mem_span_pair]
  obtain ⟨e₁, he₁⟩ : ∃ e, n = min n c + e := ⟨n - min n c, by omega⟩
  obtain ⟨e₂, he₂⟩ : ∃ e, c = min n c + e := ⟨c - min n c, by omega⟩
  have hn' : C (ϖ ^ n) = C (ϖ ^ min n c) * C (ϖ ^ e₁) := by
    rw [← map_mul, ← pow_add, ← he₁]
  have hc' : C (ϖ ^ c) = C (ϖ ^ min n c) * C (ϖ ^ e₂) := by
    rw [← map_mul, ← pow_add, ← he₂]
  have hk : C (ϖ ^ (k + min n c)) = C (ϖ ^ k) * C (ϖ ^ min n c) := by
    rw [pow_add, map_mul]
  refine ⟨C (ϖ ^ e₁) * g + C (ϖ ^ e₂) * α * h, β * C (ϖ ^ k) * h - t, ?_⟩
  linear_combination (C (ϖ ^ e₁) * g + C (ϖ ^ e₂) * α * h) * hk + ht
    - (C (ϖ ^ k) * g) * hn' - (C (ϖ ^ k) * h) * hα - (C (ϖ ^ k) * h * α) * hc'
end Formalism.ExponentWindows
