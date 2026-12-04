-- Prove2me | solution 1 for GlobalTheory.ProperCurve.exists_mul_pow_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:29:39.374828+00:00
-- url     : https://prove2.me/submissions/6e562008-60e1-43ac-9233-4ca676a933c5

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
variable {k K : Type} [Field k] [Field K]
namespace GlobalTheory.ProperCurve
theorem _root_.solution {R : Type} [CommRing R] [Algebra R K] {t y : K} (ht : t ≠ 0)
    (hy : y ∈ Algebra.adjoin R {t⁻¹}) : ∃ n : ℕ, ∀ m, n ≤ m → y * t ^ m ∈ Algebra.adjoin R {t} := by
  have hp : ∀ m : ℕ, t ^ m ∈ Algebra.adjoin R {t} := fun m =>
    pow_mem (Algebra.self_mem_adjoin_singleton R t) m
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = t⁻¹ := hx
    refine ⟨1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_one, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    exact hp m
  | algebraMap r => exact ⟨0, fun m _ => mul_mem (Subalgebra.algebraMap_mem _ r) (hp m)⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, fun m hm => by
      rw [add_mul]; exact add_mem (ha m (by omega)) (hb m (by omega))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
    have := mul_mem (ha a le_rfl) (hb (b + m) (by omega))
    convert this using 1
    ring
end GlobalTheory.ProperCurve
