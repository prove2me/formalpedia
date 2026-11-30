-- Prove2me | solution 1 for GlobalTheory.StarNormBound.exists_rat_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:53:54.995687+00:00
-- url     : https://prove2.me/submissions/197901be-e0fc-4e85-adf9-9bf02031b7da

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Theorems.hex_ce.hex_68.Thm_GlobalTheory_StarNormBound_norm_mem
import Theorems.hex_c9.hex_10.Thm_GlobalTheory_StarNormBound_rat_mul_mem
import Theorems.hex_40.hex_23.Thm_GlobalTheory_StarNormBound_casimir

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)
namespace GlobalTheory.StarNormBound
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hp : ∀ x, x ≠ 0 → 0 < Algebra.trace ℚ E (σ x * x))
    (x : E) : ∃ c : ℚ, (c : E) - σ x * x ∈ normSums σ := by
  classical
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hsym : ∀ u v : E, Algebra.trace ℚ E (σ u * v) = Algebra.trace ℚ E (σ v * u) := by
    intro u v
    rw [← Algebra.trace_eq_of_algEquiv σ (σ v * u), map_mul σ, hσ, mul_comm]
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := LinearMap.mk₂ ℚ (fun u v : E => Algebra.trace ℚ E (σ u * v))
      (fun a b c => by rw [map_add, add_mul, map_add])
      (fun r a b => by
        rw [show σ (r • a) = r • σ a by rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast],
          smul_mul_assoc, map_smul])
      (fun a b c => by rw [mul_add, map_add])
      (fun r a b => by rw [mul_smul_comm, map_smul]))
    (LinearMap.isSymm_def.mpr fun u v => by simp only [LinearMap.mk₂_apply, RingHom.id_apply]; exact hsym u v)
  rw [LinearMap.isOrthoᵢ_def] at he
  simp only [LinearMap.mk₂_apply] at he
  have hd : ∀ i, Algebra.trace ℚ E (σ (e i) * e i) ≠ 0 := fun i => (hp _ (e.ne_zero i)).ne'
  have hcas := casimir σ e he hd
  obtain ⟨d, hd_def⟩ : ∃ d : Fin (Module.finrank ℚ E) → ℚ, ∀ j, d j = Algebra.trace ℚ E (σ (e j) * e j) :=
    ⟨_, fun _ => rfl⟩
  simp_rw [← hd_def] at hcas hd
  have hdpos : ∀ j, 0 < d j := fun j => by rw [hd_def]; exact hp _ (e.ne_zero j)
  have hbasis : ∀ i, ∃ c : ℚ, (c : E) - σ (e i) * e i ∈ normSums σ := by
    intro i
    refine ⟨d i, ?_⟩
    have h1 : ((d i : ℚ) : E) = ∑ j, ((d i / d j : ℚ) : E) * (σ (e j) * e j) := by
      conv_lhs => rw [← mul_one ((d i : ℚ) : E), ← hcas]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Rat.smul_def]
      push_cast
      ring
    have h2 : ((d i : ℚ) : E) - σ (e i) * e i =
        ∑ j ∈ Finset.univ.erase i, ((d i / d j : ℚ) : E) * (σ (e j) * e j) := by
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), div_self (hd i), Rat.cast_one, one_mul,
        add_sub_cancel_left]
    rw [h2]
    exact AddSubmonoid.sum_mem _ fun j _ =>
      rat_mul_mem σ (div_nonneg (hdpos i).le (hdpos j).le) (norm_mem σ _)
  have hadd : ∀ u v : E, (∃ c : ℚ, (c : E) - σ u * u ∈ normSums σ) →
      (∃ c : ℚ, (c : E) - σ v * v ∈ normSums σ) → ∃ c : ℚ, (c : E) - σ (u + v) * (u + v) ∈ normSums σ := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨2 * a + 2 * b, ?_⟩
    have h : ((2 * a + 2 * b : ℚ) : E) - σ (u + v) * (u + v) =
        ((2 : ℚ) : E) * ((a : E) - σ u * u) + ((2 : ℚ) : E) * ((b : E) - σ v * v) + σ (u - v) * (u - v) := by
      rw [map_add, map_sub]
      push_cast
      ring
    rw [h]
    exact add_mem (add_mem (rat_mul_mem σ (by norm_num) ha) (rat_mul_mem σ (by norm_num) hb)) (norm_mem σ _)
  have hsmul : ∀ (r : ℚ) (u : E), (∃ c : ℚ, (c : E) - σ u * u ∈ normSums σ) →
      ∃ c : ℚ, (c : E) - σ (r • u) * (r • u) ∈ normSums σ := by
    rintro r u ⟨a, ha⟩
    refine ⟨r ^ 2 * a, ?_⟩
    have h : ((r ^ 2 * a : ℚ) : E) - σ (r • u) * (r • u) = ((r ^ 2 : ℚ) : E) * ((a : E) - σ u * u) := by
      rw [Rat.smul_def, map_mul, map_ratCast]
      push_cast
      ring
    rw [h]
    exact rat_mul_mem σ (sq_nonneg r) ha
  have hzero : ∃ c : ℚ, (c : E) - σ 0 * 0 ∈ normSums σ := ⟨0, by simp⟩
  rw [← e.sum_repr x]
  exact Finset.sum_induction _ (fun y => ∃ c : ℚ, (c : E) - σ y * y ∈ normSums σ)
    (fun u v hu hv => hadd u v hu hv) hzero (fun i _ => hsmul _ _ (hbasis i))
end GlobalTheory.StarNormBound
