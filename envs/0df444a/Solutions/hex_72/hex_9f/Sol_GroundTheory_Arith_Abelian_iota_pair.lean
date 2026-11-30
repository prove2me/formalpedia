-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.iota_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:49:49.399043+00:00
-- url     : https://prove2.me/submissions/c0ad9f0f-42fa-4928-ab9f-ba0e840738d4

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_0c.hex_8e.Thm_GroundTheory_Arith_Abelian_iotaN_two
import Theorems.hex_71.hex_7a.Thm_GroundTheory_Arith_Abelian_v_unit
import Theorems.hex_84.hex_eb.Thm_GroundTheory_Arith_Abelian_v_mul_unit_left
import Theorems.hex_bb.hex_c7.Thm_GroundTheory_Arith_Abelian_v_ne_top
import Theorems.hex_e0.hex_cc.Thm_GroundTheory_Arith_Abelian_one_le_v_iff
import Theorems.hex_a8.hex_3f.Thm_GroundTheory_Arith_Abelian_v_cube_add
import Theorems.hex_9f.hex_5a.Thm_GroundTheory_Arith_Abelian_v_sum_eq
import Theorems.hex_bf.hex_ad.Thm_GroundTheory_Arith_Abelian_v_x_of
import Theorems.hex_c6.hex_91.Thm_GroundTheory_Arith_Abelian_tie_two
import Theorems.hex_ad.hex_97.Thm_GroundTheory_Arith_Abelian_v_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {π : 𝒪}
  (hπ : Irreducible π)
local notation "v" => addVal 𝒪
variable {e q : 𝒪}
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {μ l l' ρ ρ' U U' xP yP xR yR : 𝒪} (he : IsUnit e) (hq : q ≠ 0)
    (hl : IsUnit l) (hl' : IsUnit l') (hU : IsUnit U) (hU' : IsUnit U') (hμ : μ ≠ 0)
    (eP : yP * (yP + e * xP) = xP ^ 3 + q) (eR : yR * (yR + e * xR) = xR ^ 3 + q)
    (dxP : π ∣ xP) (dyP : π ∣ yP) (dyR : π ∣ yR)
    (lP : μ * yP = l * (xP + ρ)) (lP' : μ * (yP + e * xP) = l' * (xP + ρ'))
    (lR : μ * yR = l * (xR + ρ)) (lR' : μ * (yR + e * xR) = l' * (xR + ρ'))
    (pα : μ ^ 2 * (q - ρ ^ 3) = (xP + ρ) * (xR + ρ) * U)
    (pβ : μ ^ 2 * (q - ρ' ^ 3) = (xP + ρ') * (xR + ρ') * U')
    (hll : l' - l = e * μ) (hρρ : l * ρ = l' * ρ') :
    iotaN (v q).toNat (v yP) (v (yP + e * xP)) + iotaN (v q).toNat (v yR) (v (yR + e * xR)) = 0 := by
  have hn : v q = ((v q).toNat : ℕ∞) := (ENat.natCast_toNat (v_ne_top hq)).symm
  set n := (v q).toNat
  have hf : v μ ≠ ⊤ := v_ne_top hμ
  have hD : ∀ {x y : 𝒪}, μ * y = l * (x + ρ) → v (x + ρ) = v μ + v y := fun h => by
    rw [← addVal_mul, h, v_mul_unit_left hl]
  have hD' : ∀ {x y : 𝒪}, μ * (y + e * x) = l' * (x + ρ') → v (x + ρ') = v μ + v (y + e * x) :=
    fun h => by rw [← addVal_mul, h, v_mul_unit_left hl']
  have hρ' : v ρ' = v ρ := by
    have := congrArg v hρρ
    rwa [v_mul_unit_left hl, v_mul_unit_left hl', eq_comm] at this
  have hdiff : v ((xP + ρ) + -(xP + ρ')) = v μ + v ρ := by
    have h1 : l * ((xP + ρ) + -(xP + ρ')) = e * (μ * ρ') := by linear_combination hρρ + ρ' * hll
    have := congrArg v h1
    rwa [v_mul_unit_left hl, v_mul_unit_left he, addVal_mul, hρ'] at this
  have hdiffR : v ((xR + ρ) + -(xR + ρ')) = v μ + v ρ := by
    rw [show (xR + ρ) + -(xR + ρ') = (xP + ρ) + -(xP + ρ') by ring, hdiff]
  have hτ1 : 1 ≤ v ρ := by
    rw [one_le_v_iff hπ]
    have h1 : π ∣ l * (xP + ρ) := by rw [← lP]; exact dvd_mul_of_dvd_right dyP μ
    have h2 : π ∣ xP + ρ := (hl.dvd_mul_left).1 h1
    have := dvd_sub h2 dxP
    rwa [add_sub_cancel_left] at this

  have cls : ∀ {x y : 𝒪}, y * (y + e * x) = x ^ 3 + q → π ∣ y → μ * y = l * (x + ρ) →
      μ * (y + e * x) = l' * (x + ρ') → v ((x + ρ) + -(x + ρ')) = v μ + v ρ →
      (v y = v (y + e * x) ∧ 2 * v y = n) ∨
        (v y ≠ v (y + e * x) ∧ min (v y) (v (y + e * x)) = v ρ) := by
    intro x y h dy l1 l2 hd
    by_cases ht : v y = v (y + e * x)
    · exact Or.inl ⟨ht, by rw [tie_two hπ he hq h dy ht, hn]⟩
    · refine Or.inr ⟨ht, ?_⟩
      have hne : v (x + ρ) ≠ v (-(x + ρ')) := by
        rw [AddValuation.map_neg, hD l1, hD' l2]
        exact fun h' => ht (ENat.add_right_injective_of_ne_top hf h')
      rw [AddValuation.map_add_of_distinct_val _ hne, AddValuation.map_neg, hD l1, hD' l2,
        min_add_add_left] at hd
      exact ENat.add_right_injective_of_ne_top hf hd
  have sums : ∀ {x y : 𝒪}, y * (y + e * x) = x ^ 3 + q →
      min (v y) (v (y + e * x)) = v ρ → v y ≠ v (y + e * x) →
      (3 * v ρ < n → v y + v (y + e * x) = 3 * v ρ) ∧ (n < 3 * v ρ → v y + v (y + e * x) = n) := by
    intro x y h hm hne
    have hx := (v_x_of (x := x) (y := y) he).2 hne
    rw [hm] at hx
    obtain ⟨c1, c2, -⟩ := v_cube_add x q
    rw [hn] at c1 c2
    rw [v_sum_eq h, ← hx]
    exact ⟨c1, c2⟩
  have prod : ∀ {r : 𝒪} {W : 𝒪}, IsUnit W → μ ^ 2 * (q - r ^ 3) = (xP + r) * (xR + r) * W →
      v (q - r ^ 3) + (v μ + v μ) = v (xP + r) + v (xR + r) := by
    intro r W hW h
    have := congrArg v h
    rw [addVal_mul, addVal_mul, addVal_mul, v_unit hW, add_zero, v_sq, add_comm] at this
    exact this
  have hα := prod hU pα
  have hβ := prod hU' pβ
  rw [hD lP, hD lR] at hα
  rw [hD' lP', hD' lR'] at hβ
  have h2f : v μ + v μ ≠ ⊤ := by
    rw [Ne, ENat.add_eq_top]; exact fun h => h.elim hf hf
  have hα' : v (q - ρ ^ 3) = v yP + v yR := by
    apply ENat.add_left_injective_of_ne_top h2f
    show v (q - ρ ^ 3) + (v μ + v μ) = (v yP + v yR) + (v μ + v μ)
    rw [hα]; ring
  have hβ' : v (q - ρ' ^ 3) = v (yP + e * xP) + v (yR + e * xR) := by
    apply ENat.add_left_injective_of_ne_top h2f
    show v (q - ρ' ^ 3) + (v μ + v μ) = (v (yP + e * xP) + v (yR + e * xR)) + (v μ + v μ)
    rw [hβ]; ring
  have cube : ∀ r : 𝒪, (3 * v r < n → v (q - r ^ 3) = 3 * v r) ∧ (n < 3 * v r → v (q - r ^ 3) = n) ∧
      (3 * v r = n → n ≤ v (q - r ^ 3)) := by
    intro r
    have h := v_cube_add (-r) q
    rw [AddValuation.map_neg, show (-r) ^ 3 + q = q - r ^ 3 by ring, hn] at h
    exact h
  refine iotaN_two hτ1 (cls eP dyP lP lP' hdiff) (cls eR dyR lR lR' hdiffR)
    (fun hne => sums eP (((cls eP dyP lP lP' hdiff).resolve_left fun h => hne h.1).2) hne)
    (fun hne => sums eR (((cls eR dyR lR lR' hdiffR).resolve_left fun h => hne h.1).2) hne)
    ?_ ?_
  · rw [← hα']; exact cube ρ
  · have hc := cube ρ'
    rw [hρ'] at hc
    rw [← hβ']; exact hc
end GroundTheory.Arith.Abelian
