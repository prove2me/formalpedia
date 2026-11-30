-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.h90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:26:31.690182+00:00
-- url     : https://prove2.me/submissions/aae0c2ac-e6f6-4eaa-9104-bf3f9c6ce399

import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_H90
import Theorems.hex_11.hex_36.Thm_UpperTheory_V_Z_Sym_Loc_sigL_mul
import Theorems.hex_e3.hex_5e.Thm_UpperTheory_V_Z_Sym_Loc_sigL_one
import Theorems.hex_2b.hex_b4.Thm_UpperTheory_V_Z_Sym_Loc_sigL_sigL
import Theorems.hex_19.hex_c8.Thm_UpperTheory_V_Z_Sym_Loc_sigL_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
private theorem UpperTheory.V.Z.Sym.Loc.one_eq_zero_of_products_vanish {A : Type} [CommRing A] (b c d e w u v : A)
    (hbc : b * c = 1) (hde : d * e = 1) (hwu : w * u = 1) (h2v : 2 * v = 1)
    (E1 : (1 + c) * (1 + b) * (1 + e) * (1 + d) = 0)
    (E2 : (w * (1 - c)) * (-w * (1 - b)) * ((1 - e) * w) * ((1 - d) * -w) = 0)
    (E3 : (1 + c + w * (1 - c)) * (1 + b + -w * (1 - b)) * (1 + e + (1 - e) * w)
      * (1 + d + (1 - d) * -w) = 0)
    (E4 : (1 + c - w * (1 - c)) * (1 + b - -w * (1 - b)) * (1 + e - (1 - e) * w)
      * (1 + d - (1 - d) * -w) = 0) :
    (1 : A) = 0 := by
  have s1 : (2 + (b + c)) * (2 + (d + e)) = 0 := by
    linear_combination E1 - (2 + (d + e) + (d * e - 1)) * hbc - (2 + (b + c)) * hde
  have t2 : (1 - c) * (1 - b) * (1 - e) * (1 - d) = 0 := by
    linear_combination u ^ 4 * E2
      - (1 - c) * (1 - b) * (1 - e) * (1 - d) * (w * u + 1) * (w ^ 2 * u ^ 2 + 1) * hwu
  have s2 : (2 - (b + c)) * (2 - (d + e)) = 0 := by
    linear_combination t2 - (2 - (d + e) + (d * e - 1)) * hbc - (2 - (b + c)) * hde
  have s3 : (b + c) + (d + e) = 0 := by
    linear_combination v ^ 2 * (s1 - s2) - ((b + c) + (d + e)) * (2 * v + 1) * h2v
  have s4 : (b + c) * (d + e) + 4 = 0 := by
    linear_combination v * (s1 + s2) - ((b + c) * (d + e) + 4) * h2v
  have t3 : (2 + (b + c) - w ^ 2 * (2 - (b + c)) + 2 * (w * (b - c)))
      * (2 + (d + e) - w ^ 2 * (2 - (d + e)) + 2 * (w * (d - e))) = 0 := by
    linear_combination E3
      - (1 - w ^ 2) * (2 + (d + e) - w ^ 2 * (2 - (d + e)) + 2 * (w * (d - e))
        + (d * e - 1) * (1 - w ^ 2)) * hbc
      - (1 - w ^ 2) * (2 + (b + c) - w ^ 2 * (2 - (b + c)) + 2 * (w * (b - c))) * hde
  have t4 : (2 + (b + c) - w ^ 2 * (2 - (b + c)) - 2 * (w * (b - c)))
      * (2 + (d + e) - w ^ 2 * (2 - (d + e)) - 2 * (w * (d - e))) = 0 := by
    linear_combination E4
      - (1 - w ^ 2) * (2 + (d + e) - w ^ 2 * (2 - (d + e)) - 2 * (w * (d - e))
        + (d * e - 1) * (1 - w ^ 2)) * hbc
      - (1 - w ^ 2) * (2 + (b + c) - w ^ 2 * (2 - (b + c)) - 2 * (w * (b - c))) * hde
  have t5 : 8 * (w * (b - c) * (w * (d - e))) - 32 * w ^ 2 = 0 := by
    linear_combination t3 + t4 - 2 * (1 + w ^ 2) ^ 2 * s4 - 4 * (1 - w ^ 4) * s3
  have t6 : (w * (b - c) * (w * (d - e))) ^ 2 = 0 := by
    linear_combination w ^ 4 * (2 - (b + c)) * (2 - (d + e)) * s1
      - 4 * w ^ 4 * ((d + e) ^ 2 - 4 - 4 * (d * e - 1)) * hbc
      - 4 * w ^ 4 * ((b + c) ^ 2 - 4) * hde
  have t7 : 1024 * w ^ 4 = 0 := by
    linear_combination 64 * t6 - (8 * (w * (b - c) * (w * (d - e))) + 32 * w ^ 2) * t5
  linear_combination v ^ 10 * u ^ 4 * t7
    - (w * u) ^ 4 * (1 + 2 * v + (2 * v) ^ 2 + (2 * v) ^ 3 + (2 * v) ^ 4 + (2 * v) ^ 5
      + (2 * v) ^ 6 + (2 * v) ^ 7 + (2 * v) ^ 8 + (2 * v) ^ 9) * h2v
    - ((w * u) ^ 3 + (w * u) ^ 2 + w * u + 1) * hwu
end

set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution : UpperTheory.V.Z.Sym.Loc.H90 := by
  intro O K _ _ _ _ _ Δ τ hL hτ β hβ
  have h2 : (2 : K) ≠ 0 := by
    have := (hL.two.map (algebraMap O K)).ne_zero
    rwa [map_ofNat] at this
  obtain ⟨u0, s, hs, hΔeq⟩ := hL.even
  have hΔ : Δ ≠ 0 := by
    rw [hΔeq]
    exact mul_ne_zero (u0.isUnit.map (algebraMap O K)).ne_zero (pow_ne_zero 2 hs)
  let w : EL Δ τ := ⟨⟨0, 1⟩, 0⟩
  have hsw : sigL w = -w := by ext <;> simp [w, sigL]
  have hstw : star w = w := by ext <;> simp [w]
  let u : EL Δ τ := ⟨⟨0, Δ⁻¹⟩, 0⟩
  have hwu : w * u = 1 := by ext <;> simp [w, u, hΔ]
  let v : EL Δ τ := ⟨⟨2⁻¹, 0⟩, 0⟩
  have h2v : 2 * v = 1 := by ext <;> simp [v, h2]
  have sadd : ∀ x y : EL Δ τ, sigL (x + y) = sigL x + sigL y := by
    intro x y
    ext <;> simp [sigL]
  have ssub : ∀ x y : EL Δ τ, sigL (x - y) = sigL x - sigL y := by
    intro x y
    ext <;> simp [sigL]
  have hne : (1 : EL Δ τ) ≠ 0 := fun h => by
    have := congrArg (fun z => z.re.re) h
    simp at this
  have dich : ∀ x : EL Δ τ, sigL x = x → star x = x → IsUnit x ∨ x = 0 := by
    rintro ⟨⟨r1, r2⟩, ⟨r3, r4⟩⟩ hs' ht
    have a := congrArg (fun z => z.re.im) hs'
    have c := congrArg (fun z => z.im.re) ht
    have d := congrArg (fun z => z.im.im) ht
    simp [sigL] at a c d
    have z2 : r2 = 0 := by
      have h : (2 : K) * r2 = 0 := by linear_combination -a
      exact (mul_eq_zero.mp h).resolve_left h2
    have z3 : r3 = 0 := by
      have h : (2 : K) * r3 = 0 := by linear_combination -c
      exact (mul_eq_zero.mp h).resolve_left h2
    have z4 : r4 = 0 := by
      have h : (2 : K) * r4 = 0 := by linear_combination -d
      exact (mul_eq_zero.mp h).resolve_left h2
    subst z2 z3 z4
    by_cases hr : r1 = 0
    · right
      subst hr
      ext <;> simp
    · left
      refine isUnit_iff_exists_inv.mpr ⟨⟨⟨r1⁻¹, 0⟩, 0⟩, ?_⟩
      ext <;> simp [hr]
  let M : EL Δ τ → EL Δ τ := fun z => z * sigL z * star z * star (sigL z)
  have fixσ : ∀ z, sigL (M z) = M z := by
    intro z
    simp only [M, sigL_mul, sigL_sigL, sigL_star]
    ring
  have fixs : ∀ z, star (M z) = M z := by
    intro z
    simp only [M, star_mul, star_star]
    ring
  have key : ∀ z : EL Δ τ, sigL z = β * z → IsUnit (M z) →
      ∃ y : (EL Δ τ)ˣ, sigL (y : EL Δ τ) = β * (y : EL Δ τ) := by
    intro z hz hM
    have hu : IsUnit z := by
      have e : M z = z * (sigL z * star z * star (sigL z)) := by
        simp only [M]
        ring
      rw [e] at hM
      exact isUnit_of_mul_isUnit_left hM
    exact ⟨hu.unit, by rw [hu.unit_spec]; exact hz⟩
  let y1 : EL Δ τ := 1 + sigL β
  let y2 : EL Δ τ := w * (1 - sigL β)
  have g1 : sigL y1 = β * y1 := by
    simp only [y1, sadd, sigL_one, sigL_sigL]
    linear_combination -hβ
  have g2 : sigL y2 = β * y2 := by
    simp only [y2, sigL_mul, ssub, sigL_one, sigL_sigL, hsw]
    linear_combination w * hβ
  have g3 : sigL (y1 + y2) = β * (y1 + y2) := by
    rw [sadd, g1, g2]
    ring
  have g4 : sigL (y1 - y2) = β * (y1 - y2) := by
    rw [ssub, g1, g2]
    ring
  rcases dich (M y1) (fixσ _) (fixs _) with h | h1
  · exact key _ g1 h
  rcases dich (M y2) (fixσ _) (fixs _) with h | h2'
  · exact key _ g2 h
  rcases dich (M (y1 + y2)) (fixσ _) (fixs _) with h | h3
  · exact key _ g3 h
  rcases dich (M (y1 - y2)) (fixσ _) (fixs _) with h | h4
  · exact key _ g4 h
  exfalso
  apply hne
  refine UpperTheory.V.Z.Sym.Loc.one_eq_zero_of_products_vanish β (sigL β) (star β) (star (sigL β)) w u v hβ ?_ hwu h2v ?_ ?_ ?_ ?_
  · have h := congrArg star hβ
    simp only [star_mul, star_one] at h
    linear_combination h
  · rw [← h1]
    simp only [M, y1, sadd, sigL_one, sigL_sigL, star_add, star_one]
  · rw [← h2']
    simp only [M, y2, sigL_mul, ssub, sigL_one, sigL_sigL, hsw, star_mul, star_sub, star_one,
      star_neg, hstw]
  · rw [← h3]
    simp only [M, y1, y2, sadd, sigL_mul, ssub, sigL_one, sigL_sigL, hsw, star_add, star_mul,
      star_sub, star_one, star_neg, hstw]
  · rw [← h4]
    simp only [M, y1, y2, sadd, sigL_mul, ssub, sigL_one, sigL_sigL, hsw, star_add, star_mul,
      star_sub, star_one, star_neg, hstw]
end UpperTheory.V.Z.Sym.Loc
