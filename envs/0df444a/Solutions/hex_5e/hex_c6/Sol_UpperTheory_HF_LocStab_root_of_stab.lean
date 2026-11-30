-- Prove2me | solution 1 for UpperTheory.HF.LocStab.root_of_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:16.086172+00:00
-- url     : https://prove2.me/submissions/e1932895-0516-4896-9f51-1827824e18bd

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
import Theorems.hex_62.hex_6c.Thm_UpperTheory_HF_LocStab_lt_one_of_lt_one
import Theorems.hex_d1.hex_72.Thm_UpperTheory_HF_LocStab_approx
import Theorems.hex_4e.hex_47.Thm_UpperTheory_HF_LocStab_norm_natCast_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.HF.LocStab
theorem _root_.solution (c : E →+* PadicAlgCl l) (α : E) (s : E ≃ₐ[ℚ] E)
    (v : HeightOneSpectrum (𝓞 E)) (hc : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1)
    (hs : s • v.asIdeal = v.asIdeal) :
    aeval (c (s α)) (minpoly ℚ_[l] (c α)) = 0 := by
  by_contra hne
  let c' : E →+* PadicAlgCl l := c.comp (s : E →+* E)
  have hc' : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c' (x : E)‖ < 1 := fun x => by
    have h1 : s • x ∈ v.asIdeal ↔ x ∈ v.asIdeal := by
      have := Ideal.smul_mem_pointwise_smul_iff (a := s) (S := v.asIdeal) (x := x)
      rwa [hs] at this
    rw [← h1, hc (s • x)]
    rfl
  set β := c α with hβ
  set γ := c (s α) with hγ
  set g := minpoly ℚ_[l] β with hgdef
  have ha : 0 < ‖aeval γ g‖ := norm_pos_iff.2 hne
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hlinv : ((l : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hl1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos ha) hlinv
  have hδ : 0 < ((l : ℝ)⁻¹) ^ m := by positivity
  obtain ⟨G, h1, h2⟩ := approx β γ g hδ
  have hg : aeval β g = 0 := minpoly.aeval _ _
  rw [hg, sub_zero] at h1
  have hy1 : c (aeval α G) = aeval β G := (aeval_algHom_apply c.toRatAlgHom α G).symm
  have hy2 : c' (aeval α G) = aeval γ G := (aeval_algHom_apply c'.toRatAlgHom α G).symm
  have hlE : ((l : E) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hx : ‖c (aeval α G / (l : E) ^ m)‖ < 1 := by
    rw [map_div₀, norm_div, norm_natCast_pow, hy1, div_lt_one hδ]
    exact h1
  have hx' := lt_one_of_lt_one c c' v hc hc' _ hx
  rw [map_div₀, norm_div, norm_natCast_pow, hy2, div_lt_one hδ] at hx'
  have h3 : ‖aeval γ g‖ ≤ ‖aeval γ G‖ + ‖aeval γ G - aeval γ g‖ := by
    have := norm_sub_le (aeval γ G) (aeval γ G - aeval γ g)
    simpa using this
  linarith
end UpperTheory.HF.LocStab
