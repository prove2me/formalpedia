-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.lift_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:15.797627+00:00
-- url     : https://prove2.me/submissions/d30be315-ebe4-4014-8a1b-db587869d4e3

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Theorems.hex_8e.hex_9a.Thm_UpperTheory_V_Loc_Thick_step
import Theorems.hex_59.hex_bf.Thm_UpperTheory_V_Loc_Thick_Red_desc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable {X X' : Type} [AddCommGroup X] [Module B X] [Module Q X] [AddCommGroup X'] [Module E X'] [Module Q X']
  {p : X →ₗ[Q] X'} {Λ : (B →ₗ[E] E) → X →ₗ[Q] X'}
omit [Algebra Q E] [Algebra Q B] [IsScalarTower Q E B]
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution [Module.Finite E B] (hπ : ∀ a, π a = 0 → IsNilpotent a)
    {C C' : Type} [AddCommGroup C] [Module B C] [Module Q C] [AddCommGroup C'] [Module E C'] [Module Q C']
    {q : C →ₗ[Q] C'} {Γ : (B →ₗ[E] E) → C →ₗ[Q] C'} (hX : Red π p Λ) (hC : Red π q Γ)
    (φ : C →ₗ[B] X) (φ' : C' →ₗ[E] X') (hφ : ∀ c, p (φ c) = φ' (q c))
    (S T : Submodule B X) (S' T' : Submodule E X') (hTS : T ≤ S) (hφS : ∀ c, φ c ∈ S)
    (hT : ∀ y ∈ T', ∃ x ∈ T, p x = y)
    (hΛ : ∀ (f : B →ₗ[E] E) (J : Ideal B), (∀ j ∈ J, ∀ a, f (a * j) = π a * f j) →
      ∀ y ∈ (J • ⊤ : Submodule B X), (y ∈ S → Λ f y ∈ S') ∧ (y ∈ T → Λ f y ∈ T'))
    (h : ∀ y ∈ S', ∃! c, y - φ' c ∈ T') : ∀ y ∈ S, ∃! c, y - φ c ∈ T := by
  haveI : IsArtinianRing B := isArtinian_of_tower E inferInstance
  have hs : ∀ J : Ideal B, ∀ y ∈ S, y ∈ (J • ⊤ : Submodule B X) → ∃ c, y - φ c ∈ T := by
    intro J
    induction J using WellFoundedLT.induction with
    | ind J ih =>
    intro y hy hyJ
    by_cases hJ : J = ⊥
    · refine ⟨0, ?_⟩
      rw [hJ, Submodule.bot_smul, Submodule.mem_bot] at hyJ
      simp [hyJ]
    obtain ⟨J', t, f, hlt, ht, hft, hf, hJ'⟩ := step π hπ J hJ
    obtain ⟨c', hc', -⟩ := h _ ((hΛ f J hf y hyJ).1 hy)
    obtain ⟨z, hz, e⟩ := hT _ hc'
    obtain ⟨c, rfl⟩ := hC.surj c'
    obtain ⟨d, hd⟩ := ih J' hlt (y - t • (φ c + z))
      (S.sub_mem hy (S.smul_mem _ (S.add_mem (hφS c) (hTS hz))))
      (hX.desc ht hft hf hJ' hyJ (by rw [map_add, hφ, e]; abel))
    refine ⟨d + t • c, ?_⟩
    convert T.add_mem hd (T.smul_mem t hz) using 1
    rw [map_add, map_smul, smul_add]; abel
  have hi : ∀ J : Ideal B, ∀ c ∈ (J • ⊤ : Submodule B C), φ c ∈ T → c = 0 := by
    intro J
    induction J using WellFoundedLT.induction with
    | ind J ih =>
    intro c hc hcT
    by_cases hJ : J = ⊥
    · rwa [hJ, Submodule.bot_smul, Submodule.mem_bot] at hc
    obtain ⟨J', t, f, hlt, ht, hft, hf, hJ'⟩ := step π hπ J hJ
    have e : Λ f (φ c) = φ' (Γ f c) ∧ φ c ∈ (J • ⊤ : Submodule B X) := by
      refine Submodule.smul_induction_on
        (p := fun c => Λ f (φ c) = φ' (Γ f c) ∧ φ c ∈ (J • ⊤ : Submodule B X)) hc
        (fun j hj w _ => ⟨?_, ?_⟩) fun a b ha hb => ⟨?_, ?_⟩
      · rw [map_smul, hX.form f j (hf j hj), hC.form f j (hf j hj), map_smul, hφ]
      · rw [map_smul]; exact Submodule.smul_mem_smul hj trivial
      · simp only [map_add, ha.1, hb.1]
      · rw [map_add]; exact Submodule.add_mem _ ha.2 hb.2
    have e2 : Γ f c = 0 := (h 0 S'.zero_mem).unique
      (by rw [← e.1, zero_sub]; exact T'.neg_mem ((hΛ f J hf _ e.2).2 hcT)) (by simp)
    refine ih J' hlt c ?_ hcT
    simpa using hC.desc ht hft hf hJ' hc (x := 0) (by rw [e2, map_zero])
  intro y hy
  obtain ⟨c, hc⟩ := hs ⊤ y hy (by simp)
  refine ⟨c, hc, fun d hd => sub_eq_zero.1 (hi ⊤ _ (by simp) ?_)⟩
  convert T.sub_mem hc hd using 1
  rw [map_sub]; abel
end UpperTheory.V.Loc.Thick
