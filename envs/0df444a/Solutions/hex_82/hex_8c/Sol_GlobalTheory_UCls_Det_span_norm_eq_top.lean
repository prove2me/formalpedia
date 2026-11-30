-- Prove2me | solution 1 for GlobalTheory.UCls.Det.span_norm_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:11.449682+00:00
-- url     : https://prove2.me/submissions/691215fc-a8a8-4bee-baf9-33e152d10c0c

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Theorems.hex_d0.hex_90.Thm_GlobalTheory_UCls_Det_exists_sub_notMem
import Theorems.hex_69.hex_1b.Thm_GlobalTheory_UCls_Det_herm_add_left
import Theorems.hex_c2.hex_e6.Thm_GlobalTheory_UCls_Det_herm_add_right
import Theorems.hex_c6.hex_e3.Thm_GlobalTheory_UCls_Det_herm_smul_left
import Theorems.hex_d6.hex_5a.Thm_GlobalTheory_UCls_Det_herm_symm
import Theorems.hex_15.hex_33.Thm_GlobalTheory_UCls_Det_exists_herm_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.UCls.Det
theorem _root_.solution (hE : Unr E) (hr : 1 ≤ r) {G : Matrix (Fin r) (Fin r) E}
    {Λ : Submodule (𝓞 E) (Fin r → E)} (h : SelfDualLat G Λ) :
    Ideal.span {n : 𝓞 (maximalRealSubfield E) | ∃ x ∈ Λ,
      algebraMap (maximalRealSubfield E) E n = herm G x x} = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 E) m
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1
      (FaithfulSMul.algebraMap_injective (𝓞 (maximalRealSubfield E)) (𝓞 E))]; exact bot_le)
  have : Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) := hE
  have hint : ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ (herm G x y) := fun x hx => (h.2.2.2.2 x).2 hx
  obtain ⟨t, ht⟩ := exists_sub_notMem (IsCMField.ringOfIntegersComplexConj E).toAlgHom (by
    by_contra hc
    push Not at hc
    apply IsCMField.complexConj_ne_one E
    ext x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have hc' : ∀ s : 𝓞 E, IsCMField.complexConj E (algebraMap (𝓞 E) E s) = algebraMap (𝓞 E) E s :=
      fun s => congrArg (fun z : 𝓞 E => (z : E)) (hc s)
    simp [hc']) P hP.ne_top
  have hn : ∀ x (hx : x ∈ Λ), (⟨herm G x x, hint x hx x hx⟩ : 𝓞 E) ∈ P := by
    intro x hx
    have hfix := (IsCMField.complexConj_eq_self_iff E _).1 (herm_symm G h.1 x x)
    have hi : IsIntegral ℤ (⟨herm G x x, hfix⟩ : maximalRealSubfield E) :=
      (isIntegral_algebraMap_iff (algebraMap (maximalRealSubfield E) E).injective).1 (hint x hx x hx)
    have h1 : (⟨_, hi⟩ : 𝓞 (maximalRealSubfield E)) ∈ m := hIm (Ideal.subset_span ⟨x, hx, rfl⟩)
    rw [← hPm] at h1
    exact h1
  have htr : ∀ x (hx : x ∈ Λ) y (hy : y ∈ Λ),
      (⟨herm G x y, hint x hx y hy⟩ + ⟨herm G y x, hint y hy x hx⟩ : 𝓞 E) ∈ P := by
    intro x hx y hy
    have := P.sub_mem (P.sub_mem (hn _ (Λ.add_mem hx hy)) (hn x hx)) (hn y hy)
    convert this using 1
    apply RingOfIntegers.ext
    change herm G x y + herm G y x = herm G (x + y) (x + y) - herm G x x - herm G y y
    rw [herm_add_left, herm_add_right, herm_add_right]; ring
  refine exists_herm_notMem hr h P hP.ne_top fun x hx y hy => ⟨⟨herm G x y, hint x hx y hy⟩, ?_, rfl⟩
  have h1 := P.sub_mem (htr _ (Λ.smul_mem t hx) y hy)
    (P.mul_mem_left (IsCMField.ringOfIntegersComplexConj E t) (htr x hx y hy))
  refine (hP.isPrime.mem_or_mem ?_).resolve_left ht
  convert h1 using 1
  apply RingOfIntegers.ext
  change ((t : E) - IsCMField.complexConj E t) * herm G x y = herm G ((t : E) • x) y + herm G y ((t : E) • x)
    - IsCMField.complexConj E t * (herm G x y + herm G y x)
  rw [← herm_symm G h.1 ((t : E) • x) y, herm_smul_left, map_mul, herm_symm G h.1]
  ring
end GlobalTheory.UCls.Det
