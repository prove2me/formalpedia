-- Prove2me | solution 1 for GlobalTheory.NilpFiltration.charpoly_eq_quotient_charpoly_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:46:13.12916+00:00
-- url     : https://prove2.me/submissions/e2d0bd48-5f1a-4dfd-93a4-e913259e7cf6

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_64.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqQuotientCharpolyPow
import Theorems.hex_8a.hex_07.Thm_GlobalTheory_NilpFiltration_charpoly_eq_of_intertwine
import Theorems.hex_b9.hex_64.Thm_GlobalTheory_CuspGL_charpoly_eq_restrict_mul_mapQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
open GlobalTheory GlobalTheory.NilpFiltration
namespace GlobalTheory.NilpFiltration
theorem _root_.solution (K : Type) [Field K] : ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (t T : Module.End K X) (_ : Commute t T) (_ : t ^ (n + 1) = 0)
    (_ : ∀ x, t x = 0 → x ∈ LinearMap.range (t ^ n))
    (hT : LinearMap.range t ≤ (LinearMap.range t).comap T),
    LinearMap.charpoly T =
      (LinearMap.charpoly ((LinearMap.range t).mapQ (LinearMap.range t) T hT)) ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro X _ _ _ t T _ he _ hT
    have ht : t = 0 := by simpa using he
    subst ht
    rw [pow_one]
    have hinj : Function.Injective (LinearMap.range (0 : Module.End K X)).mkQ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, LinearMap.range_zero]
    refine charpoly_eq_of_intertwine
      (LinearEquiv.ofBijective _ ⟨hinj, Submodule.mkQ_surjective _⟩) T _ (fun x => ?_)
    rfl
  | succ n ih =>
    intro X _ _ _ t T hc he hk hT
    have htY : ∀ x ∈ LinearMap.range t, t x ∈ LinearMap.range t := fun x _ => LinearMap.mem_range_self t x
    have hTY : ∀ x ∈ LinearMap.range t, T x ∈ LinearMap.range t := fun x hx => hT hx
    set Y := LinearMap.range t with hYdef
    set t' := t.restrict htY with ht'
    set T' := T.restrict hTY with hT'def
    have hcomm : ∀ x, t (T x) = T (t x) := fun x => LinearMap.congr_fun hc.eq x
    have hc' : Commute t' T' := by
      show t' * T' = T' * t'
      ext x
      simp only [Module.End.mul_apply, t', T', LinearMap.restrict_coe_apply]
      exact hcomm x
    have hpow : ∀ k (x : Y), ((t' ^ k) x : X) = (t ^ k) x := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk =>
        intro x
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
          LinearMap.restrict_coe_apply, ihk]
    have he' : t' ^ (n + 1) = 0 := by
      ext x
      obtain ⟨y, hy⟩ := x.2
      rw [hpow, LinearMap.zero_apply, ZeroMemClass.coe_zero, ← hy, ← Module.End.mul_apply, ← pow_succ, he,
        LinearMap.zero_apply]
    have hk' : ∀ x : Y, t' x = 0 → x ∈ LinearMap.range (t' ^ n) := by
      intro x hx
      have hx' : t x = 0 := by
        have := congrArg Subtype.val hx
        simpa [t', LinearMap.restrict_coe_apply] using this
      obtain ⟨z, hz⟩ := hk x hx'
      refine ⟨⟨t z, LinearMap.mem_range_self t z⟩, Subtype.ext ?_⟩
      rw [hpow, ← Module.End.mul_apply, ← pow_succ, hz]
    have hT' : LinearMap.range t' ≤ (LinearMap.range t').comap T' := by
      rintro y ⟨x, rfl⟩
      show T' (t' x) ∈ LinearMap.range t'
      exact ⟨T' x, by rw [← Module.End.mul_apply, hc'.eq, Module.End.mul_apply]⟩
    have hmain : LinearMap.charpoly T = LinearMap.charpoly T' * LinearMap.charpoly (Y.mapQ Y T hT) :=
      GlobalTheory.CuspGL.charpoly_eq_restrict_mul_mapQ Y T hTY
    let f : X →ₗ[K] Y ⧸ LinearMap.range t' := (LinearMap.range t').mkQ ∘ₗ t.rangeRestrict
    have hf : ∀ x, f x = Submodule.Quotient.mk (⟨t x, LinearMap.mem_range_self t x⟩ : Y) := fun x => rfl
    have hsurj : Function.Surjective f :=
      (Submodule.mkQ_surjective _).comp t.surjective_rangeRestrict
    have hker : LinearMap.ker f = Y := by
      ext x
      rw [LinearMap.mem_ker, hf, Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨w, hw⟩ := y.2
        have h1 : t (x - t w) = 0 := by
          have := congrArg Subtype.val hy
          simp only [t', LinearMap.restrict_coe_apply] at this
          rw [map_sub, ← this, hw, sub_self]
        obtain ⟨z, hz⟩ := hk _ h1
        have h2 : x - t w ∈ Y := by
          rw [← hz, pow_succ', Module.End.mul_apply]
          exact LinearMap.mem_range_self t _
        have h3 := Y.add_mem h2 (LinearMap.mem_range_self t w)
        rwa [sub_add_cancel] at h3
      · rintro ⟨w, rfl⟩
        exact ⟨⟨t w, LinearMap.mem_range_self t w⟩, rfl⟩
    let φ : (X ⧸ Y) ≃ₗ[K] Y ⧸ LinearMap.range t' :=
      (Submodule.quotEquivOfEq Y (LinearMap.ker f) hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
    have hφ : ∀ x, φ (Submodule.Quotient.mk x) = f x := fun x => rfl
    have hq : LinearMap.charpoly (Y.mapQ Y T hT) = LinearMap.charpoly ((LinearMap.range t').mapQ (LinearMap.range t') T' hT') := by
      refine charpoly_eq_of_intertwine φ _ _ (fun a => ?_)
      induction a using Submodule.Quotient.induction_on with
      | H x =>
        rw [Submodule.mapQ_apply, hφ, hφ, hf, hf, Submodule.mapQ_apply]
        congr 1
        exact Subtype.ext (hcomm x)
    rw [hmain, ih Y t' T' hc' he' hk' hT', ← hq, ← pow_succ]
end GlobalTheory.NilpFiltration
