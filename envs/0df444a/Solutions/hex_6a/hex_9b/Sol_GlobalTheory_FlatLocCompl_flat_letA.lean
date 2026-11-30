-- Prove2me | solution 1 for GlobalTheory.FlatLocCompl.flat_letA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:47:18.597447+00:00
-- url     : https://prove2.me/submissions/560a4a7a-7531-482e-a76e-a3a616ae3b1e

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatOverProductPowerSeriesRing
import Theorems.hex_e1.hex_04.Thm_GlobalTheory_FlatLocCompl_flat_of_levels
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.FlatLocCompl
namespace GlobalTheory.FlatLocCompl
theorem _root_.solution (O : Type) [CommRing O] [IsNoetherianRing O] (n : ℕ) [NeZero n] (E : Type) [CommRing E]
    [Algebra (LetA O n) E] (p : ℕ) (hπ : IsUnit (algebraMap (LetA O n) E letπ))
    (hc : IsAdicComplete (Ideal.span {(p : E)}) E)
    (hden : ∀ (x : E) (k : ℕ), ∃ (a : LetA O n) (m : ℕ), x * algebraMap (LetA O n) E (letπ ^ m) -
      algebraMap (LetA O n) E a ∈ Ideal.span {(p : E) ^ k})
    (hsat : ∀ (a : LetA O n) (k : ℕ), algebraMap (LetA O n) E a ∈ Ideal.span {(p : E) ^ k} →
      ∃ b : LetA O n, a = (p : LetA O n) ^ k * b) :
    Module.Flat (LetA O n) E := by
  let B := Localization.Away (letπ : LetA O n)
  let g : B →+* E := IsLocalization.Away.lift (S := B) (letπ : LetA O n) hπ
  letI : Algebra B E := g.toAlgebra
  have hg : ∀ a : LetA O n, algebraMap B E (algebraMap (LetA O n) B a) = algebraMap (LetA O n) E a :=
    fun a => IsLocalization.Away.lift_eq (S := B) (letπ : LetA O n) hπ a
  haveI : IsScalarTower (LetA O n) B E := IsScalarTower.of_algebraMap_eq fun a => (hg a).symm
  have hp : algebraMap B E (p : B) = (p : E) := map_natCast _ _
  haveI : Module.Flat B E := by
    refine flat_of_levels (p : B) (by rwa [hp]) ?_ ?_
    · intro b k hb
      rw [hp] at hb
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (letπ : LetA O n)) b
      have h1 : IsLocalization.mk' B a s * algebraMap (LetA O n) B s = algebraMap (LetA O n) B a :=
        IsLocalization.mk'_spec B a s
      have h2 : algebraMap (LetA O n) E a ∈ Ideal.span {(p : E) ^ k} := by
        rw [← hg, ← h1, map_mul]
        exact Ideal.mul_mem_right _ _ hb
      obtain ⟨c, rfl⟩ := hsat a k h2
      refine Ideal.mem_span_singleton.2 ⟨IsLocalization.mk' B c s, ?_⟩
      show IsLocalization.mk' B ((p : LetA O n) ^ k * c) s = (p : B) ^ k * IsLocalization.mk' B c s
      rw [← IsLocalization.mul_mk'_eq_mk'_of_mul, map_pow, map_natCast]
    · intro y k
      obtain ⟨a, m, h⟩ := hden y k
      let s : Submonoid.powers (letπ : LetA O n) := ⟨letπ ^ m, m, rfl⟩
      refine ⟨IsLocalization.mk' B a s, ?_⟩
      rw [hp]
      have h1 : IsLocalization.mk' B a s * algebraMap (LetA O n) B (letπ ^ m) = algebraMap (LetA O n) B a :=
        IsLocalization.mk'_spec B a s
      have h2 : algebraMap B E (IsLocalization.mk' B a s) * algebraMap (LetA O n) E (letπ ^ m) =
          algebraMap (LetA O n) E a := by rw [← hg, ← hg, ← map_mul, h1]
      obtain ⟨v, hv⟩ := hπ.pow m
      rw [← map_pow] at hv
      have h3 : algebraMap B E (IsLocalization.mk' B a s) - y =
          -((y * algebraMap (LetA O n) E (letπ ^ m) - algebraMap (LetA O n) E a) * ↑v⁻¹) := by
        rw [← h2, ← hv, neg_mul_eq_neg_mul, neg_sub, ← sub_mul, mul_assoc, Units.mul_inv, mul_one]
      rw [h3]
      exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ h)
  exact Module.Flat.trans (LetA O n) B E
end GlobalTheory.FlatLocCompl
