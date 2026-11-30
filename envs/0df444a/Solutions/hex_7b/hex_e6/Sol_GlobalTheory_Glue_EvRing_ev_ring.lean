-- Prove2me | solution 1 for GlobalTheory.Glue.EvRing.ev_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:06:44.257064+00:00
-- url     : https://prove2.me/submissions/fdfa76d7-6bdf-4438-9f9e-d607266a863d

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Theorems.hex_37.hex_4a.Thm_GlobalTheory_Glue_EvRing_zp_eq
import Theorems.hex_c5.hex_2e.Thm_GlobalTheory_Glue_EvRing_thL_coeff
import Theorems.hex_16.hex_05.Thm_GlobalTheory_Glue_EvRing_thL_mul
import Theorems.hex_d5.hex_d4.Thm_GlobalTheory_Glue_EvRing_thL_neg
import Theorems.hex_d4.hex_89.Thm_GlobalTheory_Glue_EvRing_ev_of_fintype
import Theorems.hex_ae.hex_2f.Thm_GlobalTheory_Glue_EvRing_repr
import Theorems.hex_8d.hex_48.Thm_GlobalTheory_Glue_EvRing_isAlgZp_mul
import Theorems.hex_a1.hex_b3.Thm_GlobalTheory_Glue_EvRing_isAlgZp_gal
import Theorems.hex_1c.hex_30.Thm_GlobalTheory_K5_Basic_isInt_gal
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_K5_Basic_qq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvRing
open GlobalTheory.K5.Basic
namespace GlobalTheory.Glue.EvRing
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ (T : GlobalTheory.K5.Tower p Ω) (n : ℕ), ∀ (ψ : O0 p →+* Ω), IsReb T n ψ →
    (∀ (C D : HahnSeries ℤ Ω) (x x' y y' : Ω), Ev ψ C.coeff x x' → Ev ψ D.coeff y y' →
      Ev ψ (C * D).coeff (x * y) (x' * y + x * y') ∧ Ev ψ (C + D).coeff (x + y) (x' + y') ∧
      Ev ψ (C - D).coeff (x - y) (x' - y')) ∧
    (∀ (c : ℤ → Ω) (x x' : Ω), Ev ψ c x x' → IsInt p x ∧ IsInt p x' ∧ (∃ C : HahnSeries ℤ Ω, C.coeff = c) ∧
      (∃ x'', Ev ψ (fun r => (r : Ω) * c r) x' x'') ∧
      (∀ e : Ω, IsInt p e → IsAlgZp p e → Ev ψ (fun r => e * c r) (e * x) (e * x')) ∧
      ∀ g : Gal p Ω, g (T.qq n) = T.qq n → Ev ψ (fun r => g (c r)) (g x) (g x')) := by
  intro p hp Ω _ _ _ T n ψ hreb
  refine ⟨?_, ?_⟩
  · rintro C D x x' y y' ⟨d, e, a, he, hc, hx, hx'⟩ ⟨d', f, b, hf, hd, hy, hy'⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ev_of_fintype (ι := Fin d × Fin d') ψ _ _ _ (fun ts => e ts.1 * f ts.2)
        (fun ts => a ts.1 * b ts.2) (fun ts => ⟨IsIntegral.mul (he _).1 (hf _).1, isAlgZp_mul (he _).2 (hf _).2⟩)
        (fun r => ?_) ?_ ?_
      · rw [repr e a C hc, repr f b D hd, Finset.sum_mul_sum, HahnSeries.coeff_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [HahnSeries.coeff_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [show HahnSeries.C (e t) * (a t).map (zpH p Ω).toNonUnitalRingHom *
            (HahnSeries.C (f s) * (b s).map (zpH p Ω).toNonUnitalRingHom) =
            HahnSeries.C (e t * f s) * (a t * b s).map (zpH p Ω).toNonUnitalRingHom by
          rw [HahnSeries.map_mul, map_mul]; ring]
        rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.map_coeff]
        rfl
      · rw [hx, hy, Finset.sum_mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [map_mul]
        ring
      · rw [hx, hx', hy, hy', Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [thL_mul, map_add, map_mul]
        ring
    · refine ev_of_fintype (ι := Fin d ⊕ Fin d') ψ _ _ _ (Sum.elim e f) (Sum.elim a b)
        (by rintro (t | t) <;> simp [he, hf]) (fun r => ?_) ?_ ?_
      · simp [Fintype.sum_sum_type, hc, hd]
      · simp [Fintype.sum_sum_type, hx, hy]
      · simp [Fintype.sum_sum_type, hx', hy']
    · refine ev_of_fintype (ι := Fin d ⊕ Fin d') ψ _ _ _ (Sum.elim e f) (Sum.elim a fun s => -b s)
        (by rintro (t | t) <;> simp [he, hf]) (fun r => ?_) ?_ ?_
      · simp [Fintype.sum_sum_type, hc, hd, zp_eq, sub_eq_add_neg]
      · simp [Fintype.sum_sum_type, hx, hy, sub_eq_add_neg]
      · simp [Fintype.sum_sum_type, hx', hy', thL_neg, sub_eq_add_neg]
  · rintro c x x' ⟨d, e, a, he, hc, hx, hx'⟩
    have hq : IsIntegral (O0 p) (T.qq n) :=
      IsIntegral.of_pow (pow_pos hp.out.pos n) (by rw [qq_pow]; exact isIntegral_algebraMap)
    have hmem : ∀ y, ψ y ∈ Algebra.adjoin (O0 p) {T.qq n} := fun y => by
      have : ψ y ∈ ψ.range := ⟨y, rfl⟩
      rw [hreb.rng] at this
      exact this
    have hint : ∀ y, IsInt p (ψ y) := fun y => adjoin_le_integralClosure hq (hmem y)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx]; exact IsIntegral.sum _ fun t _ => IsIntegral.mul (he t).1 (hint _)
    · rw [hx']; exact IsIntegral.sum _ fun t _ => IsIntegral.mul (he t).1 (hint _)
    · refine ⟨∑ t, HahnSeries.C (e t) * (a t).map (zpH p Ω).toNonUnitalRingHom, funext fun r => ?_⟩
      rw [hc r, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.map_coeff]
      rfl
    · refine ⟨_, ev_of_fintype ψ _ x' _ e (fun t => thL (a t)) he (fun r => ?_) hx' rfl⟩
      rw [hc r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [thL_coeff, zp_eq, zp_eq, map_mul, map_intCast]
      ring
    · intro e0 hi ha
      refine ev_of_fintype ψ _ _ _ (fun t => e0 * e t) a
        (fun t => ⟨IsIntegral.mul hi (he t).1, isAlgZp_mul ha (he t).2⟩) (fun r => ?_) ?_ ?_
      · rw [hc r, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      · rw [hx, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      · rw [hx', Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    · intro g hg
      have hfix : ∀ y, g (ψ y) = ψ y := fun y =>
        (AlgHom.eqOn_adjoin_iff (φ := (g : Ω →ₐ[O0 p] Ω)) (ψ := AlgHom.id (O0 p) Ω) (s := {T.qq n})).2
          (by intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact hg) (hmem y)
      refine ev_of_fintype ψ _ _ _ (fun t => g (e t)) a
        (fun t => ⟨isInt_gal g (he t).1, isAlgZp_gal g (he t).2⟩) (fun r => ?_) ?_ ?_
      · rw [hc r, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul]
        congr 1
        exact g.commutes _
      · rw [hx, map_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [map_mul, hfix]
      · rw [hx', map_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [map_mul, hfix]
end GlobalTheory.Glue.EvRing
