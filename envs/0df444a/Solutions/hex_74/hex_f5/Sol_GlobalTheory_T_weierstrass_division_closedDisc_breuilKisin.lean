-- Prove2me | solution 1 for GlobalTheory.T.weierstrass_division_closedDisc_breuilKisin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:13:40.306108+00:00
-- url     : https://prove2.me/submissions/0edf0ca1-85e7-4c95-b14f-889df2b7e3b4

import Mathlib
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisinStatement
import Definitions.hex_30.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemBallOfGaugeLt
import Theorems.hex_00.hex_6f.Thm_GlobalTheory_BSP_DiscZero_dvd_of_norm_le
import Theorems.hex_33.hex_be.Thm_GlobalTheory_BSP_DiscZero_l_pos
import Theorems.hex_70.hex_76.Thm_GlobalTheory_BSP_DiscZero_mem_range_of_norm_lt
import Theorems.hex_ad.hex_ee.Thm_GlobalTheory_BSP_DiscZero_norm_alg_l_pow_mul_le
import Theorems.hex_25.hex_97.Thm_GlobalTheory_BSP_DiscZero_norm_alg_pow_mul
import Theorems.hex_8c.hex_c2.Thm_GlobalTheory_BSP_DiscZero_norm_mul_pre
import Theorems.hex_ba.hex_29.Thm_GlobalTheory_BSP_DiscZero_norm_ofPre_sub
import Theorems.hex_98.hex_79.Thm_GlobalTheory_BSP_DiscZero_norm_toDisc_unit
import Theorems.hex_54.hex_75.Thm_GlobalTheory_BSP_DiscZero_one_lt_l
import Theorems.hex_c0.hex_a1.Thm_GlobalTheory_BSP_WDiv_Div_add
import Theorems.hex_b7.hex_db.Thm_GlobalTheory_BSP_WDiv_Div_lmul
import Theorems.hex_9c.hex_2a.Thm_GlobalTheory_BSP_WDiv_Div_mono
import Theorems.hex_97.hex_bb.Thm_GlobalTheory_BSP_WDiv_alg_mem_ball
import Theorems.hex_80.hex_58.Thm_GlobalTheory_BSP_WDiv_coe_sum_fin
import Theorems.hex_06.hex_0e.Thm_GlobalTheory_BSP_WDiv_div_ball
import Theorems.hex_5d.hex_5c.Thm_GlobalTheory_BSP_WDiv_eq_X_pow_add
import Theorems.hex_e1.hex_36.Thm_GlobalTheory_BSP_WDiv_exists_div
import Theorems.hex_10.hex_91.Thm_GlobalTheory_BSP_WDiv_isDiscMap_cMap
import Theorems.hex_98.hex_56.Thm_GlobalTheory_BSP_WDiv_lpow_mem
import Theorems.hex_7e.hex_f5.Thm_GlobalTheory_BSP_denseRange_ofPre
import Theorems.hex_2b.hex_a6.Thm_GlobalTheory_BSP_norm_toDisc_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped NNReal
namespace GlobalTheory.BSP
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
end GlobalTheory.BSP
end
end
section
noncomputable section
open scoped NNReal
namespace GlobalTheory.BSP
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
end GlobalTheory.BSP
end
end
section
noncomputable section
open scoped NNReal
namespace GlobalTheory.BSP
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
end GlobalTheory.BSP
end
end
section
noncomputable section
open scoped NNReal
namespace GlobalTheory.BSP
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
end GlobalTheory.BSP
end
end
section
noncomputable section
open scoped NNReal
namespace GlobalTheory.BSP
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
end GlobalTheory.BSP
end
end
section
noncomputable section
open scoped NNReal
namespace GlobalTheory.BSP
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
end GlobalTheory.BSP
end
end
section
noncomputable section
open scoped NNReal
namespace GlobalTheory.BSP
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
section Map
variable {l u ρ} {A' : Type} [CommRing A'] {u' : A'} {ρ' : ℝ≥0}
end Map
end GlobalTheory.BSP
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
namespace GlobalTheory.BSP.WDiv
section General
variable (l : ℕ) {R : Type} [CommRing R] (ρ : ℝ≥0) (E : R⟦X⟧) (e : ℕ)
variable {l ρ E e}
theorem div_disc [hl : Fact l.Prime] (hρ0 : 0 < ρ)
    (hm : ∀ (b : ℕ) (a : R⟦X⟧), Div l ρ E e ((ρ : ℝ) ^ b / (ρ : ℝ) ^ e) (algebraMap R⟦X⟧ _ (X ^ b * a)))
    (y : Disc l (X : R⟦X⟧) ρ) : ∃ (q : Disc l (X : R⟦X⟧) ρ) (c : Fin e → Disc l (0 : R) 1),
      y = toDisc l X ρ E * q + ∑ i, cMap l R ρ (c i) * toDisc l X ρ (X ^ (i : ℕ)) := by
  have h0 : (0 : ℝ) < ρ := hρ0
  set ι : Disc l (0 : R) 1 →+* Disc l (X : R⟦X⟧) ρ := cMap l R ρ with hι
  have hιm : IsDiscMap C ι := isDiscMap_cMap
  have hιp : ∀ x, ι (ofPre l (0 : R) 1 x) = ofPre l X ρ (preMap l (0 : R) 1 (X : R⟦X⟧) ρ C x) := by
    have e : ι.comp (ofPre l (0 : R) 1) = (ofPre l X ρ).comp (preMap l (0 : R) 1 (X : R⟦X⟧) ρ C) :=
      IsLocalization.ringHom_ext (Submonoid.powers (l : R)) (RingHom.ext fun a =>
        (hιm.ext a).trans (congrArg (ofPre l X ρ) (preMap_alg (l := l) (u := (0 : R)) (ρ := 1) (u' := (X : R⟦X⟧))
          (ρ' := ρ) (C : R →+* R⟦X⟧) a)).symm)
    exact fun x => RingHom.congr_fun e x
  let f0 : (Disc l (X : R⟦X⟧) ρ × (Fin e → Disc l (0 : R) 1)) →+ Disc l (X : R⟦X⟧) ρ :=
    { toFun := fun g => toDisc l X ρ E * g.1 + ∑ i, ι (g.2 i) * toDisc l X ρ (X ^ (i : ℕ))
      map_zero' := by simp
      map_add' := fun g g' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        ring }
  have hb : ∀ g, ‖f0 g‖ ≤ (1 + e) * ‖g‖ := fun g => by
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul (norm_toDisc_le _) (norm_fst_le g) (norm_nonneg _) zero_le_one)) ((norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ ‖g‖ fun i _ => ?_).trans (by simp)
    refine (norm_mul_le _ _).trans ((mul_le_mul ((hιm.norm_le _).trans ((norm_le_pi_norm _ i).trans
      (norm_snd_le g))) (norm_toDisc_le _) (norm_nonneg _) (norm_nonneg _)).trans (mul_one _).le)
  let f := f0.mkNormedAddGroupHom _ hb
  have hs : f.SurjectiveOnWith (ofPre l (X : R⟦X⟧) ρ).toAddMonoidHom.range (2 / (ρ : ℝ) ^ e) := by
    rintro _ ⟨x, rfl⟩
    change ∃ g, f0 g = ofPre l X ρ x ∧ ‖g‖ ≤ _ * ‖ofPre l X ρ x‖
    rcases (norm_nonneg (ofPre l X ρ x)).eq_or_lt with h | h
    · exact ⟨0, by rw [map_zero, norm_eq_zero.1 h.symm], by rw [← h]; simp⟩
    · have hx : x ∈ ball l (X : R⟦X⟧) ρ (2 * ‖ofPre l X ρ x‖) :=
        mem_ball_of_gauge_lt _ _ _ (by rw [← norm_ofPre]; linarith)
      obtain ⟨q, hq, c, hc, h2⟩ := div_ball hl.out.pos hρ0 hm hx 1
      rw [one_smul] at h2
      have hp : 0 < 2 * ‖ofPre l X ρ x‖ / (ρ : ℝ) ^ e := by positivity
      refine ⟨(ofPre _ _ _ q, fun i => ofPre _ _ _ (c i)), ?_, ?_⟩
      · conv_rhs => rw [h2]
        simp only [f0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_mul, map_sum, hιp]
        rfl
      · rw [div_mul_eq_mul_div]
        refine max_le ?_ ((pi_norm_le_iff_of_nonneg hp.le).2 fun i => ?_)
        · exact (norm_ofPre _ _ _ _).trans_le (gauge_le _ _ _ hp hq)
        · exact (norm_ofPre _ _ _ _).trans_le (gauge_le _ _ _ hp (hc i))
  obtain ⟨g, hg, -⟩ := controlled_closure_of_complete (by positivity) one_pos hs y (denseRange_ofPre l X ρ y)
  exact ⟨g.1, g.2, hg.symm⟩
end General
end GlobalTheory.BSP.WDiv
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
namespace GlobalTheory.BSP.WDiv
section General
variable (l : ℕ) {R : Type} [CommRing R] (ρ : ℝ≥0) (E : R⟦X⟧) (e : ℕ)
variable {l ρ E e}
theorem div_disc_poly [hl : Fact l.Prime] (hρ0 : 0 < ρ)
    (hm : ∀ (b : ℕ) (a : R⟦X⟧), Div l ρ E e ((ρ : ℝ) ^ b / (ρ : ℝ) ^ e) (algebraMap R⟦X⟧ _ (X ^ b * a)))
    (hk0 : ∀ x : Disc l (0 : R) 1, ‖x‖ ≤ 1 → ∃ w, x = toDisc l (0 : R) 1 w)
    (y : Disc l (X : R⟦X⟧) ρ) : ∃ (q : Disc l (X : R⟦X⟧) ρ) (k : ℕ) (r : Polynomial R), r.degree < e ∧
      ((l : ℕ) : Disc l (X : R⟦X⟧) ρ) ^ k * y = toDisc l X ρ E * q + toDisc l X ρ (r : R⟦X⟧) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl.out.pos
  have hl1 : (1 : ℝ) < l := Nat.one_lt_cast.2 hl.out.one_lt
  obtain ⟨q, c, h⟩ := div_disc hρ0 hm y
  have hln : ‖((l : ℕ) : Disc l (0 : R) 1)‖ ≤ (l : ℝ)⁻¹ := by
    have := gauge_le _ _ _ (by positivity) (lpow_mem hl.out.pos (0 : R) 1 1 0)
    rw [← norm_ofPre] at this
    simpa using this
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖c‖) hl1
  have hw : ∀ i, ∃ w, ((l : ℕ) : Disc l (0 : R) 1) ^ (k + 1) * c i = toDisc l (0 : R) 1 w := fun i => by
    refine hk0 _ ((norm_mul_le _ _).trans ?_)
    have h1 : ‖((l : ℕ) : Disc l (0 : R) 1) ^ (k + 1)‖ ≤ ((l : ℝ)⁻¹) ^ (k + 1) :=
      (norm_pow_le' _ k.succ_pos).trans (by gcongr)
    have h2 : ‖c i‖ ≤ (l : ℝ) ^ (k + 1) :=
      (norm_le_pi_norm c i).trans (hk.le.trans (pow_le_pow_right₀ hl1.le k.le_succ))
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_pow, inv_mul_cancel₀ hl0.ne', one_pow]
  choose w hw using hw
  refine ⟨((l : ℕ) : Disc l (X : R⟦X⟧) ρ) ^ (k + 1) * q, k + 1,
    ∑ i, Polynomial.C (w i) * Polynomial.X ^ (i : ℕ), Polynomial.degree_sum_fin_lt w, ?_⟩
  rw [h, coe_sum_fin, map_sum, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← isDiscMap_cMap.ext, ← hw, map_mul (cMap l R ρ), map_pow (cMap l R ρ), map_natCast, mul_assoc]
end General
end GlobalTheory.BSP.WDiv
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
namespace GlobalTheory.BSP.WDiv
section General
variable (l : ℕ) {R : Type} [CommRing R] (ρ : ℝ≥0) (E : R⟦X⟧) (e : ℕ)
variable {l ρ E e}
theorem div_monomial (hl : 0 < l) (he : 0 < e) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ : 1 ≤ (ρ : ℝ) ^ e * l)
    (z : R⟦X⟧) (hE : E = X ^ e + (l : R⟦X⟧) * z)
    (hdiv : ∀ a : R⟦X⟧, ∃ (q : R⟦X⟧) (c : Fin e → R), a = E * q + ∑ i, C (c i) * X ^ (i : ℕ)) (b : ℕ) :
    ∀ a : R⟦X⟧, Div l ρ E e ((ρ : ℝ) ^ b / (ρ : ℝ) ^ e) (algebraMap R⟦X⟧ _ (X ^ b * a)) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have h0 : (0 : ℝ) < ρ := hρ0
  have h1 : (ρ : ℝ) ≤ 1 := hρ1
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a
  rcases lt_or_ge b e with hb | hb
  · obtain ⟨q, c, h⟩ := hdiv (X ^ b * a)
    refine Div.mono (s := 1) ⟨algebraMap _ _ q, by simpa using alg_mem_ball (l := l) (X : R⟦X⟧) ρ 0 q,
      fun i => algebraMap _ _ (c i), fun i => by simpa using alg_mem_ball (l := l) (0 : R) 1 0 (c i), ?_⟩ ?_
    · rw [h]
      simp only [preMap_alg, map_add, map_mul, map_sum]
    · rw [one_le_div (by positivity)]
      exact pow_le_pow_of_le_one h0.le h1 hb.le
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    have e1 : algebraMap R⟦X⟧ (PreDisc l (X : R⟦X⟧) ρ) (X ^ (b + e) * a) =
        algebraMap R⟦X⟧ _ E * algebraMap R⟦X⟧ _ (X ^ b * a) +
        algebraMap R⟦X⟧ _ ((l : R⟦X⟧) ^ 1) * IsLocalization.Away.invSelf (l : R⟦X⟧) ^ 0 *
          algebraMap R⟦X⟧ _ (X ^ b * (-z * a)) := by
      rw [pow_zero, mul_one, ← map_mul, ← map_mul, ← map_add, hE]
      congr 1
      ring
    rw [e1]
    refine Div.add ⟨algebraMap _ _ (X ^ b * a), ?_, 0, fun _ => zero_mem _, by simp⟩ (((ih b (by omega) _).lmul hl 1 0).mono ?_)
    · rw [pow_add, mul_div_assoc, div_self (by positivity), mul_one]
      exact alg_mem_ball _ _ _ _
    · rw [pow_add, pow_zero, pow_one, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (ρ : ℝ) ^ b * (ρ : ℝ) ^ e := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hρ this]
end General
end GlobalTheory.BSP.WDiv
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
theorem exists_of_norm_le (x : Dk) (hx : ‖x‖ ≤ 1) : ∃ w : 𝕎k, x = toDisc l (0 : 𝕎k) 1 w := by
  have hε : ∀ j : ℕ, (0 : ℝ) < 1 / (2 * (l : ℝ) ^ j) := fun j => by have := l_pos (l := l); positivity
  choose y hy using fun j : ℕ => (denseRange_ofPre l (0 : 𝕎k) 1).exists_dist_lt x (hε j)
  simp only [dist_eq_norm] at hy
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.out.two_le
  have hεle : ∀ j : ℕ, 1 / (2 * (l : ℝ) ^ j) ≤ 1 / 2 := fun j => by
    have : (1 : ℝ) ≤ (l : ℝ) ^ j := one_le_pow₀ one_lt_l.le
    gcongr
    linarith
  have hbd : ∀ j, ‖y j‖ < l := fun j => by
    have h1 : ‖ofPre l (0 : 𝕎k) 1 (y j)‖ ≤ ‖x‖ + ‖x - ofPre l (0 : 𝕎k) 1 (y j)‖ := by
      have := norm_sub_le x (x - ofPre l (0 : 𝕎k) 1 (y j))
      rwa [sub_sub_cancel] at this
    rw [norm_ofPre] at h1
    have := hy j
    have := hεle j
    show gauge l (0 : 𝕎k) 1 (y j) < l
    linarith
  choose w hw using fun j => mem_range_of_norm_lt (y j) (hbd j)
  have hcau : ∀ {m n : ℕ}, m ≤ n → (l : 𝕎k) ^ m ∣ w m - w n := fun {m n} hmn => by
    refine dvd_of_norm_le _ m ?_
    have h1 : ‖ofPre l (0 : 𝕎k) 1 (y m) - ofPre l (0 : 𝕎k) 1 (y n)‖ ≤
        ‖x - ofPre l (0 : 𝕎k) 1 (y m)‖ + ‖x - ofPre l (0 : 𝕎k) 1 (y n)‖ := by
      have := norm_sub_le (x - ofPre l (0 : 𝕎k) 1 (y n)) (x - ofPre l (0 : 𝕎k) 1 (y m))
      rw [sub_sub_sub_cancel_left] at this
      linarith
    have e : y m - y n = algebraMap (𝕎k) (Pk) (w m - w n) := by rw [hw m, hw n, map_sub]
    rw [norm_ofPre_sub, e] at h1
    have h2 : 1 / (2 * (l : ℝ) ^ n) ≤ 1 / (2 * (l : ℝ) ^ m) :=
      one_div_le_one_div_of_le (mul_pos two_pos (pow_pos l_pos m))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_lt_l.le hmn) zero_le_two)
    have := hy m
    have := hy n
    have h3 : 1 / (2 * (l : ℝ) ^ m) + 1 / (2 * (l : ℝ) ^ m) = 1 / (l : ℝ) ^ m := by
      field_simp; ring
    linarith
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(l : 𝕎k)}) w fun {m n} hmn => by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hcau hmn
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hL
  refine ⟨L, ?_⟩
  have hb : ∀ n : ℕ, ‖toDisc l (0 : 𝕎k) 1 L - x‖ ≤ 2 * (1 / (l : ℝ)) ^ n := fun n => by
    obtain ⟨z, hz⟩ := hL n
    have h1 : ‖toDisc l (0 : 𝕎k) 1 L - x‖ ≤
        ‖toDisc l (0 : 𝕎k) 1 L - ofPre l (0 : 𝕎k) 1 (y n)‖ + ‖x - ofPre l (0 : 𝕎k) 1 (y n)‖ := by
      have := norm_sub_le (toDisc l (0 : 𝕎k) 1 L - ofPre l (0 : 𝕎k) 1 (y n)) (x - ofPre l (0 : 𝕎k) 1 (y n))
      rwa [sub_sub_sub_cancel_right] at this
    have h2 : ‖toDisc l (0 : 𝕎k) 1 L - ofPre l (0 : 𝕎k) 1 (y n)‖ ≤ 1 / (l : ℝ) ^ n := by
      rw [show toDisc l (0 : 𝕎k) 1 L = ofPre l (0 : 𝕎k) 1 (algebraMap (𝕎k) (Pk) L) from rfl,
        norm_ofPre_sub, norm_sub_rev, hw n, ← map_sub, hz]
      exact norm_alg_l_pow_mul_le z n
    have := hy n
    have := hεle n
    have h3 : 1 / (2 * (l : ℝ) ^ n) ≤ 1 / (l : ℝ) ^ n :=
      one_div_le_one_div_of_le (pow_pos l_pos n) (by linarith [pow_pos (l_pos (l := l)) n])
    rw [div_pow, one_pow]
    linarith
  by_contra hne
  have hpos : 0 < ‖toDisc l (0 : 𝕎k) 1 L - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hpos)
    ((div_lt_one (l_pos (l := l))).2 one_lt_l)
  linarith [hb n]
end GlobalTheory.BSP.DiscZero
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
theorem norm_mul_disc (x y : Dk) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  refine (denseRange_ofPre l (0 : 𝕎k) 1).induction_on x
    (isClosed_eq (continuous_norm.comp (continuous_id.mul continuous_const))
      (continuous_norm.mul continuous_const)) fun a => ?_
  refine (denseRange_ofPre l (0 : 𝕎k) 1).induction_on y
    (isClosed_eq (continuous_norm.comp (continuous_const.mul continuous_id))
      (continuous_const.mul continuous_norm)) fun b => ?_
  rw [← map_mul, norm_ofPre, norm_ofPre, norm_ofPre]
  exact norm_mul_pre a b
end GlobalTheory.BSP.DiscZero
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
theorem toDisc_injective : Function.Injective (toDisc l (0 : 𝕎k) 1) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => by_contra fun hw0 => ?_
  obtain ⟨m, v, rfl⟩ := WittVector.exists_eq_pow_p_mul' w hw0
  have h := (norm_ofPre l (0 : 𝕎k) 1 _).symm.trans (congrArg norm hw)
  rw [norm_zero] at h
  have h2 := norm_alg_pow_mul v m
  rw [norm_preDisc, h] at h2
  exact (one_div_pos.2 (pow_pos l_pos m)).ne h2
end GlobalTheory.BSP.DiscZero
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory.BSP.DiscZero
theorem GlobalTheory.BSP.disc_zero_one : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K),
    (∀ x y : Disc l (0 : Wq l bk.a) 1, ‖x * y‖ = ‖x‖ * ‖y‖) ∧
    (∀ x : Disc l (0 : Wq l bk.a) 1, ‖x‖ ≤ 1 → ∃ w, x = toDisc l (0 : Wq l bk.a) 1 w) ∧
    Function.Injective (toDisc l (0 : Wq l bk.a) 1) ∧
    ∀ w : Wq l bk.a, IsUnit w → ‖toDisc l (0 : Wq l bk.a) 1 w‖ = 1 := by
  intro l _ K bk
  exact ⟨norm_mul_disc, exists_of_norm_le, toDisc_injective, norm_toDisc_unit⟩
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.closedDiscGaugeCompletion_zero_one_properties : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), (∀ x y : Disc l (0 : Wq l bk.a) 1, ‖x * y‖ = ‖x‖ * ‖y‖) ∧ (∀ x : Disc l (0 : Wq l bk.a) 1, ‖x‖ ≤ 1 → ∃ w, x = toDisc l (0 : Wq l bk.a) 1 w) ∧ Function.Injective (toDisc l (0 : Wq l bk.a) 1) ∧ ∀ w : Wq l bk.a, IsUnit w → ‖toDisc l (0 : Wq l bk.a) 1 w‖ = 1 := by
  first | exact @GlobalTheory.BSP.disc_zero_one | exact GlobalTheory.BSP.disc_zero_one | (intros; apply GlobalTheory.BSP.disc_zero_one <;> assumption)
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
namespace GlobalTheory.BSP.WDiv
theorem weierstrass_div : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), bk.ρ₀ ≤ ρ → ρ < 1 →
    ∀ y : bk.DS ρ, ∃ (q : bk.DS ρ) (k : ℕ) (r : Polynomial (Wq l bk.a)), r.degree < bk.Ep.degree ∧
      ((l : ℕ) : bk.DS ρ) ^ k * y = toDisc l (X : bk.S) ρ bk.E * q + toDisc l (X : bk.S) ρ (r : bk.S) := by
  intro l hl K bk ρ hρ hρ1 y
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl.out.pos
  have hl1 : (1 : ℝ) < l := Nat.one_lt_cast.2 hl.out.one_lt
  have he := bk.deg_pos
  have hρ0 : 0 < ρ := lt_of_lt_of_le (NNReal.rpow_pos (Nat.cast_pos.2 hl.out.pos)) hρ
  have hρe : 1 ≤ (ρ : ℝ) ^ bk.Ep.natDegree * l := by
    have h1 : (bk.ρ₀ : ℝ) ^ bk.Ep.natDegree = (l : ℝ)⁻¹ := by
      have : (bk.Ep.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
      rw [BK.ρ₀, NNReal.coe_rpow, NNReal.coe_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le,
        neg_mul, one_div_mul_cancel this, Real.rpow_neg_one]
    have h2 : (bk.ρ₀ : ℝ) ^ bk.Ep.natDegree ≤ (ρ : ℝ) ^ bk.Ep.natDegree := by gcongr
    rw [h1] at h2
    rwa [← inv_le_iff_one_le_mul₀ hl0]
  have hdist : bk.Ep.IsDistinguishedAt (Ideal.span {(l : Wq l bk.a)}) :=
    ⟨⟨fun hn => Ideal.mem_span_singleton.2 (bk.dvd_coeff _ hn)⟩, bk.monic⟩
  have hI : Ideal.span {(l : Wq l bk.a)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (WittVector.irreducible l).not_isUnit
  obtain ⟨z, hz⟩ := eq_X_pow_add bk.monic bk.dvd_coeff
  rw [Polynomial.degree_eq_natDegree bk.monic.ne_zero]
  exact div_disc_poly hρ0 (div_monomial hl.out.pos he hρ0 hρ1.le hρe z hz (exists_div hdist hI))
    (GlobalTheory.T.closedDiscGaugeCompletion_zero_one_properties l K bk).2.1 y
end GlobalTheory.BSP.WDiv
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), bk.ρ₀ ≤ ρ → ρ < 1 → ∀ y : bk.DS ρ, ∃ (q : bk.DS ρ) (k : ℕ) (r : Polynomial (Wq l bk.a)), r.degree < bk.Ep.degree ∧ ((l : ℕ) : bk.DS ρ) ^ k * y = toDisc l (X : bk.S) ρ bk.E * q + toDisc l (X : bk.S) ρ (r : bk.S) := by
  first | exact @GlobalTheory.BSP.WDiv.weierstrass_div | exact GlobalTheory.BSP.WDiv.weierstrass_div | (intros; apply GlobalTheory.BSP.WDiv.weierstrass_div <;> assumption)
