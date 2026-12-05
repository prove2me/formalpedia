-- Prove2me | solution 1 for GlobalTheory.T.disc_bounded_function_isPowerSeries
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:27.821665+00:00
-- url     : https://prove2.me/submissions/1e843039-97ea-439c-bdbb-edd3f2498ed7

import Mathlib
import Definitions.hex_0b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscBoundedFunctionIsPowerSeries
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_b2.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscBoundedFunctionIsPowerSeriesStatement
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
import Theorems.hex_7e.hex_f5.Thm_GlobalTheory_BSP_denseRange_ofPre
import Theorems.hex_0d.hex_43.Thm_GlobalTheory_BSP_le_one_of_mul_pow_le_one
import Theorems.hex_58.hex_96.Thm_GlobalTheory_T_closedDiscGaugeCompletion_basic_properties
import Theorems.hex_24.hex_41.Thm_GlobalTheory_T_exists_gaussNorm_coeff_wittDisc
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
namespace GlobalTheory.BSP
theorem disc_bdd_isSeries : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), 0 < ρ → ρ < 1 → ∀ y : bk.DS ρ, (∀ ρ₁ : ℝ≥0, ρ₁ < 1 → ∃ (ρ' : ℝ≥0) (R : bk.DS ρ' →+* bk.DS ρ) (y' : bk.DS ρ'), ρ₁ ≤ ρ' ∧ ρ ≤ ρ' ∧ ρ' < 1 ∧ IsDiscMap (RingHom.id bk.S) R ∧ R y' = y ∧ ‖y'‖ ≤ 1) → ∃ a, toDisc l (X : bk.S) ρ a = y := by
  intro l _ K bk ρ hρ hρ1 y hy
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  obtain ⟨a, ha1, ha2, ha3, -⟩ := GlobalTheory.T.exists_gaussNorm_coeff_wittDisc l K bk ρ hρ hρ1
  obtain ⟨-, hk2, -, -⟩ := GlobalTheory.T.closedDiscGaugeCompletion_zero_one_properties l K bk

  have hcont : ∀ (r : ℝ≥0), 0 < r → ∀ (b : ℕ → (bk.DS r →+ Disc l (0 : Wq l bk.a) 1)),
      (∀ n z, ‖b n z‖ * (r : ℝ) ^ n ≤ ‖z‖) → ∀ n, Continuous (b n) := by
    intro r hr b hb n
    refine AddMonoidHomClass.continuous_of_bound (b n) (((r : ℝ) ^ n)⁻¹) fun z => ?_
    have hp : (0 : ℝ) < (r : ℝ) ^ n := pow_pos (by exact_mod_cast hr) n
    rw [inv_mul_eq_div, le_div_iff₀ hp]
    exact hb n z

  have htor : ∀ z : Disc l (0 : Wq l bk.a) 1, l • z = 0 → z = 0 := by
    intro z hz
    have h := (GlobalTheory.T.closedDiscGaugeCompletion_basic_properties l (Wq l bk.a) (0 : Wq l bk.a) 1).2.1 z
    rw [← nsmul_eq_mul, hz, norm_zero] at h
    exact norm_eq_zero.1 (by
      have := (div_eq_zero_iff.1 h.symm).resolve_right hl0.ne'
      exact this)

  have hle : ∀ n, ‖a n y‖ ≤ 1 := by
    intro n
    refine le_one_of_mul_pow_le_one _ n fun t ht => ?_
    obtain ⟨ρ', R, y', h1, h2, h3, hR, hRy, hy'⟩ := hy t ht
    have hρ' : 0 < ρ' := hρ.trans_le h2
    obtain ⟨a', ha1', ha2', -, -⟩ := GlobalTheory.T.exists_gaussNorm_coeff_wittDisc l K bk ρ' hρ' h3
    have hRc : Continuous R := AddMonoidHomClass.continuous_of_bound R 1 fun z => (hR.norm_le z).trans (one_mul _).ge
    have e : ((a n).comp (R : bk.DS ρ' →+ bk.DS ρ)) = a' n :=
      (GlobalTheory.T.closedDiscGaugeCompletion_basic_properties l bk.S (X : bk.S) ρ').2.2.1 _ htor _ _ ((hcont ρ hρ a ha2 n).comp hRc)
        (hcont ρ' hρ' a' ha2' n) fun x => by
          simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_coe, Function.comp_apply]
          rw [hR.ext x, RingHom.id_apply, ha1, ha1']
    have e2 : a n y = a' n y' := by rw [← hRy, ← e]; rfl
    rw [e2]
    calc ‖a' n y'‖ * (t : ℝ) ^ n ≤ ‖a' n y'‖ * (ρ' : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.2 (by exact_mod_cast h1) n) (norm_nonneg _)
      _ ≤ ‖y'‖ := ha2' n y'
      _ ≤ 1 := hy'
  choose w hw using fun n => hk2 (a n y) (hle n)
  refine ⟨PowerSeries.mk w, ?_⟩
  have h0 : ‖y - toDisc l (X : bk.S) ρ (PowerSeries.mk w)‖ ≤ 0 :=
    ha3 _ 0 le_rfl fun n => by
      rw [map_sub, ha1, coeff_mk, ← hw, sub_self, norm_zero, zero_mul]
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm
end GlobalTheory.BSP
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
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), 0 < ρ → ρ < 1 → ∀ y : bk.DS ρ, (∀ ρ₁ : ℝ≥0, ρ₁ < 1 → ∃ (ρ' : ℝ≥0) (R : bk.DS ρ' →+* bk.DS ρ) (y' : bk.DS ρ'), ρ₁ ≤ ρ' ∧ ρ ≤ ρ' ∧ ρ' < 1 ∧ IsDiscMap (RingHom.id bk.S) R ∧ R y' = y ∧ ‖y'‖ ≤ 1) → ∃ a, toDisc l (X : bk.S) ρ a = y := by
  first | exact @GlobalTheory.BSP.disc_bdd_isSeries | exact GlobalTheory.BSP.disc_bdd_isSeries | (intros; apply GlobalTheory.BSP.disc_bdd_isSeries <;> assumption)
