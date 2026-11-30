-- Prove2me | solution 1 for GlobalTheory.PrinTwo.DiffSpan.elemSpan_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:46:46.866268+00:00
-- url     : https://prove2.me/submissions/037a0019-1963-4169-ad89-c3b33de4c805

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspace
import Theorems.hex_08.hex_4d.Thm_GlobalTheory_PrinTwo_DiffSpan_val_mul_le_val_mul_iff
import Theorems.hex_62.hex_cd.Thm_GlobalTheory_PrinTwo_DiffSpan_exists_pow
import Theorems.hex_3d.hex_c4.Thm_GlobalTheory_PrinTwo_DiffSpan_elemDiff_apply
import Theorems.hex_7d.hex_c7.Thm_GlobalTheory_PrinTwo_DiffSpan_elemDiff_shift
import Theorems.hex_92.hex_23.Thm_GlobalTheory_PrinTwo_DiffSpan_elemDiff_dilate
import Theorems.hex_68.hex_83.Thm_GlobalTheory_PrinTwo_DiffSpan_elemDiff_congr
import Theorems.hex_36.hex_79.Thm_GlobalTheory_PrinTwo_DiffSpan_elemDiff_eq_zero
import Theorems.hex_70.hex_e8.Thm_GlobalTheory_PrinTwo_DiffSpan_decomp
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffSpan
open GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.DiffSpan
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (W : Submodule ℂ (k → ℂ)),
    (∀ Φ ∈ W, ∀ y : k, (fun x => Φ (x + y)) ∈ W) → (∀ Φ ∈ W, ∀ a : kˣ, (fun x => Φ (a * x)) ∈ W) →
    ∀ (y : k) (r : kˣ) (c : ℂ), c ≠ 0 → ValuativeRel.valuation k (r : k) < ValuativeRel.valuation k y →
    c • GlobalTheory.PrinTwo.elemDiff 0 y r ∈ W → GlobalTheory.PrinTwo.elemSpan k ≤ W := by
  intro k _ _ _ _ W hT hD y r c hc hry hW
  have shift : ∀ (e e' : k) (s : kˣ) (y' : k), elemDiff e e' s ∈ W →
      elemDiff (e - y') (e' - y') s ∈ W := by
    intro e e' s y' h; rw [← elemDiff_shift]; exact hT _ h y'
  have dil : ∀ (e e' : k) (s a : kˣ), elemDiff e e' s ∈ W →
      elemDiff (((a⁻¹ : kˣ) : k) * e) (((a⁻¹ : kˣ) : k) * e') (a⁻¹ * s) ∈ W := by
    intro e e' s a h; rw [← elemDiff_dilate]; exact hD _ h a
  have hy : elemDiff 0 y r ∈ W := by
    have := W.smul_mem c⁻¹ hW
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have add : ∀ (s : kˣ) (z z' : k), elemDiff 0 z s ∈ W → elemDiff 0 z' s ∈ W →
      elemDiff 0 (z + z') s ∈ W := by
    intro s z z' h h'
    have h2 := shift 0 z' s (-z) h'
    simp only [zero_sub, neg_neg, sub_neg_eq_add, zero_add] at h2
    have : elemDiff 0 (z + z') s = elemDiff 0 z s + elemDiff z (z' + z) s := by
      funext x; simp only [elemDiff_apply, Pi.add_apply, add_comm z' z]; ring
    rw [this]; exact W.add_mem h h2
  have hy0 : y ≠ 0 := by
    rintro rfl; simp at hry
  set t : kˣ := Units.mk0 y hy0 * r⁻¹ with ht_def
  have ht_val : (t : k) = y * (r : k)⁻¹ := by simp [t]
  have hty : y = (t : k) * (r : k) := by rw [ht_val]; field_simp
  have ht1 : 1 < valuation k (t : k) := by
    by_contra hle
    push_neg at hle
    have : valuation k y ≤ valuation k (r : k) := by
      rw [hty, map_mul]
      calc valuation k (t : k) * valuation k (r : k) ≤ 1 * valuation k (r : k) := by gcongr
        _ = valuation k (r : k) := one_mul _
    exact absurd hry (not_lt.mpr this)

  have sphere : ∀ z : k, valuation k z = valuation k y → elemDiff 0 z r ∈ W := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; rw [map_zero] at hz; exact hy0 ((map_eq_zero _).mp hz.symm)
    set a : kˣ := Units.mk0 y hy0 * (Units.mk0 z hz0)⁻¹
    have h := dil 0 y r a hy
    have ha1 : ((a⁻¹ : kˣ) : k) * y = z := by simp [a]; field_simp
    have hva : valuation k ((a⁻¹ * r : kˣ) : k) = valuation k (r : k) := by
      simp only [a, Units.val_mul, map_mul, mul_inv_rev, inv_inv, Units.val_inv_eq_inv_val,
        Units.val_mk0, map_inv₀, hz]
      rw [mul_inv_cancel₀ (by simpa using hy0), one_mul]
    rwa [mul_zero, ha1, elemDiff_congr 0 z hva] at h
  have G1 : ∀ z : k, valuation k z ≤ valuation k y → elemDiff 0 z r ∈ W := by
    intro z hz
    rcases hz.lt_or_eq with hlt | heq
    · have h1 : valuation k (z - y) = valuation k y := (valuation k).map_sub_eq_of_lt_right hlt
      have := add r (z - y) y (sphere _ h1) hy
      rwa [sub_add_cancel] at this
    · exact sphere z heq
  have G2 : ∀ (s : kˣ) (w : k), valuation k w ≤ valuation k ((t * s : kˣ) : k) →
      elemDiff 0 w s ∈ W := by
    intro s w hw
    set a : kˣ := r * s⁻¹
    have hay : (a : k) * ((t * s : kˣ) : k) = y := by
      simp only [a, Units.val_mul, Units.val_inv_eq_inv_val, ht_val]; field_simp
    have hz : valuation k ((a : k) * w) ≤ valuation k y := by
      rw [← hay, val_mul_le_val_mul_iff]; exact hw
    have h := dil 0 ((a : k) * w) r a (G1 _ hz)
    have har : a⁻¹ * r = s := by simp [a]
    rwa [mul_zero, ← mul_assoc, Units.inv_mul, one_mul, har] at h
  have G3 : ∀ (s : kˣ) (z : k), elemDiff 0 z (t * s) ∈ W → elemDiff 0 z s ∈ W := by
    intro s z hz
    have hsS : valuation k (s : k) ≤ valuation k ((t * s : kˣ) : k) := by
      rw [Units.val_mul, map_mul]
      calc valuation k (s : k) = 1 * valuation k (s : k) := (one_mul _).symm
        _ ≤ valuation k (t : k) * valuation k (s : k) := by gcongr
    obtain ⟨T, hTne, hTv, hdec⟩ := decomp s (t * s) hsS
    have hE : ∀ u ∈ T, elemDiff u (z + u) s - elemDiff 0 z s ∈ W := by
      intro u hu
      have h1 := G2 s u (hTv u hu)
      have h2 := shift 0 u s (-z) h1
      simp only [zero_sub, neg_neg, sub_neg_eq_add, zero_add] at h2
      have : elemDiff u (z + u) s - elemDiff 0 z s = elemDiff z (u + z) s - elemDiff 0 u s := by
        funext x; simp only [elemDiff_apply, Pi.sub_apply, add_comm u z]; ring
      rw [this]; exact W.sub_mem h2 h1
    have hsum : elemDiff 0 z (t * s) = ∑ u ∈ T, elemDiff u (z + u) s := by
      funext x
      rw [Finset.sum_apply]
      simp only [elemDiff_apply]
      rw [hdec 0 x, hdec z x, ← Finset.sum_sub_distrib]
      simp only [zero_add]
    have hcard : T.card • elemDiff 0 z s ∈ W := by
      have : T.card • elemDiff 0 z s = ∑ u ∈ T, elemDiff u (z + u) s -
          ∑ u ∈ T, (elemDiff u (z + u) s - elemDiff 0 z s) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const]; abel
      rw [this, ← hsum]
      exact W.sub_mem hz (W.sum_mem hE)
    have hc0 : (T.card : ℂ) ≠ 0 := by exact_mod_cast hTne.card_pos.ne'
    rw [← Nat.cast_smul_eq_nsmul ℂ] at hcard
    have := W.smul_mem (T.card : ℂ)⁻¹ hcard
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  have G4 : ∀ (n : ℕ) (s : kˣ) (z : k), elemDiff 0 z (t ^ n * s) ∈ W → elemDiff 0 z s ∈ W := by
    intro n
    induction n with
    | zero => intro s z h; simpa using h
    | succ n ih =>
      intro s z h
      rw [pow_succ, mul_assoc] at h
      exact G3 s z (ih (t * s) z h)
  have G5 : ∀ (z : k) (s : kˣ), elemDiff 0 z s ∈ W := by
    intro z s
    obtain ⟨n, hn⟩ := exists_pow t ht1 z s
    refine G4 n s z ?_
    rw [elemDiff_eq_zero (by simpa using hn)]
    exact W.zero_mem
  rw [elemSpan, Submodule.span_le]
  rintro _ ⟨⟨e, e', s⟩, rfl⟩
  have := shift 0 (e' - e) s (-e) (G5 _ _)
  have he : elemDiff e e' s = elemDiff (0 - -e) (e' - e - -e) s := by congr 1 <;> ring
  show elemDiff e e' s ∈ W
  rw [he]
  exact this
end GlobalTheory.PrinTwo.DiffSpan
