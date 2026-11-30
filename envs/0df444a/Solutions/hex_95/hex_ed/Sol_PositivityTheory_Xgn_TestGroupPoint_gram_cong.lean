-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.gram_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:31:06.694279+00:00
-- url     : https://prove2.me/submissions/ac389b6a-4d55-4fc2-8ee6-3fa332b1fc1d

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_2b.hex_bb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsUnitOfVal
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx PositivityTheory.HtPt.Sgp
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {E : Type} [Field E] [NumberField E] {R : Type} [CommRing R] {p Rr n : ℕ} [Fact p.Prime] (hRr : 1 ≤ Rr)
    (e : (Fin n → 𝓞 E) →+ (Fin n → 𝓞 E) →+ ZMod (p ^ Rr)) (alt : ∀ x, e x x = 0) (bar : 𝓞 E ≃+* 𝓞 E)
    (hbar : ∀ a, bar (bar a) = a) (hadj : ∀ a x y, e (a • x) y = e x (bar a • y)) (Eg : Matrix (Ix E n) (Ix E n) R)
    (hE : ∀ m m', Eg m m' - ((e (dl m) (dl m')).val : R) ∈ Ideal.span {(p : R)}) {σ' : 𝓞 E →+* R}
    {s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R} (hd : IsDualOf σ' s) (x' : Fin n → R) (m : Ix E n) :
    ∑ m', Eg m m' * (s m'.2 * x' m'.1) + σ' (bar (RingOfIntegers.basis E m.2)) * ∑ l, x' l * ∑ k, s k *
      ((e (Pi.single l (RingOfIntegers.basis E k)) (Pi.single m.1 1)).val : R) ∈ Ideal.span {(p : R)} := by
  by_cases hpu : IsUnit (p : R)
  · rw [Ideal.span_singleton_eq_top.mpr hpu]
    trivial
  haveI : CharP (R ⧸ Ideal.span {(p : R)}) p := CharP.quotient R p hpu
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  haveI : NeZero (p ^ Rr) := ⟨pow_ne_zero _ hp0⟩
  let mk := Ideal.Quotient.mk (Ideal.span {(p : R)})
  let φ : ZMod (p ^ Rr) →+* (R ⧸ Ideal.span {(p : R)}) := ZMod.castHom (dvd_pow_self p (by omega)) _
  have hφ : ∀ z : ZMod (p ^ Rr), mk (z.val : R) = φ z := by
    intro z
    show _ = ZMod.cast z
    rw [map_natCast, ZMod.cast_eq_val]
  have hskew : ∀ x y, e x y = - e y x := by
    intro x y
    have h := alt (x + y)
    simp only [map_add, AddMonoidHom.add_apply, alt x, alt y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  set B := RingOfIntegers.basis E with hB
  let L : Fin n → 𝓞 E →+ (R ⧸ Ideal.span {(p : R)}) := fun l =>
    φ.toAddMonoidHom.comp ((e.flip (Pi.single m.1 1)).comp (AddMonoidHom.single (fun _ => 𝓞 E) l))
  have hL : ∀ l c, L l c = φ (e (Pi.single l c) (Pi.single m.1 1)) := fun l c => rfl
  have hswap : ∀ l k, φ (e (dl m) (Pi.single l (B k))) = - L l (bar (B m.2) * B k) := by
    intro l k
    rw [hL, hskew, map_neg]
    congr 2
    have h1 : dl m = B m.2 • (Pi.single m.1 1 : Fin n → 𝓞 E) := by
      funext t
      by_cases h : t = m.1 <;> simp [dl, Pi.single_apply, h, hB]
    have h2 : (Pi.single l (bar (B m.2) * B k) : Fin n → 𝓞 E) = bar (B m.2) • (Pi.single l (B k) : Fin n → 𝓞 E) := by
      funext t
      by_cases h : t = l <;> simp [Pi.single_apply, h]
    rw [h1, h2, hadj, hbar]
  have hexp : ∀ l c, L l c = ∑ t, ((B.repr c t : ℤ) : R ⧸ Ideal.span {(p : R)}) * L l (B t) := by
    intro l c
    conv_lhs => rw [← B.sum_repr c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
  have hdual : ∀ l, ∑ k, mk (s k) * L l (bar (B m.2) * B k) = mk (σ' (bar (B m.2))) * ∑ t, mk (s t) * L l (B t) := by
    intro l
    have hx : ∀ k, L l (bar (B m.2) * B k) = ∑ t, ((B.repr (bar (B m.2) * B k) t : ℤ) : R ⧸ Ideal.span {(p : R)}) * L l (B t) :=
      fun k => hexp l _
    simp only [hx, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h3 := congrArg mk (hd.2 (bar (B m.2)) t)
    simp only [map_mul, map_sum, map_intCast] at h3
    rw [← mul_assoc, h3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hE' : ∀ m', mk (Eg m m') = φ (e (dl m) (dl m')) := by
    intro m'
    rw [← hφ]
    exact Ideal.Quotient.eq.mpr (hE m m')
  have hfirst : ∀ l, ∑ k, φ (e (dl m) (Pi.single l (B k))) * (mk (s k) * mk (x' l)) =
      - (mk (σ' (bar (B m.2))) * (mk (x' l) * ∑ k, mk (s k) * L l (B k))) := by
    intro l
    simp_rw [hswap l]
    calc ∑ k, -L l (bar (B m.2) * B k) * (mk (s k) * mk (x' l))
        = -(mk (x' l) * ∑ k, mk (s k) * L l (bar (B m.2) * B k)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = _ := by
          rw [hdual l]
          ring
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change mk _ = 0
  simp only [map_add, map_sum, map_mul, hE', hφ]
  rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro l _
  change ∑ k, φ (e (dl m) (Pi.single l (B k))) * (mk (s k) * mk (x' l)) +
    mk (σ' (bar (B m.2))) * (mk (x' l) * ∑ k, mk (s k) * L l (B k)) = 0
  rw [hfirst l]
  exact neg_add_cancel _
end PositivityTheory.Xgn.TestGroupPoint
