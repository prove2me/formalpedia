-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.hdual_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:51:29.077299+00:00
-- url     : https://prove2.me/submissions/60f68c80-56e4-44c6-ae68-0afe0e14f545

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_2b.hex_bb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsUnitOfVal
import Theorems.hex_95.hex_ed.Thm_PositivityTheory_Xgn_TestGroupPoint_gram_cong
import Theorems.hex_3b.hex_c2.Thm_PositivityTheory_Xgn_TestGroupPoint_ev_col
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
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
variable {E : Type} [Field E] [NumberField E] {O Ω C Li : Type} [CommRing O] [Field Ω] [Field C] [Algebra O Ω]
  [Algebra O C] [Algebra Ω C] [AddCommGroup Li] [Module Ω Li] {R : Subalgebra O Ω} {RC : Subalgebra O C}
  {hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC} {cc : E ≃+* E} {p Rr n g : ℕ}
  (Dh : HT.HTChart R Ω cc p Rr n (Module.Dual Ω Li)) (ρ : 𝓞 E →+* Module.End Ω Li) (bar : 𝓞 E ≃+* 𝓞 E)
  (io : Dh.om →ₛₗ[toRC R RC hR] (Fin g → RC)) (ev : Li → ((Fin g → C) →ₗ[C] C))
  (Hm : Matrix (Fin g) (Ix E n) RC)
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution [Fact p.Prime] (hRr : 1 ≤ Rr) (hact : ∀ a u, Dh.ρΩ a u = u ∘ₗ ρ (bar a))
    (hev : ∀ v (u : Dh.om), ev v (fun k => (io u k : C)) = algebraMap Ω C (u.1 v))
    (hH : ∀ m k, Hm k m - io ⟨Dh.h (dl m), Dh.h_mem _⟩ k ∈ Ideal.span {(p : RC)})
    (hbar : ∀ a, bar (bar a) = a) (hadj : ∀ a x y, Dh.e (a • x) y = Dh.e x (bar a • y))
    (Eg : Matrix (Ix E n) (Ix E n) RC)
    (hE : ∀ m m', Eg m m' - ((Dh.e (dl m) (dl m')).val : RC) ∈ Ideal.span {(p : RC)})
    (σ : E →+* Ω) (σ' : 𝓞 E →+* RC) (hσ : ∀ a, (σ' a : C) = algebraMap Ω C (σ a))
    (s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → RC) (hs : ∀ k, (s k : C) = algebraMap Ω C (σ (HT.dualInt E k)))
    (hd : IsDualOf σ' s) {r : ℕ} (b : Fin r → Li) (hb : ∀ a k, ρ a (b k) = σ a • b k)
    (v : Valuation C NNReal) (hv : ∀ c, c ∈ RC ↔ v c ≤ 1) (w : C) (hw0 : w ≠ 0) (hw1 : v w ≤ 1)
    (hpw : v (p : C) ≤ v w * v w) (a : Fin r → Ω) (x : Fin n → Ω) (hx : ∀ l, x l ∈ R) {M : ℕ} (hM : 1 ≤ M)
    (hseq : ∀ j, ∃ z ∈ R, ∑ l, x l * Dh.gram σ 1 l j = Dh.h (Pi.single j 1) (∑ k, a k • b k) + (p : Ω) ^ M * z)
    (ha : ∀ u : Fin g → RC, ∑ k, (w * algebraMap Ω C (a k)) * ev (b k) (fun j => (u j : C)) ∈ RC) (m : Ix E n) :
    v (∑ m', (Eg m m' : C) * ((Jm n s).map (algebraMap RC C) *ᵥ fun l => algebraMap Ω C (x l)) m' +
      ∑ k, algebraMap Ω C (a k) * ev (b k) fun j => (Hm j m : C)) ≤ v w := by
  set Bj := RingOfIntegers.basis E m.2 with hBj
  let x' : Fin n → RC := fun l => toRC R RC hR ⟨x l, hx l⟩
  have hx' : ∀ l, (x' l : C) = algebraMap Ω C (x l) := fun l => rfl
  have hP1 := gram_cong hRr Dh.e Dh.alt bar hbar hadj Eg hE hd x' m
  obtain ⟨c1, hc1⟩ := Ideal.mem_span_singleton.1 hP1
  obtain ⟨u, hu⟩ := ev_col (Dh := Dh) (ρ := ρ) (bar := bar) (io := io) (ev := ev) (Hm := Hm) hRr hact hev hH m
  obtain ⟨z, hz, hzeq⟩ := hseq m.1
  set t : Ω := σ ((bar Bj : 𝓞 E) : E) with ht
  have hσ' : (σ' (bar Bj) : C) = algebraMap Ω C t := hσ _
  set S : C := ∑ k, algebraMap Ω C (a k) * ev (b k) (fun j => (u j : C)) with hS
  set G : C := ∑ l, algebraMap Ω C (x l) * ∑ k, (s k : C) *
    (((Dh.e (Pi.single l (RingOfIntegers.basis E k))) (Pi.single m.1 1)).val : C) with hGdef
  have hF1 : ∀ m', ((Jm n s).map (algebraMap RC C) *ᵥ fun l => algebraMap Ω C (x l)) m' =
      (s m'.2 : C) * algebraMap Ω C (x m'.1) := by
    intro m'
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Jm]
    rw [Finset.sum_eq_single m'.1]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  have hc1C : ∑ m', (Eg m m' : C) * ((s m'.2 : C) * algebraMap Ω C (x m'.1)) + (σ' (bar Bj) : C) * G =
      (p : C) * (c1 : C) := by
    have h1 := congrArg (fun r : RC => (r : C)) hc1
    push_cast at h1
    simpa [hx', hGdef] using h1
  have hG : G = algebraMap Ω C (∑ l, x l * Dh.gram σ 1 l m.1) := by
    simp only [hGdef, HT.HTChart.gram, map_one, one_mul, map_sum, map_mul, map_natCast, hs]
  have hzC : algebraMap Ω C (∑ l, x l * Dh.gram σ 1 l m.1) =
      algebraMap Ω C (Dh.h (Pi.single m.1 1) (∑ k, a k • b k)) + (p : C) ^ M * algebraMap Ω C z := by
    rw [hzeq, map_add, map_mul, map_pow, map_natCast]
  have hsec : ∑ k, algebraMap Ω C (a k) * ev (b k) (fun j => (Hm j m : C)) =
      algebraMap Ω C t * algebraMap Ω C (Dh.h (Pi.single m.1 1) (∑ k, a k • b k)) + (p : C) * S := by
    rw [Finset.sum_congr rfl fun k _ => by rw [hu (b k) t (hb _ k)]]
    simp only [hS, map_sum, map_smul, smul_eq_mul, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hT : ∑ m', (Eg m m' : C) * ((Jm n s).map (algebraMap RC C) *ᵥ fun l => algebraMap Ω C (x l)) m' +
      ∑ k, algebraMap Ω C (a k) * ev (b k) (fun j => (Hm j m : C)) =
      (p : C) * (c1 : C) - algebraMap Ω C t * ((p : C) ^ M * algebraMap Ω C z) + (p : C) * S := by
    simp only [hF1]
    rw [hsec]
    linear_combination hc1C - G * hσ' - algebraMap Ω C t * hG - algebraMap Ω C t * hzC
  rw [hT]
  have hvp : v (p : C) ≤ 1 := (hv _).1 (by simpa using (p : RC).2)
  have hvpw : v (p : C) ≤ v w := le_trans hpw (by
    calc v w * v w ≤ v w * 1 := by gcongr
      _ = v w := mul_one _)
  have hvc : v (c1 : C) ≤ 1 := (hv _).1 c1.2
  have hvt : v (algebraMap Ω C t) ≤ 1 := by
    rw [← hσ']
    exact (hv _).1 (σ' (bar Bj)).2
  have hvz : v (algebraMap Ω C z) ≤ 1 := (hv _).1 (hR z hz)
  have hwS : v w * v S ≤ 1 := by
    rw [← map_mul]
    apply (hv _).1
    have h2 := ha u
    convert h2 using 1
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · rw [map_mul]
      calc v (p : C) * v (c1 : C) ≤ v (p : C) * 1 := by gcongr
        _ ≤ v w := by rw [mul_one]; exact hvpw
    · rw [map_mul, map_mul, map_pow]
      calc v (algebraMap Ω C t) * (v (p : C) ^ M * v (algebraMap Ω C z)) ≤ 1 * (v (p : C) ^ M * 1) := by
            gcongr
        _ = v (p : C) ^ M := by ring
        _ ≤ v (p : C) := pow_le_of_le_one zero_le' hvp (by omega)
        _ ≤ v w := hvpw
  · rw [map_mul]
    calc v (p : C) * v S ≤ (v w * v w) * v S := by gcongr
      _ = v w * (v w * v S) := by ring
      _ ≤ v w * 1 := by gcongr
      _ = v w := mul_one _
end PositivityTheory.Xgn.TestGroupPoint
