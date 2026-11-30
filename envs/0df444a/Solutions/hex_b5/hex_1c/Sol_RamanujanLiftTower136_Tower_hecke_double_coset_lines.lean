-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.hecke_double_coset_lines
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:34:23.559408+00:00
-- url     : https://prove2.me/submissions/8dcae1fd-cc52-4600-bc3f-af34f25dc9c1

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RamanujanLiftTower136.Tower.DC136
open Matrix

variable (p : ℕ) [hp : Fact p.Prime]

/-- reduction of a matrix modulo `p` -/
noncomputable def red (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  M.map PadicInt.toZMod

/-- the column space of the reduction -/
noncomputable def line (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) : Submodule (ZMod p) (Fin 2 → ZMod p) :=
  LinearMap.range (Matrix.toLin' (red p M))

def detP (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) : Prop := ∃ u : ℤ_[p], IsUnit u ∧ M.det = p * u

lemma red_mul (M N : Matrix (Fin 2) (Fin 2) ℤ_[p]) : red p (M * N) = red p M * red p N :=
  Matrix.map_mul

lemma red_det (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) : (red p M).det = PadicInt.toZMod M.det := by
  rw [RingHom.map_det]; rfl

lemma red_apply (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) (i j : Fin 2) :
    red p M i j = PadicInt.toZMod (M i j) := rfl

lemma dvd_of_red (x : ℤ_[p]) (h : PadicInt.toZMod x = 0) : ∃ y, x = p * y := by
  have : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
  obtain ⟨y, hy⟩ := this
  exact ⟨y, by rw [← hy, mul_comm]⟩

lemma red_unit (u : ℤ_[p]) (hu : IsUnit u) : PadicInt.toZMod u ≠ 0 := by
  intro h
  have := hu.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [h] at this
  exact not_isUnit_zero this

lemma p_ne_zero : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

lemma toZMod_p : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

lemma red_det_zero (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hM : detP p M) : (red p M).det = 0 := by
  obtain ⟨u, -, hu⟩ := hM
  rw [red_det, hu, map_mul, toZMod_p, zero_mul]

lemma red_ne_zero (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hM : detP p M) : red p M ≠ 0 := by
  intro h
  obtain ⟨u, hu, hdet⟩ := hM
  have h0 : ∀ i j, PadicInt.toZMod (M i j) = 0 := fun i j => by
    rw [← red_apply, h]; rfl
  choose N hN using fun i j => dvd_of_red p (M i j) (h0 i j)
  have hMN : M = (p : ℤ_[p]) • Matrix.of N := by ext i j; simp [hN i j]
  rw [hMN, Matrix.det_smul, Fintype.card_fin] at hdet
  have : u = p * (Matrix.of N).det := by
    apply mul_left_cancel₀ (p_ne_zero p)
    rw [← hdet]; ring
  apply red_unit p u hu
  rw [this, map_mul, toZMod_p, zero_mul]

lemma mulVec_single_col {K : Type} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2) :
    (X *ᵥ Pi.single j 1) i = X i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem finrank_line (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hM : detP p M) :
    Module.finrank (ZMod p) (line p M) = 1 := by
  have hne : line p M ≠ ⊥ := by
    intro hbot
    apply red_ne_zero p M hM
    ext i j
    have hmem : red p M *ᵥ Pi.single j 1 ∈ line p M := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    rw [← mulVec_single_col (red p M) i j, hmem]; rfl
  have h1 : Module.finrank (ZMod p) (line p M) ≠ 0 := by
    rwa [Ne, Submodule.finrank_eq_zero]
  have h2 : Module.finrank (ZMod p) (line p M) ≤ 2 := by
    have := Submodule.finrank_le (line p M)
    rwa [Module.finrank_fin_fun] at this
  have h3 : Module.finrank (ZMod p) (line p M) ≠ 2 := by
    intro h
    have htop : line p M = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])
    have hsurj : Function.Surjective (Matrix.toLin' (red p M)) := LinearMap.range_eq_top.mp htop
    have hinj := LinearMap.injective_iff_surjective.mpr hsurj
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr (red_det_zero p M hM)
    apply hv0
    apply hinj
    rw [map_zero, Matrix.toLin'_apply, hv]
  omega

theorem coset_iff (M M' : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hM : detP p M) (hM' : detP p M') :
    (∃ U : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit U.det ∧ M' = M * U) ↔ line p M = line p M' := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    have hsurj : LinearMap.range (Matrix.toLin' (red p U)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      have hunit : IsUnit (red p U) := by
        rw [Matrix.isUnit_iff_isUnit_det, red_det]; exact hU.map _
      obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) y
      exact ⟨x, by rw [Matrix.toLin'_apply, hx]⟩
    unfold line
    rw [red_mul, Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _ hsurj]
  · intro hline
    obtain ⟨u, hu, hdet⟩ := hM
    obtain ⟨u', hu', hdet'⟩ := hM'
    -- adj(M̄) M̄' = 0
    have hX : (red p M).adjugate * red p M' = 0 := by
      ext i j
      have hcol : red p M' *ᵥ Pi.single j 1 ∈ line p M := by
        rw [hline]; exact ⟨Pi.single j 1, rfl⟩
      obtain ⟨w, hw⟩ := hcol
      rw [Matrix.toLin'_apply] at hw
      rw [← mulVec_single_col ((red p M).adjugate * red p M') i j, ← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, red_det_zero p M ⟨u, hu, hdet⟩, zero_smul, Matrix.zero_mulVec]
      rfl
    have hred : red p (M.adjugate * M') = 0 := by
      rw [red_mul]
      have : red p M.adjugate = (red p M).adjugate := by
        unfold red
        exact (RingHom.map_adjugate (PadicInt.toZMod : ℤ_[p] →+* ZMod p) M)
      rw [this, hX]
    have h0 : ∀ i j, PadicInt.toZMod ((M.adjugate * M') i j) = 0 := fun i j => by
      rw [← red_apply, hred]; rfl
    choose N hN using fun i j => dvd_of_red p _ (h0 i j)
    have hAN : M.adjugate * M' = (p : ℤ_[p]) • Matrix.of N := by ext i j; simp [hN i j]
    have hMN : M * Matrix.of N = u • M' := by
      have e1 : M * (M.adjugate * M') = ((p : ℤ_[p]) * u) • M' := by
        rw [← Matrix.mul_assoc, Matrix.mul_adjugate, hdet, Matrix.smul_mul, Matrix.one_mul]
      rw [hAN, Matrix.mul_smul, mul_smul] at e1
      ext i j
      have := congrFun (congrFun e1 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
      exact mul_left_cancel₀ (p_ne_zero p) this
    refine ⟨(↑hu.unit⁻¹ : ℤ_[p]) • Matrix.of N, ?_, ?_⟩
    · have hdU : M'.det = M.det * ((↑hu.unit⁻¹ : ℤ_[p]) • Matrix.of N).det := by
        rw [← Matrix.det_mul, Matrix.mul_smul, hMN, smul_smul, hu.val_inv_mul,
          one_smul]
      rw [hdet', hdet, mul_assoc] at hdU
      have h' := mul_left_cancel₀ (p_ne_zero p) hdU
      rw [h'] at hu'
      exact isUnit_of_mul_isUnit_right hu'
    · rw [Matrix.mul_smul, hMN, smul_smul, hu.val_inv_mul, one_smul]

lemma eq_of_mem (L L' : Submodule (ZMod p) (Fin 2 → ZMod p)) (hL : Module.finrank (ZMod p) L = 1)
    (hL' : Module.finrank (ZMod p) L' = 1) (x : Fin 2 → ZMod p) (hx : x ≠ 0) (h1 : x ∈ L)
    (h2 : x ∈ L') : L = L' := by
  have hs : Module.finrank (ZMod p) (Submodule.span (ZMod p) {x}) = 1 := finrank_span_singleton hx
  have e1 := Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr h1)
    (hs.trans hL.symm)
  have e2 := Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr h2)
    (hs.trans hL'.symm)
  rw [← e1, ← e2]

noncomputable def Dp : Matrix (Fin 2) (Fin 2) ℤ_[p] := !![(p : ℤ_[p]), 0; 0, 1]

theorem detP_of_coset (A B : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    detP p (A * Dp p * B) :=
  ⟨A.det * B.det, hA.mul hB, by
    rw [Matrix.det_mul, Matrix.det_mul, Dp, Matrix.det_fin_two_of]; ring⟩

theorem line_surj (L : Submodule (ZMod p) (Fin 2 → ZMod p)) (hL : Module.finrank (ZMod p) L = 1) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit A.det ∧ IsUnit B.det ∧ line p (A * Dp p * B) = L := by
  obtain ⟨v, hv0, -⟩ := finrank_eq_one_iff'.mp hL
  set w : Fin 2 → ZMod p := (v : Fin 2 → ZMod p)
  have hw0 : w ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hwL : w ∈ L := v.2
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro h1; apply hw0; funext i; fin_cases i
      · exact h0
      · exact h1
    refine ⟨1, 1, by simp, by simp, ?_⟩
    have hx : (![0, 1] : Fin 2 → ZMod p) = (w 1)⁻¹ • w := by
      funext i; fin_cases i
      · simp [h0]
      · simp [h1]
    have hxne : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := by
      intro h; have := congrFun h 1; simp at this
    refine eq_of_mem p _ _ (finrank_line p _ (detP_of_coset p 1 1 (by simp) (by simp))) hL _ hxne
      ?_ (by rw [hx]; exact L.smul_mem _ hwL)
    refine ⟨Pi.single 1 1, ?_⟩
    funext i; rw [Matrix.toLin'_apply, mulVec_single_col]
    fin_cases i <;> simp [red, Dp, toZMod_p]
  · set c : ZMod p := (w 0)⁻¹ * w 1
    set c' : ℤ_[p] := ((c.val : ℕ) : ℤ_[p])
    have hc' : PadicInt.toZMod c' = c := by
      simp only [c', map_natCast, ZMod.natCast_zmod_val]
    refine ⟨!![0, 1; 1, c'], !![0, 1; 1, 0], by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    have hx : (![1, c] : Fin 2 → ZMod p) = (w 0)⁻¹ • w := by
      funext i; fin_cases i
      · simp [h0]
      · simp [c]
    have hxne : (![1, c] : Fin 2 → ZMod p) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    refine eq_of_mem p _ _ (finrank_line p _ (detP_of_coset p _ _ (by simp [Matrix.det_fin_two_of])
      (by simp [Matrix.det_fin_two_of]))) hL _ hxne ?_ (by rw [hx]; exact L.smul_mem _ hwL)
    refine ⟨Pi.single 0 1, ?_⟩
    funext i; rw [Matrix.toLin'_apply, mulVec_single_col]
    fin_cases i <;> simp [red, Dp, toZMod_p, Matrix.mul_apply, Fin.sum_univ_two, hc']

theorem double_coset (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    detP p M ↔ ∃ A B : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit A.det ∧ IsUnit B.det ∧ M = A * Dp p * B := by
  constructor
  · intro hM
    obtain ⟨A, B, hA, hB, hl⟩ := line_surj p (line p M) (finrank_line p M hM)
    obtain ⟨U, hU, hMU⟩ := (coset_iff p _ M (detP_of_coset p A B hA hB) hM).mpr hl
    refine ⟨A, B * U, hA, by rw [Matrix.det_mul]; exact hB.mul hU, ?_⟩
    rw [hMU, Matrix.mul_assoc]
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact detP_of_coset p A B hA hB

end RamanujanLiftTower136.Tower.DC136

open RamanujanLiftTower136.Tower.DC136 in
theorem solution :
    ∀ (p : ℕ) [Fact p.Prime],
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ_[p], (∃ u : ℤ_[p], IsUnit u ∧ M.det = p * u) ↔
      ∃ A B : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit A.det ∧ IsUnit B.det ∧
        M = A * !![(p : ℤ_[p]), 0; 0, 1] * B) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ_[p], (∃ u : ℤ_[p], IsUnit u ∧ M.det = p * u) →
      Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' (M.map PadicInt.toZMod))) = 1) ∧
    (∀ M M' : Matrix (Fin 2) (Fin 2) ℤ_[p], (∃ u : ℤ_[p], IsUnit u ∧ M.det = p * u) → (∃ u : ℤ_[p], IsUnit u ∧ M'.det = p * u) →
      ((∃ U : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit U.det ∧ M' = M * U) ↔
        LinearMap.range (Matrix.toLin' (M.map PadicInt.toZMod)) = LinearMap.range (Matrix.toLin' (M'.map PadicInt.toZMod)))) ∧
    (∀ L : Submodule (ZMod p) (Fin 2 → ZMod p), Module.finrank (ZMod p) L = 1 →
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[p], (∃ u : ℤ_[p], IsUnit u ∧ M.det = p * u) ∧ LinearMap.range (Matrix.toLin' (M.map PadicInt.toZMod)) = L) := fun p _ =>
  ⟨double_coset p, finrank_line p, coset_iff p,
    fun L hL => by
      obtain ⟨A, B, hA, hB, h⟩ := line_surj p L hL
      exact ⟨A * Dp p * B, detP_of_coset p A B hA hB, h⟩⟩
