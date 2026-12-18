-- Prove2me | solution 1 for SustainedComplexity.proposition_S5
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T11:03:47.16173+00:00
-- url     : https://prove2.me/submissions/754e78bd-d166-497f-9df2-9689d198f8dd

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open SustainedComplexity MeasureTheory Filter

namespace S5Dis

section Householder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Householder-type eigenbasis: columns of `1 - a w w*`. -/
noncomputable def hb (w : ι → ℂ) (a : ℝ) (μ : ι) : ι → ℂ :=
  fun x => (if x = μ then 1 else 0) - (a : ℂ) * w x * star (w μ)

noncomputable def nsq (w : ι → ℂ) : ℝ := ∑ x, ‖w x‖ ^ 2

lemma nsq_eq (w : ι → ℂ) : ((nsq w : ℝ) : ℂ) = ∑ x, star (w x) * w x := by
  unfold nsq; push_cast
  apply Finset.sum_congr rfl; intro x _
  rw [Complex.star_def, mul_comm, Complex.mul_conj']; try push_cast

lemma hb_orth (w : ι → ℂ) (μ ν : ι) :
    braket (hb w (2 / nsq w) μ) (hb w (2 / nsq w) ν) = if μ = ν then 1 else 0 := by
  unfold braket hb
  set a : ℝ := 2 / nsq w with ha
  have hkey : (a : ℂ) * (a : ℂ) * ((nsq w : ℝ) : ℂ) = 2 * (a : ℂ) := by
    by_cases h0 : nsq w = 0
    · rw [ha, h0]; simp
    · rw [ha]; push_cast; field_simp
  have hs : ∀ x, star ((if x = μ then (1:ℂ) else 0) - (a : ℂ) * w x * star (w μ)) =
      (if x = μ then (1:ℂ) else 0) - (a : ℂ) * star (w x) * w μ := by
    intro x; split_ifs <;> simp [star_mul, mul_comm, mul_left_comm]
  simp only [hs]
  have expand : ∀ x, ((if x = μ then (1:ℂ) else 0) - (a : ℂ) * star (w x) * w μ) *
      ((if x = ν then (1:ℂ) else 0) - (a : ℂ) * w x * star (w ν)) =
      (if x = μ then (1:ℂ) else 0) * (if x = ν then (1:ℂ) else 0)
        - (if x = μ then (1:ℂ) else 0) * ((a : ℂ) * w x * star (w ν))
        - (if x = ν then (1:ℂ) else 0) * ((a : ℂ) * star (w x) * w μ)
        + (a : ℂ) * (a : ℂ) * (star (w x) * w x) * (w μ * star (w ν)) := by
    intro x; ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← nsq_eq]
  linear_combination (w μ * star (w ν)) * hkey



lemma hb_eigen (lam : ι → ℝ) (H : Matrix ι ι ℂ) (hH : ∀ f : ι → ℂ, H *ᵥ f = fun x => (lam x : ℂ) * f x)
    (w : ι → ℂ) (a : ℝ) (hw : ∀ x y, w x ≠ 0 → w y ≠ 0 → lam x = lam y) (μ : ι) :
    H *ᵥ hb w a μ = ((lam μ : ℝ) : ℂ) • hb w a μ := by
  rw [hH]; funext x
  simp only [hb, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = μ
  · subst hx; rfl
  · rw [if_neg hx, zero_sub]
    by_cases h1 : w x = 0
    · simp [h1]
    · by_cases h2 : w μ = 0
      · simp [h2]
      · rw [hw x μ h1 h2]

lemma hb_col (v : ι → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) (x₀ : ι) (hreal : v x₀ = (((v x₀).re : ℝ) : ℂ)) :
    hb (fun x => (if x = x₀ then 1 else 0) - v x)
      (2 / nsq (fun x => (if x = x₀ then 1 else 0) - v x)) x₀ = v := by
  set w : ι → ℂ := fun x => (if x = x₀ then 1 else 0) - v x with hw
  set r : ℝ := (v x₀).re with hr
  have hn : nsq w = 2 * (1 - r) := by
    unfold nsq
    have : ∀ x, ‖w x‖ ^ 2 = (if x = x₀ then 1 - 2 * r else 0) + ‖v x‖ ^ 2 := by
      intro x
      simp only [hw]
      by_cases h : x = x₀
      · subst h
        rw [if_pos rfl, if_pos rfl, hreal]
        rw [show (1 : ℂ) - ((r : ℝ) : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        ring
      · rw [if_neg h, if_neg h, zero_sub, norm_neg, zero_add]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hv]
    ring
  funext x
  unfold hb
  by_cases h0 : nsq w = 0
  · -- w = 0, so v = e
    have hwz : ∀ y, w y = 0 := by
      intro y
      have hnn : ∀ z ∈ Finset.univ, 0 ≤ ‖w z‖ ^ 2 := fun z _ => sq_nonneg _
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 y (Finset.mem_univ y)
      simpa using this
    have := hwz x
    simp only [hw] at this
    rw [hwz x₀, h0]
    simp only [star_zero, mul_zero, sub_zero]
    exact (sub_eq_zero.mp this)
  · have hr1 : r ≠ 1 := by intro h; apply h0; rw [hn, h]; ring
    have hwx0 : star (w x₀) = ((1 - r : ℝ) : ℂ) := by
      simp only [hw, if_pos rfl]
      rw [hreal]; push_cast
      rw [star_sub, star_one, Complex.star_def, Complex.conj_ofReal]
    rw [hwx0, hn]
    have h2 : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have : ((2 / (2 * (1 - r)) : ℝ) : ℂ) * ((1 - r : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; rw [show 2 / (2 * (1 - r)) * (1 - r) = (1:ℝ) by field_simp]; simp
    simp only [hw]
    rw [show ((2 / (2 * (1 - r)) : ℝ) : ℂ) * ((if x = x₀ then 1 else 0) - v x) * ((1 - r : ℝ) : ℂ) =
      (((2 / (2 * (1 - r)) : ℝ) : ℂ) * ((1 - r : ℝ) : ℂ)) * ((if x = x₀ then 1 else 0) - v x) by ring, this]
    ring


lemma adapted (lam : ι → ℝ) (H : Matrix ι ι ℂ) (hH : ∀ f : ι → ℂ, H *ᵥ f = fun x => (lam x : ℂ) * f x)
    (wt : ι → ℕ) (hlam : ∀ x y, wt x = wt y → lam x = lam y) (ψ : ι → ℂ) (k : ℕ)
    (hm : 0 < ∑ x ∈ Finset.univ.filter (fun x => wt x = k), ‖ψ x‖ ^ 2) :
    ∃ (u : ι → ι → ℂ) (E : ι → ℝ), IsONEigenbasis H u E ∧
      effDim u ψ ≤ 1 / (∑ x ∈ Finset.univ.filter (fun x => wt x = k), ‖ψ x‖ ^ 2) ^ 2 := by
  set m := ∑ x ∈ Finset.univ.filter (fun x => wt x = k), ‖ψ x‖ ^ 2 with hmdef
  obtain ⟨x₀, hx₀⟩ : (Finset.univ.filter (fun x => wt x = k)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hmdef, hne, Finset.sum_empty] at hm
    exact lt_irrefl _ hm
  have hwx₀ : wt x₀ = k := (Finset.mem_filter.mp hx₀).2
  set q : ι → ℂ := fun x => if wt x = k then ψ x else 0 with hq
  have hqm : ∑ x, ‖q x‖ ^ 2 = m := by
    rw [hmdef, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    simp only [hq]; split_ifs <;> simp
  set ph : ℂ := if q x₀ = 0 then 1 else star (q x₀) / (‖q x₀‖ : ℂ) with hph
  have hph1 : ‖ph‖ = 1 := by
    simp only [hph]; split_ifs with h
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self (norm_ne_zero_iff.mpr h)
  have hphq : ph * q x₀ = ((‖q x₀‖ : ℝ) : ℂ) := by
    simp only [hph]; split_ifs with h
    · rw [h]; simp
    · have hn : ((‖q x₀‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', div_eq_iff hn]
      push_cast; ring
  set sm : ℝ := Real.sqrt m with hsm
  have hsm_pos : 0 < sm := Real.sqrt_pos.mpr hm
  set v : ι → ℂ := fun x => ph * q x / (sm : ℂ) with hv
  have hvunit : ∑ x, ‖v x‖ ^ 2 = 1 := by
    simp only [hv, norm_div, norm_mul, hph1, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsm_pos, div_pow]
    rw [← Finset.sum_div, hqm, hsm, Real.sq_sqrt hm.le, div_self hm.ne']
  have hvreal : v x₀ = (((v x₀).re : ℝ) : ℂ) := by
    have : v x₀ = ((‖q x₀‖ / sm : ℝ) : ℂ) := by
      simp only [hv]; rw [hphq]; push_cast; ring
    rw [this, Complex.ofReal_re]
  set w : ι → ℂ := fun x => (if x = x₀ then 1 else 0) - v x with hw
  have hwsupp : ∀ x, w x ≠ 0 → wt x = k := by
    intro x hx
    by_contra hk
    apply hx
    have hxne : x ≠ x₀ := by intro h; rw [h] at hk; exact hk hwx₀
    simp only [hw, hv, hq, if_neg hxne, if_neg hk]; simp
  refine ⟨hb w (2 / nsq w), lam, ⟨fun μ ν => by convert hb_orth w μ ν, fun μ => ?_⟩, ?_⟩
  · exact hb_eigen lam H hH w _ (fun x y hx hy => hlam x y ((hwsupp x hx).trans (hwsupp y hy).symm)) μ
  · have hcol : hb w (2 / nsq w) x₀ = v := hb_col v hvunit x₀ hvreal
    have hbr : braket (hb w (2 / nsq w) x₀) ψ = star ph * ((m : ℂ) / (sm : ℂ)) := by
      rw [hcol]; unfold braket
      simp only [hv, star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal]
      have : ∀ x, (starRingEnd ℂ) (q x) * (starRingEnd ℂ) ph / (sm : ℂ) * ψ x =
          (starRingEnd ℂ) ph / (sm : ℂ) * (if wt x = k then ((‖ψ x‖ ^ 2 : ℝ) : ℂ) else 0) := by
        intro x
        simp only [hq]
        split_ifs
        · rw [show (starRingEnd ℂ) (ψ x) * (starRingEnd ℂ) ph / (sm : ℂ) * ψ x =
            (starRingEnd ℂ) ph / (sm : ℂ) * ((starRingEnd ℂ) (ψ x) * ψ x) by ring]
          rw [Complex.conj_mul']; push_cast; ring
        · simp
      simp only [this]
      rw [← Finset.mul_sum, ← Finset.sum_filter, hmdef]
      push_cast; ring
    have hnorm : ‖braket (hb w (2 / nsq w) x₀) ψ‖ = Real.sqrt m := by
      rw [hbr, norm_mul, norm_star, hph1, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm, abs_of_pos hsm_pos, hsm]
      rw [div_eq_iff hsm_pos.ne', Real.mul_self_sqrt hm.le]
    have h4 : ‖braket (hb w (2 / nsq w) x₀) ψ‖ ^ 4 = m ^ 2 := by
      rw [hnorm, show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hm.le]
    unfold effDim
    apply one_div_le_one_div_of_le (by positivity)
    rw [← h4]
    exact Finset.single_le_sum (f := fun μ => ‖braket (hb w (2 / nsq w) μ) ψ‖ ^ 4)
      (fun μ _ => by positivity) (Finset.mem_univ x₀)

end Householder


section ZHam
variable {S : Type*} [Fintype S] [DecidableEq S]

def Zs (v : S) : PauliString S := fun u => if u = v then 3 else 0

open Classical in
noncomputable def cZ : PauliString S → ℝ := fun P => if ∃ v, P = Zs v then 1 else 0

lemma Zs_inj : Function.Injective (Zs (S := S)) := by
  intro v v' h
  have := congrFun h v
  simp only [Zs] at this
  by_contra hne
  simp [hne] at this

lemma pauli1_zero (a b : Fin 2) : pauli1 0 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli1]

lemma pauli1_three (a b : Fin 2) : pauli1 3 a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli1]

lemma pauliMat_Zs (v : S) (x y : Config S) :
    pauliMat (Zs v) x y = if x = y then (if x v = 0 then 1 else -1) else 0 := by
  unfold pauliMat
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    rw [Finset.prod_eq_single v]
    · simp [Zs, pauli1_three]
    · intro u _ hu
      simp [Zs, if_neg hu, pauli1_zero]
    · intro h; exact absurd (Finset.mem_univ v) h
  · rw [if_neg hxy]
    obtain ⟨u, hu⟩ : ∃ u, x u ≠ y u := by
      by_contra h; push Not at h; exact hxy (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    by_cases huv : u = v
    · subst huv
      rw [show Zs u u = 3 by simp [Zs], pauli1_three, if_neg hu]
    · rw [show Zs v u = 0 by simp [Zs, huv], pauli1_zero, if_neg hu]

lemma pauliHam_cZ : pauliHam (cZ (S := S)) = ∑ v, pauliMat (Zs v) := by
  classical
  unfold pauliHam cZ
  have h1 : ∀ P : PauliString S, (((if ∃ v, P = Zs v then (1:ℝ) else 0) : ℝ) : ℂ) • pauliMat P =
      if P ∈ Finset.univ.image Zs then pauliMat P else 0 := by
    intro P
    by_cases h : ∃ v, P = Zs v
    · rw [if_pos h, if_pos (by obtain ⟨v, hv⟩ := h; exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv.symm⟩)]
      simp
    · rw [if_neg h, if_neg (by intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm; exact h ⟨v, hv.symm⟩)]
      simp
  simp only [h1]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_image (fun a _ b _ h => Zs_inj h)]

noncomputable def lamZ (x : Config S) : ℝ := ∑ v, (if x v = 0 then 1 else -1)

def wt (x : Config S) : ℕ := (Finset.univ.filter (fun v => x v = 1)).card

lemma H_mulVec (f : Config S → ℂ) :
    pauliHam (cZ (S := S)) *ᵥ f = fun x => ((lamZ x : ℝ) : ℂ) * f x := by
  rw [pauliHam_cZ]
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, pauliMat_Zs, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold lamZ
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro v _
  split_ifs <;> simp

lemma lamZ_wt (x : Config S) : lamZ x = (Fintype.card S : ℝ) - 2 * (wt x : ℝ) := by
  unfold lamZ wt
  have : ∀ v, (if x v = 0 then (1:ℝ) else -1) = 1 - 2 * (if x v = 1 then 1 else 0) := by
    intro v
    rcases Fin.exists_fin_two.mp ⟨x v, rfl⟩ with h | h <;> simp [h] <;> norm_num
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

lemma wt_le (x : Config S) : wt x ≤ Fintype.card S := by
  unfold wt; exact (Finset.card_filter_le _ _).trans (by simp)


lemma pigeon (ψ : Config S → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ∃ k : ℕ, 1 / ((Fintype.card S : ℝ) + 1) ≤
      ∑ x ∈ Finset.univ.filter (fun x => wt x = k), ‖ψ x‖ ^ 2 := by
  set n := Fintype.card S
  have hsum : ∑ k ∈ Finset.range (n + 1), ∑ x ∈ Finset.univ.filter (fun x => wt x = k), ‖ψ x‖ ^ 2 = 1 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := wt) (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le x)))]
    exact hψ
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  have hle : ∑ k ∈ Finset.range (n + 1), (1 / ((n : ℝ) + 1)) ≤
      ∑ k ∈ Finset.range (n + 1), ∑ x ∈ Finset.univ.filter (fun x => wt x = k), ‖ψ x‖ ^ 2 := by
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [mul_one_div, div_self (by positivity)]
  obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨k, hk⟩

lemma exists_bad_basis (ψ : Config S → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ∃ (u : Config S → Config S → ℂ) (E : Config S → ℝ), IsONEigenbasis (pauliHam (cZ (S := S))) u E ∧
      effDim u ψ ≤ ((Fintype.card S : ℝ) + 1) ^ 2 := by
  obtain ⟨k, hk⟩ := pigeon ψ hψ
  have hpos : 0 < 1 / ((Fintype.card S : ℝ) + 1) := by positivity
  have hm : 0 < ∑ x ∈ Finset.univ.filter (fun x => wt x = k), ‖ψ x‖ ^ 2 := lt_of_lt_of_le hpos hk
  obtain ⟨u, E, hON, hE⟩ := adapted lamZ (pauliHam (cZ (S := S))) H_mulVec wt
    (fun x y h => by rw [lamZ_wt, lamZ_wt, h]) ψ k hm
  refine ⟨u, E, hON, hE.trans ?_⟩
  rw [one_div_le (by positivity) (by positivity)]
  rw [one_div, ← inv_pow, ← one_div]
  exact pow_le_pow_left₀ hpos.le hk 2

end ZHam


section Lat

lemma psupp_Zs {D L : ℕ} (v : Site D L) : psupp (Zs v) = {v} := by
  ext u
  by_cases h : u = v
  · subst h; simp [psupp, Zs]
  · simp [psupp, Zs, h]

lemma diam_single {D L : ℕ} (v : Site D L) : diam false ({v} : Finset (Site D L)) = 0 := by
  unfold diam
  rw [Finset.singleton_product_singleton, Finset.sup_singleton]
  unfold latDist coordDist
  simp

lemma satP123 (D L : ℕ) : SatisfiesP123 false 1 1 (cZ (S := Site D L)) := by
  classical
  refine ⟨le_refl _, one_pos, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold cZ
    rw [if_neg]
    rintro ⟨v, hv⟩
    have := congrFun hv v
    simp [Zs] at this
  · intro P hP
    unfold cZ
    rw [if_neg]
    rintro ⟨v, rfl⟩
    rw [psupp_Zs, diam_single] at hP
    exact absurd hP (by norm_num)
  · intro v
    refine ⟨Zs v, ?_, ?_, ?_⟩
    · rw [psupp_Zs]; exact Finset.singleton_nonempty v
    · rw [psupp_Zs]
      intro u hu
      rw [Finset.mem_singleton] at hu
      subst hu
      simp [ball, latDist, coordDist]
    · unfold cZ
      rw [if_pos ⟨v, rfl⟩]; simp
  · intro P
    unfold cZ
    split_ifs <;> simp

lemma qubit_norm (w : QubitSphere) : ∑ b, ‖qubitVec w b‖ ^ 2 = 1 := by
  have hw : ‖(w : R4)‖ = 1 := by simpa using w.2
  rw [EuclideanSpace.norm_eq] at hw
  have h2 : ∑ i, ‖(w : R4) i‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw
    simp only at this
    rwa [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)), one_pow] at this
  rw [Fin.sum_univ_two]
  simp only [qubitVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
  rw [Fin.sum_univ_four] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  linarith [h2]

lemma prodVec_unit {S : Type*} [Fintype S] [DecidableEq S] (w : S → QubitSphere) :
    ∑ x, ‖prodVec w x‖ ^ 2 = 1 := by
  unfold prodVec
  simp only [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun v b => ‖qubitVec (w v) b‖ ^ 2)]
  exact Finset.prod_eq_one (fun v _ => qubit_norm (w v))

end Lat

end S5Dis


open Classical in
theorem solution : ¬ (∀ (D L : ℕ) (periodic : Bool) (r : ℕ) (hmin : ℝ)
    (c : PauliString (Site D L) → ℝ) (hc : SatisfiesP123 periodic r hmin c)
    (β : ℝ) (hβ : |β| < betaC D r hmin)
    (η : ℝ) (hη₀ : 0 < η) (hη : η < Real.log (3 / 2) * (1 - |β| / betaC D r hmin))
    (γ : ℝ) (hγ : γ < (Real.log (3 / 2) * (1 - |β| / betaC D r hmin) - η) / Real.log 2)
    (δ : ℝ) (hδ : (2 : ℝ) ^ (2 * ballCount D r + 1) ≤ δ),
    1 - dispersionConst D r hmin * Real.exp (-η * (Fintype.card (Site D L) : ℝ)) <
      (ensEbd β δ (pauliHam c) {w | ∀ (u : Config (Site D L) → Config (Site D L) → ℂ)
          (E : Config (Site D L) → ℝ), IsONEigenbasis (pauliHam c) u E →
          (2 : ℝ) ^ (γ * (Fintype.card (Site D L) : ℝ)) ≤ effDim u (prodVec w)}).toReal) := by
  intro h
  have hV : ballCount 1 1 = 3 := by decide
  have hbeta : 0 < betaC 1 1 1 := by unfold betaC; rw [hV]; positivity
  have hlog32 : (1:ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3 / 2 by norm_num)
    norm_num at this ⊢; linarith
  have hlog2 := Real.log_two_lt_d9
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (Fintype.card (Site 1 10000) : ℝ) = 10000 := by simp
  have key := h 1 10000 false 1 1 S5Dis.cZ (S5Dis.satP123 1 10000) 0 (by simpa using hbeta)
    (1 / 10) (by norm_num) (by simp only [abs_zero, zero_div, sub_zero, mul_one]; linarith) (1 / 10)
    (by
      simp only [abs_zero, zero_div, sub_zero, mul_one]
      rw [lt_div_iff₀ hlog2pos]; nlinarith)
    ((2 : ℝ) ^ (2 * ballCount 1 1 + 1)) le_rfl
  have hempty : {w : Site 1 10000 → QubitSphere | ∀ (u : Config (Site 1 10000) → Config (Site 1 10000) → ℂ)
      (E : Config (Site 1 10000) → ℝ), IsONEigenbasis (pauliHam S5Dis.cZ) u E →
      (2 : ℝ) ^ ((1 / 10 : ℝ) * (Fintype.card (Site 1 10000) : ℝ)) ≤ effDim u (prodVec w)} = ∅ := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hw
    obtain ⟨u, E, hON, hE⟩ := S5Dis.exists_bad_basis (prodVec w) (S5Dis.prodVec_unit w)
    have h1 := hw u E hON
    rw [hcard] at h1 hE
    have h2 : (2 : ℝ) ^ ((1 / 10 : ℝ) * 10000) = 2 ^ (1000 : ℕ) := by
      rw [show (1 / 10 : ℝ) * 10000 = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2] at h1
    have h3 : ((10000 : ℝ) + 1) ^ 2 < 2 ^ 1000 := by
      have h27 : ((10000 : ℝ) + 1) ^ 2 < 2 ^ 27 := by norm_num
      have h27' : (2 : ℝ) ^ 27 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact lt_of_lt_of_le h27 h27'
    exact absurd (lt_of_le_of_lt (h1.trans hE) h3) (lt_irrefl _)
  rw [hempty] at key
  simp only [measure_empty, ENNReal.toReal_zero] at key
  have hexp : (2 : ℝ) ^ (1000 : ℕ) ≤ Real.exp 1000 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have : Real.exp 1000 = Real.exp 1 ^ (1000 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) he 1000
  have hdc : dispersionConst 1 1 1 ≤ 4 * 2088 ^ 12 := by
    unfold dispersionConst
    rw [hV]
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpos : 0 ≤ (4 : ℝ) ^ (3 + 1) * Real.exp 1 * ((3 : ℕ) : ℝ) / 1 := by positivity
    have hb : (4 : ℝ) ^ (3 + 1) * Real.exp 1 * ((3 : ℕ) : ℝ) / 1 ≤ 2088 := by
      push_cast; nlinarith
    have := pow_le_pow_left₀ hpos hb (4 * 3)
    norm_num at this ⊢
    linarith
  have hfin : dispersionConst 1 1 1 * Real.exp (-(1 / 10) * (Fintype.card (Site 1 10000) : ℝ)) ≤ 1 := by
    rw [hcard, show -(1 / 10 : ℝ) * 10000 = -1000 by norm_num, Real.exp_neg]
    have hpos : 0 < Real.exp 1000 := Real.exp_pos _
    rw [← div_eq_mul_inv, div_le_one hpos]
    have h4 : (4 : ℝ) * 2088 ^ 12 ≤ 2 ^ (1000 : ℕ) := by
      have h136 : (4 : ℝ) * 2088 ^ 12 ≤ 2 ^ 136 := by norm_num
      have h136' : (2 : ℝ) ^ 136 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact le_trans h136 h136'
    exact (hdc.trans h4).trans hexp
  linarith
