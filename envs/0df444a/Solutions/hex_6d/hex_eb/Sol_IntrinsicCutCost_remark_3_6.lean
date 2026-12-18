-- Prove2me | solution 1 for IntrinsicCutCost.remark_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:25:04.670801+00:00
-- url     : https://prove2.me/submissions/7c41c127-42fe-40da-a088-5f192fa3d1c8

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Theorems.hex_32.hex_9c.Thm_IntrinsicCutCost_lemma_3_4

open IntrinsicCutCost
open Matrix
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### Kraus operators of a rank-one channel -/

lemma t35_single_conj {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (x y u w : n) :
    (B * Matrix.single x y (1 : ℂ) * Bᴴ) u w = B u x * star (B w y) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · intro k _ hk
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm hk]
  · simp

lemma t35_kraus_entry {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (h : ∀ ρ : Matrix n n ℂ, ∑ i, K i * ρ * (K i)ᴴ = A * ρ * Aᴴ) (u x w y : n) :
    ∑ i, K i u x * star (K i w y) = A u x * star (A w y) := by
  have := congrFun (congrFun (h (Matrix.single x y 1)) u) w
  rw [Matrix.sum_apply, t35_single_conj] at this
  simp only [t35_single_conj] at this
  exact this

lemma t35_kraus_prop {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (h : ∀ ρ : Matrix n n ℂ, ∑ i, K i * ρ * (K i)ᴴ = A * ρ * Aᴴ) (i : ι) :
    ∃ c : ℂ, K i = c • A := by
  have hsq : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  by_cases hA : A = 0
  · refine ⟨0, ?_⟩
    ext u x
    have h1 := t35_kraus_entry K A h u x u x
    rw [hA] at h1
    simp only [hsq, Matrix.zero_apply, Complex.normSq_zero, Complex.ofReal_zero,
      ← Complex.ofReal_sum] at h1
    have h2 : ∑ j, Complex.normSq (K j u x) = 0 := by exact_mod_cast h1
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp h2 i
      (Finset.mem_univ _)
    rw [Complex.normSq_eq_zero] at h3
    simp [h3]
  · obtain ⟨u0, x0, h0⟩ : ∃ u x, A u x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hA (Matrix.ext hc)
    refine ⟨K i u0 x0 / A u0 x0, ?_⟩
    ext u x
    set a := A u x
    set a0 := A u0 x0
    set c : ι → ℂ := fun j => K j u0 x0 / a0 with hc
    have e1 : ∑ j, K j u x * star (K j u x) = a * star a := t35_kraus_entry K A h u x u x
    have e2 : ∑ j, K j u x * star (c j) = a := by
      have h1 : ∀ j, K j u x * star (c j) = (K j u x * star (K j u0 x0)) / star a0 := by
        intro j
        simp only [hc, star_div₀]
        ring
      simp only [h1]
      rw [← Finset.sum_div, t35_kraus_entry K A h u x u0 x0]
      exact mul_div_cancel_right₀ _ (star_ne_zero.mpr h0)
    have e3 : ∑ j, c j * star (K j u x) = star a := by
      have := congrArg star e2
      rw [star_sum] at this
      simpa [mul_comm] using this
    have e4 : ∑ j, c j * star (c j) = 1 := by
      have h1 : ∀ j, c j * star (c j) = (K j u0 x0 * star (K j u0 x0)) / (a0 * star a0) := by
        intro j
        simp only [hc, star_div₀]
        ring
      simp only [h1]
      rw [← Finset.sum_div, t35_kraus_entry K A h u0 x0 u0 x0]
      exact div_self (mul_ne_zero h0 (star_ne_zero.mpr h0))
    have key : ∑ j, (K j u x - c j * a) * star (K j u x - c j * a) = 0 := by
      have : ∀ j, (K j u x - c j * a) * star (K j u x - c j * a) =
          K j u x * star (K j u x) - star a * (K j u x * star (c j)) -
            a * (c j * star (K j u x)) + a * star a * (c j * star (c j)) := by
        intro j
        rw [star_sub, star_mul']
        ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2,
        e3, e4]
      ring
    simp only [hsq] at key
    rw [← Complex.ofReal_sum] at key
    have h2 : ∑ j, Complex.normSq (K j u x - c j * a) = 0 := by exact_mod_cast key
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp h2 i
      (Finset.mem_univ _)
    rw [Complex.normSq_eq_zero, sub_eq_zero] at h3
    rw [Matrix.smul_apply, smul_eq_mul, h3]

/-! ### Operator Schmidt decompositions across a cut -/

section SR

variable {W : Type} [Fintype W] [DecidableEq W]

def t35_rV (L : Finset W) (x : W → Fin 2) : {w : W // w ∉ L} → Fin 2 := fun w => x w

def t35_tens (L : Finset W) (P : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ)
    (Q : Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ) :
    Matrix (W → Fin 2) (W → Fin 2) ℂ :=
  fun x y => P (restrictCfg L x) (restrictCfg L y) * Q (t35_rV L x) (t35_rV L y)

/-- `X` is a sum of `m` tensor products across `L | Lᶜ`. -/
def t35_SR (L : Finset W) (m : ℕ) (X : Matrix (W → Fin 2) (W → Fin 2) ℂ) : Prop :=
  ∃ (P : Fin m → Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ)
    (Q : Fin m → Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ),
    X = ∑ i, t35_tens L (P i) (Q i)

noncomputable def t35_split (L : Finset W) :
    (W → Fin 2) ≃ ((↥L → Fin 2) × ({x : W // x ∉ L} → Fin 2)) where
  toFun x := (restrictCfg L x, fun q => x q)
  invFun p := glueCfg L p.1 p.2
  left_inv x := by
    funext q
    simp only [glueCfg, restrictCfg]
    split_ifs <;> rfl
  right_inv p := by
    obtain ⟨a, c⟩ := p
    refine Prod.ext ?_ ?_
    · funext ⟨q, hq⟩
      simp [glueCfg, restrictCfg, hq]
    · funext ⟨q, hq⟩
      simp [glueCfg, hq]

lemma t35_restrict_glue (L : Finset W) (a : ↥L → Fin 2) (c : {x : W // x ∉ L} → Fin 2) :
    restrictCfg L (glueCfg L a c) = a := by
  funext ⟨q, hq⟩
  simp [glueCfg, restrictCfg, hq]

lemma t35_rV_glue (L : Finset W) (a : ↥L → Fin 2) (c : {x : W // x ∉ L} → Fin 2) :
    t35_rV L (glueCfg L a c) = c := by
  funext ⟨q, hq⟩
  simp [glueCfg, t35_rV, hq]

lemma t35_sum_split (L : Finset W) {M : Type} [AddCommMonoid M] (F : (W → Fin 2) → M) :
    ∑ x, F x = ∑ a : ↥L → Fin 2, ∑ c : {x : W // x ∉ L} → Fin 2, F (glueCfg L a c) := by
  rw [← (t35_split L).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma t35_tens_mul (L : Finset W) (P P' : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ)
    (Q Q' : Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ) :
    t35_tens L P Q * t35_tens L P' Q' = t35_tens L (P * P') (Q * Q') := by
  ext x z
  rw [Matrix.mul_apply, t35_sum_split L]
  simp only [t35_tens, t35_restrict_glue, t35_rV_glue, Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro c _
  ring

lemma t35_one_eq (L : Finset W) : (1 : Matrix (W → Fin 2) (W → Fin 2) ℂ) = t35_tens L 1 1 := by
  ext x y
  simp only [t35_tens, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have : ¬ (restrictCfg L x = restrictCfg L y ∧ t35_rV L x = t35_rV L y) := by
      rintro ⟨h1, h2⟩
      apply h
      funext w
      by_cases hw : w ∈ L
      · exact congrFun h1 ⟨w, hw⟩
      · exact congrFun h2 ⟨w, hw⟩
    by_cases h1 : restrictCfg L x = restrictCfg L y
    · rw [if_pos h1, if_neg (fun h2 => this ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma t35_SR_one (L : Finset W) : t35_SR L 1 1 :=
  ⟨fun _ => 1, fun _ => 1, by rw [Fin.sum_univ_one, t35_one_eq L]⟩

lemma t35_SR_mul (L : Finset W) {m m' : ℕ} {X Y : Matrix (W → Fin 2) (W → Fin 2) ℂ}
    (hX : t35_SR L m X) (hY : t35_SR L m' Y) : t35_SR L (m * m') (X * Y) := by
  obtain ⟨P, Q, rfl⟩ := hX
  obtain ⟨P', Q', rfl⟩ := hY
  refine ⟨fun k => P (finProdFinEquiv.symm k).1 * P' (finProdFinEquiv.symm k).2,
    fun k => Q (finProdFinEquiv.symm k).1 * Q' (finProdFinEquiv.symm k).2, ?_⟩
  rw [Finset.sum_mul_sum]
  simp only [t35_tens_mul]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv.symm
    (fun p => t35_tens L (P p.1 * P' p.2) (Q p.1 * Q' p.2))).symm

lemma t35_SR_smul (L : Finset W) {m : ℕ} {X : Matrix (W → Fin 2) (W → Fin 2) ℂ} (c : ℂ)
    (hX : t35_SR L m X) : t35_SR L m (c • X) := by
  obtain ⟨P, Q, rfl⟩ := hX
  refine ⟨fun i => c • P i, Q, ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext x y
  simp [t35_tens, mul_assoc]

lemma t35_SR_mono (L : Finset W) {m m' : ℕ} {X : Matrix (W → Fin 2) (W → Fin 2) ℂ}
    (hmm : m ≤ m') (hX : t35_SR L m X) : t35_SR L m' X := by
  obtain ⟨P, Q, rfl⟩ := hX
  refine ⟨fun i => if h : (i : ℕ) < m then P ⟨i, h⟩ else 0, fun i => if h : (i : ℕ) < m then
    Q ⟨i, h⟩ else 0, ?_⟩
  have hz : ∀ i : Fin m', ¬ ((i : ℕ) < m) →
      t35_tens L (if h : (i : ℕ) < m then P ⟨i, h⟩ else 0)
        (if h : (i : ℕ) < m then Q ⟨i, h⟩ else 0) = 0 := by
    intro i hi
    rw [dif_neg hi, dif_neg hi]
    ext x y
    simp [t35_tens]
  rw [← Finset.sum_subset (Finset.subset_univ
    ((Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmm)))
    (fun i _ hi => hz i (by
      intro h
      apply hi
      exact Finset.mem_map.mpr ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩))]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.castLEEmb]

end SR

section SRembed

variable {W : Type} [Fintype W] [DecidableEq W]

lemma t35_SR_in (L S : Finset W) (hS : S ⊆ L) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    t35_SR L 1 (embedOp S M) := by
  let P : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ := fun a b =>
    if (∀ w : ↥L, w.1 ∉ S → a w = b w) then
      M (fun s => a ⟨s.1, hS s.2⟩) (fun s => b ⟨s.1, hS s.2⟩) else 0
  refine ⟨fun _ => P, fun _ => 1, ?_⟩
  rw [Fin.sum_univ_one]
  ext x y
  simp only [embedOp, t35_tens, P, Matrix.one_apply]
  by_cases h : ∀ w, w ∉ S → x w = y w
  · rw [if_pos h, if_pos (show ∀ w : ↥L, w.1 ∉ S → restrictCfg L x w = restrictCfg L y w from
      fun w hw => h w.1 hw)]
    have : t35_rV L x = t35_rV L y := by
      funext w
      exact h w.1 (fun hw => w.2 (hS hw))
    rw [if_pos this, mul_one]
    rfl
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hwS, hne⟩ := h
    by_cases hwL : w ∈ L
    · rw [if_neg (fun h' => hne (h' ⟨w, hwL⟩ hwS)), zero_mul]
    · have : t35_rV L x ≠ t35_rV L y := fun h' => hne (congrFun h' ⟨w, hwL⟩)
      rw [if_neg this, mul_zero]

lemma t35_SR_out (L S : Finset W) (hS : ∀ s ∈ S, s ∉ L) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    t35_SR L 1 (embedOp S M) := by
  let Q : Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ := fun c d =>
    if (∀ w : {w : W // w ∉ L}, w.1 ∉ S → c w = d w) then
      M (fun s => c ⟨s.1, hS s.1 s.2⟩) (fun s => d ⟨s.1, hS s.1 s.2⟩) else 0
  refine ⟨fun _ => 1, fun _ => Q, ?_⟩
  rw [Fin.sum_univ_one]
  ext x y
  simp only [embedOp, t35_tens, Q, Matrix.one_apply]
  by_cases h : ∀ w, w ∉ S → x w = y w
  · rw [if_pos h, if_pos (show ∀ w : {w : W // w ∉ L}, w.1 ∉ S → t35_rV L x w = t35_rV L y w from
      fun w hw => h w.1 hw)]
    have : restrictCfg L x = restrictCfg L y := by
      funext w
      exact h w.1 (fun hw => hS w.1 hw w.2)
    rw [if_pos this, one_mul]
    rfl
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hwS, hne⟩ := h
    by_cases hwL : w ∈ L
    · have : restrictCfg L x ≠ restrictCfg L y := fun h' => hne (congrFun h' ⟨w, hwL⟩)
      rw [if_neg this, zero_mul]
    · rw [if_neg (show ¬ (∀ w' : {w : W // w ∉ L}, w'.1 ∉ S → t35_rV L x w' = t35_rV L y w') from
        fun h' => hne (h' ⟨w, hwL⟩ hwS)), mul_zero]

lemma t35_SR_cross (L S : Finset W) (u v : W) (hS : S = {u, v}) (hu : u ∈ L) (hv : v ∉ L)
    (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) : t35_SR L 4 (embedOp S M) := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  let σ : Fin 2 → Fin 2 → (↥S → Fin 2) := fun p t s => if s.1 = u then p else t
  let P : Fin 2 → Fin 2 → Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ := fun p q a b =>
    if a ⟨u, hu⟩ = p ∧ b ⟨u, hu⟩ = q ∧ (∀ w : ↥L, w.1 ≠ u → a w = b w) then 1 else 0
  let Q : Fin 2 → Fin 2 → Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ :=
    fun p q c d => if (∀ w : {w : W // w ∉ L}, w.1 ≠ v → c w = d w) then
      M (σ p (c ⟨v, hv⟩)) (σ q (d ⟨v, hv⟩)) else 0
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  refine ⟨fun k => P (e.symm k).1 (e.symm k).2, fun k => Q (e.symm k).1 (e.symm k).2, ?_⟩
  rw [← Equiv.sum_comp e (fun k => t35_tens L (P (e.symm k).1 (e.symm k).2)
      (Q (e.symm k).1 (e.symm k).2))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hσ : ∀ z : W → Fin 2, σ (z u) (z v) = restrictCfg S z := by
    intro z
    funext ⟨s, hs⟩
    have hs' : s = u ∨ s = v := by rw [hS] at hs; simpa using hs
    rcases hs' with rfl | rfl
    · simp [σ, restrictCfg]
    · simp [σ, restrictCfg, Ne.symm huv]
  ext x y
  simp only [Matrix.sum_apply, t35_tens]
  rw [Fintype.sum_eq_single (x u)]
  · rw [Fintype.sum_eq_single (y u)]
    · simp only [embedOp, P, Q]
      have e1 : (restrictCfg L x ⟨u, hu⟩ = x u ∧ restrictCfg L y ⟨u, hu⟩ = y u ∧
          ∀ w : ↥L, w.1 ≠ u → restrictCfg L x w = restrictCfg L y w) ↔
          ∀ w : ↥L, w.1 ≠ u → x w = y w := by
        simp [restrictCfg]
      by_cases h : ∀ w, w ∉ S → x w = y w
      · have h1 : ∀ w : ↥L, w.1 ≠ u → x w = y w := by
          intro w hw
          apply h
          rw [hS]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hw, fun h' => hv (h' ▸ w.2)⟩
        have h2 : ∀ w : {w : W // w ∉ L}, w.1 ≠ v → t35_rV L x w = t35_rV L y w := by
          intro w hw
          apply h
          rw [hS]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h' => w.2 (h' ▸ hu), hw⟩
        rw [if_pos h, if_pos (e1.mpr h1), if_pos h2, one_mul, ← hσ x, ← hσ y]
        rfl
      · rw [if_neg h]
        push Not at h
        obtain ⟨w, hwS, hne⟩ := h
        have hw' : w ≠ u ∧ w ≠ v := by
          rw [hS] at hwS
          simpa using hwS
        by_cases hwL : w ∈ L
        · rw [if_neg (fun h' => hne ((e1.mp h') ⟨w, hwL⟩ hw'.1)), zero_mul]
        · rw [if_neg (show ¬ (∀ w' : {w : W // w ∉ L}, w'.1 ≠ v → t35_rV L x w' = t35_rV L y w')
            from fun h' => hne (h' ⟨w, hwL⟩ hw'.2)), mul_zero]
    · intro q hq
      simp only [P]
      rw [if_neg (fun h' => hq (by simpa [restrictCfg] using h'.2.1.symm)), zero_mul]
  · intro p hp
    apply Finset.sum_eq_zero
    intro q _
    simp only [P]
    rw [if_neg (fun h' => hp (by simpa [restrictCfg] using h'.1.symm)), zero_mul]

end SRembed

/-! ### Schmidt bounds for primitives, layers and trajectories -/

section Tree

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
lemma t35_SR_prim (G : SimpleGraph V) (L : Finset V) (p : QOp V) (hp : HwLocal G p)
    (M : Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ) :
    t35_SR L (if p.Crosses L then 4 else 1) (embedOp p.sites M) := by
  rcases hp with h1 | ⟨u, v, huv, hS⟩
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hnc : ¬ p.Crosses L := by
      rintro ⟨a, ha, b, hb, haL, hbL⟩
      rw [hu, Finset.mem_singleton] at ha hb
      exact hbL (hb ▸ ha ▸ haL)
    rw [if_neg hnc]
    by_cases huL : u ∈ L
    · exact t35_SR_in L p.sites (by rw [hu]; simpa using huL) M
    · exact t35_SR_out L p.sites (by intro s hs; rw [hu, Finset.mem_singleton] at hs; exact hs ▸ huL) M
  · have hne : u ≠ v := G.ne_of_adj huv
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · have hnc : ¬ p.Crosses L := by
        rintro ⟨a, ha, b, hb, haL, hbL⟩
        rw [hS] at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> contradiction
      rw [if_neg hnc]
      exact t35_SR_in L p.sites (by rw [hS]; intro s hs; simp at hs; rcases hs with rfl | rfl <;>
        assumption) M
    · have hc : p.Crosses L := ⟨u, by rw [hS]; simp, v, by rw [hS]; simp, hu, hv⟩
      rw [if_pos hc]
      exact t35_SR_cross L p.sites u v hS hu hv M
    · have hc : p.Crosses L := ⟨v, by rw [hS]; simp, u, by rw [hS]; simp, hv, hu⟩
      rw [if_pos hc]
      exact t35_SR_cross L p.sites v u (by rw [hS, Finset.pair_comm]) hv hu M
    · have hnc : ¬ p.Crosses L := by
        rintro ⟨a, ha, b, hb, haL, hbL⟩
        rw [hS] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> contradiction
      rw [if_neg hnc]
      exact t35_SR_out L p.sites (by rw [hS]; intro s hs; simp at hs; rcases hs with rfl | rfl <;>
        assumption) M

lemma t35_SR_list (L : Finset V) : ∀ (m : ℕ) (f : Fin m → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (b : Fin m → ℕ), (∀ i, t35_SR L (b i) (f i)) → t35_SR L (∏ i, b i) (List.ofFn f).prod
  | 0, f, b, _ => by simpa using t35_SR_one L
  | m + 1, f, b, h => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact t35_SR_mul L (h 0) (t35_SR_list L m (fun i => f i.succ) (fun i => b i.succ)
      (fun i => h i.succ))

open Classical in
lemma t35_SR_layer (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G)) (o : Lr.Out)
    (a : Lr.KIdx) :
    t35_SR L (4 ^ (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) (Lr.op o a) := by
  have h := t35_SR_list L Lr.m (fun i => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) (a i)))
    (fun i => if (Lr.prim i).Crosses L then 4 else 1)
    (fun i => t35_SR_prim G L (Lr.prim i) (Lr.prim_ok i) _)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h
  exact h

lemma t35_SR_tree (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      t35_SR L (4 ^ t.countWith (fun p => p.Crosses L) β) (t.op β)
  | GTree.stop _, β => by
    simpa [GTree.op, GTree.countWith] using t35_SR_one L
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have h1 := t35_SR_tree G L (next o) β
    have h2 := t35_SR_layer G L Lr o a
    have h3 := t35_SR_mul L h1 h2
    simp only [GTree.op, GTree.countWith]
    convert h3 using 1
    rw [pow_add, mul_comm]
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.op, GTree.countWith]
    exact t35_SR_smul L _ (t35_SR_tree G L (next i) β)

end Tree

/-! ### Contracting the ancillas -/

section Contract

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- The contraction of a hardware operator with the ancilla input and output. -/
noncomputable def t35_Phi (pos : D ↪ V) (b : Anc pos → Fin 2) (φ : (Anc pos → Fin 2) → ℂ)
    (T : Matrix (V → Fin 2) (V → Fin 2) ℂ) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => ∑ a : Anc pos → Fin 2, T (fullCfg pos x b) (fullCfg pos y a) * φ a

lemma t35_Phi_sum (pos : D ↪ V) (b : Anc pos → Fin 2) (φ : (Anc pos → Fin 2) → ℂ) {ι : Type}
    (s : Finset ι) (T : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    t35_Phi pos b φ (∑ i ∈ s, T i) = ∑ i ∈ s, t35_Phi pos b φ (T i) := by
  ext x y
  simp only [t35_Phi, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma t35_mem_dataIn (pos : D ↪ V) (L : Finset V) (q : D) : q ∈ dataIn pos L ↔ pos q ∈ L := by
  simp [dataIn]

/-- The configuration on `L` from data on `U = Q ∩ L` and ancillas in `L`. -/
noncomputable def t35_cfgL (pos : D ↪ V) (L : Finset V) (α : ↥(dataIn pos L) → Fin 2)
    (a1 : {w : Anc pos // w.1 ∈ L} → Fin 2) : ↥L → Fin 2 := fun w => by
  classical
  exact if h : ∃ q, pos q = w.1 then
    α ⟨h.choose, (t35_mem_dataIn pos L _).mpr (by rw [h.choose_spec]; exact w.2)⟩
  else a1 ⟨⟨w.1, fun q hq => h ⟨q, hq⟩⟩, w.2⟩

/-- The configuration off `L`. -/
noncomputable def t35_cfgLc (pos : D ↪ V) (L : Finset V)
    (γ : {q : D // q ∉ dataIn pos L} → Fin 2)
    (a2 : {w : Anc pos // w.1 ∉ L} → Fin 2) : {w : V // w ∉ L} → Fin 2 := fun w => by
  classical
  exact if h : ∃ q, pos q = w.1 then
    γ ⟨h.choose, fun hq => w.2 (by rw [← h.choose_spec]; exact (t35_mem_dataIn pos L _).mp hq)⟩
  else a2 ⟨⟨w.1, fun q hq => h ⟨q, hq⟩⟩, w.2⟩

lemma t35_cfgL_spec (pos : D ↪ V) (L : Finset V) (x : D → Fin 2) (a : Anc pos → Fin 2) :
    restrictCfg L (fullCfg pos x a) =
      t35_cfgL pos L (restrictCfg (dataIn pos L) x) (fun w => a w.1) := by
  funext w
  simp only [restrictCfg, fullCfg, t35_cfgL]
  all_goals (split_ifs <;> rfl)

lemma t35_cfgLc_spec (pos : D ↪ V) (L : Finset V) (x : D → Fin 2) (a : Anc pos → Fin 2) :
    t35_rV L (fullCfg pos x a) =
      t35_cfgLc pos L (t35_rV (dataIn pos L) x) (fun w => a w.1) := by
  funext w
  simp only [t35_rV, fullCfg, t35_cfgLc]
  all_goals (split_ifs <;> rfl)

lemma t35_cut_Phi_tens (pos : D ↪ V) (L : Finset V) (b : Anc pos → Fin 2)
    (ψ : (w : Anc pos) → Fin 2 → ℂ)
    (P : Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ)
    (Q : Matrix ({w : V // w ∉ L} → Fin 2) ({w : V // w ∉ L} → Fin 2) ℂ) :
    cutMatrix (dataIn pos L) (vecOp (t35_Phi pos b (fun a => ∏ w, ψ w (a w)) (t35_tens L P Q))) =
      Matrix.vecMulVec
        (fun p : (↥(dataIn pos L) → Fin 2) × (↥(dataIn pos L) → Fin 2) =>
          ∑ a1 : {w : Anc pos // w.1 ∈ L} → Fin 2,
            P (t35_cfgL pos L p.1 (fun w => b w.1)) (t35_cfgL pos L p.2 a1) * ∏ w, ψ w.1 (a1 w))
        (fun p : ({q : D // q ∉ dataIn pos L} → Fin 2) × ({q : D // q ∉ dataIn pos L} → Fin 2) =>
          ∑ a2 : {w : Anc pos // w.1 ∉ L} → Fin 2,
            Q (t35_cfgLc pos L p.1 (fun w => b w.1)) (t35_cfgLc pos L p.2 a2) *
              ∏ w, ψ w.1 (a2 w)) := by
  ext p q
  simp only [cutMatrix, vecOp, t35_Phi, t35_tens, Matrix.vecMulVec_apply, t35_cfgL_spec,
    t35_cfgLc_spec, t35_restrict_glue, t35_rV_glue]
  rw [Finset.sum_mul_sum]
  rw [← (Equiv.piEquivPiSubtypeProd (fun w : Anc pos => w.1 ∈ L) (fun _ => Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a2 _
  have hprod : ∏ w, ψ w ((Equiv.piEquivPiSubtypeProd (fun w : Anc pos => w.1 ∈ L)
      (fun _ => Fin 2)).symm (a1, a2) w) = (∏ w, ψ w.1 (a1 w)) * ∏ w, ψ w.1 (a2 w) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : Anc pos => w.1 ∈ L)]
    congr 1
    · apply Finset.prod_congr rfl; intro w _
      simp [Equiv.piEquivPiSubtypeProd, w.2]
    · apply Finset.prod_congr rfl; intro w _
      simp [Equiv.piEquivPiSubtypeProd, w.2]
  have h1 : (fun w : {w : Anc pos // w.1 ∈ L} => (Equiv.piEquivPiSubtypeProd
      (fun w : Anc pos => w.1 ∈ L) (fun _ => Fin 2)).symm (a1, a2) w.1) = a1 := by
    funext w; simp [Equiv.piEquivPiSubtypeProd, w.2]
  have h2 : (fun w : {w : Anc pos // w.1 ∉ L} => (Equiv.piEquivPiSubtypeProd
      (fun w : Anc pos => w.1 ∈ L) (fun _ => Fin 2)).symm (a1, a2) w.1) = a2 := by
    funext w; simp [Equiv.piEquivPiSubtypeProd, w.2]
  rw [hprod, h1, h2]
  ring

end Contract


/-! ### Single-qubit Paulis -/

/-- `σ(b) = (-1)^b`. -/
def l33_sg (b : ZMod 2) : ℂ := if b = 1 then -1 else 1

lemma l33_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this a

lemma l33_sg_add (a b : ZMod 2) : l33_sg (a + b) = l33_sg a * l33_sg b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases l33_zmod2_cases a with rfl | rfl <;> rcases l33_zmod2_cases b with rfl | rfl <;>
    simp [l33_sg, h11]

lemma l33_sg_mul_self (a : ZMod 2) : l33_sg a * l33_sg a = 1 := by
  rcases l33_zmod2_cases a with rfl | rfl <;> simp [l33_sg]

/-- `X^x Z^z` on one qubit: entry `(a, b)` is `[a = b + x] (-1)^{z b}`. -/
def l33_xz (x z : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => (if ((a : ℕ) : ZMod 2) = ((b : ℕ) : ZMod 2) + x then 1 else 0) *
    l33_sg (z * ((b : ℕ) : ZMod 2))

lemma l33_h11 : (1 : ZMod 2) + 1 = 0 := by decide
lemma l33_hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
lemma l33_hv0 : ZMod.val (0 : ZMod 2) = 0 := rfl

lemma l33_pauli1_eq (x z : ZMod 2) :
    pauli1 x z = (if x = 1 ∧ z = 1 then Complex.I else 1) • l33_xz x z := by
  ext a b
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [pauli1, l33_xz, l33_sg, l33_h11, l33_hv1, l33_hv0]

lemma l33_xz_mul (x z x' z' : ZMod 2) :
    l33_xz x z * l33_xz x' z' = l33_sg (z * x') • l33_xz (x + x') (z + z') := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    rcases l33_zmod2_cases x' with rfl | rfl <;> rcases l33_zmod2_cases z' with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [l33_xz, l33_sg, l33_h11]

lemma l33_xz_trace (x z : ZMod 2) :
    Matrix.trace (l33_xz x z) = if x = 0 ∧ z = 0 then 2 else 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    simp [l33_xz, l33_sg, l33_h11] <;> norm_num

lemma l33_sg_sum {ι : Type} (s : Finset ι) (t : ι → ZMod 2) :
    ∏ i ∈ s, l33_sg (t i) = l33_sg (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l33_sg]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, l33_sg_add]

/-! ### Multi-qubit Paulis -/

/-- `X^x Z^z` on all the qubits `D`. -/
def l33_XZ {D : Type} [Fintype D] (v : BinVec D) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun a b => ∏ q, l33_xz (v (q, 0)) (v (q, 1)) (a q) (b q)

/-- The phase of `pauliOp v` relative to `l33_XZ v`. -/
def l33_th {D : Type} [Fintype D] (v : BinVec D) : ℂ :=
  ∏ q, (if v (q, 0) = 1 ∧ v (q, 1) = 1 then Complex.I else 1)

lemma l33_pauliOp_eq {D : Type} [Fintype D] (v : BinVec D) :
    pauliOp v = l33_th v • l33_XZ v := by
  ext a b
  simp only [pauliOp, l33_pauli1_eq, Matrix.smul_apply, smul_eq_mul, l33_XZ, l33_th,
    Finset.prod_mul_distrib]

/-- The exponent of the sign in `XZ v * XZ w`. -/
def l33_sv {D : Type} [Fintype D] (v w : BinVec D) : ZMod 2 := ∑ q, v (q, 1) * w (q, 0)

lemma l33_XZ_mul {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D) :
    l33_XZ v * l33_XZ w = l33_sg (l33_sv v w) • l33_XZ (v + w) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [l33_XZ]
  have h1 : (∑ c : D → Fin 2, (∏ q, l33_xz (v (q, 0)) (v (q, 1)) (a q) (c q)) *
      ∏ q, l33_xz (w (q, 0)) (w (q, 1)) (c q) (b q)) =
      ∏ q, ∑ cq : Fin 2, l33_xz (v (q, 0)) (v (q, 1)) (a q) cq *
        l33_xz (w (q, 0)) (w (q, 1)) cq (b q) := by
    rw [Fintype.prod_sum (fun q (cq : Fin 2) => l33_xz (v (q, 0)) (v (q, 1)) (a q) cq *
        l33_xz (w (q, 0)) (w (q, 1)) cq (b q))]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.prod_mul_distrib]
  rw [h1]
  have h2 : ∀ q, (∑ cq : Fin 2, l33_xz (v (q, 0)) (v (q, 1)) (a q) cq *
        l33_xz (w (q, 0)) (w (q, 1)) cq (b q)) =
      l33_sg (v (q, 1) * w (q, 0)) * l33_xz ((v + w) (q, 0)) ((v + w) (q, 1)) (a q) (b q) := by
    intro q
    rw [← Matrix.mul_apply, l33_xz_mul]
    rfl
  rw [Finset.prod_congr rfl (fun q _ => h2 q), Finset.prod_mul_distrib, l33_sg_sum]
  rfl

lemma l33_xz_trace' (x z : ZMod 2) :
    ∑ a : Fin 2, l33_xz x z a a = if x = 0 ∧ z = 0 then 2 else 0 := l33_xz_trace x z

lemma l33_XZ_trace {D : Type} [Fintype D] [DecidableEq D] (v : BinVec D) :
    Matrix.trace (l33_XZ v) = if v = 0 then (2 : ℂ) ^ Fintype.card D else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, l33_XZ]
  rw [← Fintype.prod_sum (fun q (aq : Fin 2) => l33_xz (v (q, 0)) (v (q, 1)) aq aq)]
  simp only [l33_xz_trace']
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨⟨q, i⟩, hq⟩ : ∃ p, v p ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    rw [if_neg]
    intro h
    fin_cases i
    · exact hq h.1
    · exact hq h.2

lemma l33_XZ_zero {D : Type} [Fintype D] [DecidableEq D] : l33_XZ (0 : BinVec D) = 1 := by
  ext a b
  simp only [l33_XZ, Pi.zero_apply, Matrix.one_apply]
  have h1 : ∀ q, l33_xz 0 0 (a q) (b q) = if a q = b q then 1 else 0 := by
    intro q
    simp only [l33_xz, add_zero, zero_mul, l33_sg, mul_one]
    have hc : ∀ x y : Fin 2, ((x : ℕ) : ZMod 2) = ((y : ℕ) : ZMod 2) ↔ x = y := by decide
    simp only [hc]
    split_ifs <;> simp_all
  simp only [h1]
  split_ifs with hab
  · subst hab; simp
  · obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra h; push Not at h; exact hab (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma l33_sv_add_symm {D : Type} [Fintype D] (v w : BinVec D) :
    l33_sv v w + l33_sv w v = symp v w := by
  simp only [l33_sv, symp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma l33_XZ_comm {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D) (h : symp v w = 0) :
    l33_XZ v * l33_XZ w = l33_XZ w * l33_XZ v := by
  rw [l33_XZ_mul, l33_XZ_mul, add_comm v w]
  congr 1
  have h1 := l33_sv_add_symm v w
  rw [h] at h1
  have h2 : l33_sv v w = l33_sv w v := by
    have : l33_sv v w = - l33_sv w v := eq_neg_of_add_eq_zero_left h1
    rw [this, ZMod.neg_eq_self_mod_two]
  rw [h2]

lemma l33_th_sq {D : Type} [Fintype D] (v : BinVec D) :
    l33_th v * l33_th v = l33_sg (∑ q, v (q, 0) * v (q, 1)) := by
  rw [l33_th, ← Finset.prod_mul_distrib, ← l33_sg_sum]
  apply Finset.prod_congr rfl
  intro q _
  rcases l33_zmod2_cases (v (q, 0)) with h0 | h0 <;> rcases l33_zmod2_cases (v (q, 1)) with h1 | h1 <;>
    simp [h0, h1, l33_sg]

lemma l33_pauliOp_sq {D : Type} [Fintype D] [DecidableEq D] (v : BinVec D) :
    pauliOp v * pauliOp v = 1 := by
  rw [l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul]
  have hvv : v + v = 0 := by
    funext p
    have : ∀ b : ZMod 2, b + b = 0 := by decide
    exact this (v p)
  rw [hvv, l33_XZ_zero, l33_th_sq, ← l33_sg_add]
  have : ∑ q, v (q, 0) * v (q, 1) + l33_sv v v = 0 := by
    simp only [l33_sv, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro q _
    have : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
    exact this _ _
  rw [this]
  simp [l33_sg]

lemma l33_pauli1_herm (x z : ZMod 2) (a b : Fin 2) : star (pauli1 x z b a) = pauli1 x z a b := by
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [pauli1, l33_hv1, l33_hv0]

lemma l33_pauliOp_herm {D : Type} [Fintype D] (v : BinVec D) : (pauliOp v)ᴴ = pauliOp v := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp, star_prod, l33_pauli1_herm]

lemma l33_pauliOp_comm {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D) (h : symp v w = 0) :
    pauliOp v * pauliOp w = pauliOp w * pauliOp v := by
  rw [l33_pauliOp_eq, l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, l33_XZ_comm v w h, smul_smul, smul_smul, mul_comm (l33_th v)]

/-! ### Hermiticity of syndrome projectors -/

lemma t35_list_herm {n : Type} [Fintype n] [DecidableEq n] : ∀ (r : ℕ) (f : Fin r → Matrix n n ℂ),
    (∀ i j, f i * f j = f j * f i) → (∀ i, (f i)ᴴ = f i) → ((List.ofFn f).prod)ᴴ = (List.ofFn f).prod
  | 0, f, _, _ => by simp
  | r + 1, f, hc, hh => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.conjTranspose_mul,
      t35_list_herm r (fun i => f i.succ) (fun i j => hc _ _) (fun i => hh _), hh 0]
    symm
    apply Commute.eq
    apply Commute.list_prod_right
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hc 0 j.succ

lemma t35_check_herm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (j : Fin C.r) :
    (C.check j)ᴴ = C.check j := by
  simp only [PauliList.check, Matrix.conjTranspose_smul, l33_pauliOp_herm]
  split_ifs <;> simp

lemma t35_check_comm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (i j : Fin C.r) : C.check i * C.check j = C.check j * C.check i := by
  simp only [PauliList.check, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    l33_pauliOp_comm _ _ (hC i j), mul_comm]

lemma t35_proj_herm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (s : Fin C.r → ZMod 2) : (C.proj s)ᴴ = C.proj s := by
  unfold PauliList.proj
  apply t35_list_herm
  · intro i j
    have hc : Commute (C.check i) (C.check j) := t35_check_comm C hC i j
    have h1 : Commute (C.check i) (1 + (if s j = 1 then (-1 : ℂ) else 1) • C.check j) :=
      (Commute.one_right _).add_right (hc.smul_right _)
    have h2 : Commute (1 + (if s i = 1 then (-1 : ℂ) else 1) • C.check i)
        (1 + (if s j = 1 then (-1 : ℂ) else 1) • C.check j) :=
      (Commute.one_left _).add_left (h1.smul_left _)
    exact ((h2.smul_left _).smul_right _).eq
  · intro i
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, t35_check_herm]
    congr 1
    · simp
    · congr 2
      split_ifs <;> simp

/-! ### Rank facts -/

lemma t35_rank_add_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma t35_rank_sum_le {m n ι : Type} [Fintype m] [Fintype n] [DecidableEq n] (s : Finset ι)
    (A : ι → Matrix m n ℂ) (h : ∀ i, (A i).rank ≤ 1) : (∑ i ∈ s, A i).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact (t35_rank_add_le _ _).trans (by have := h a; omega)

lemma t35_rank_smul {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (c : ℂ) (hc : c ≠ 0)
    (A : Matrix m n ℂ) : (c • A).rank = A.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)

/-! ### Part 1: `χ ≤ 2 g_L(β)` -/

section Part1

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma t35_cut_sum {X : Type} [Fintype X] [DecidableEq X] (U : Finset X) {ι : Type}
    (s : Finset ι) (A : ι → Matrix (X → Fin 2) (X → Fin 2) ℂ) :
    cutMatrix U (vecOp (∑ i ∈ s, A i)) = ∑ i ∈ s, cutMatrix U (vecOp (A i)) := by
  ext p q
  simp [cutMatrix, vecOp, Matrix.sum_apply]

lemma t35_cut_smul {X : Type} [Fintype X] [DecidableEq X] (U : Finset X) (z : ℂ)
    (A : Matrix (X → Fin 2) (X → Fin 2) ℂ) :
    cutMatrix U (vecOp (z • A)) = z • cutMatrix U (vecOp A) := by
  ext p q
  simp [cutMatrix, vecOp]

lemma t35_K_rank {G : SimpleGraph V} {pos : D ↪ V} {R : Type} (c : HwCircuit G pos R)
    (L : Finset V) (β : c.FTraj) :
    (cutMatrix (dataIn pos L) (vecOp (c.K β))).rank ≤ 4 ^ c.cross L β := by
  obtain ⟨P, Q, hPQ⟩ := t35_SR_tree G L c.tree β.2.1
  have hK : c.K β = t35_Phi pos β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w))
      (c.tree.op β.2.1) := rfl
  rw [hK, hPQ, t35_Phi_sum, t35_cut_sum]
  have := t35_rank_sum_le Finset.univ
    (fun i => cutMatrix (dataIn pos L) (vecOp (t35_Phi pos β.2.2
      (fun a => ∏ w, c.ancVec w (β.1 w) (a w)) (t35_tens L (P i) (Q i)))))
    (fun i => by
      rw [t35_cut_Phi_tens pos L β.2.2 (fun w t => c.ancVec w (β.1 w) t)]
      exact Matrix.rank_vecMulVec_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma t35_K_prop {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (β : c.FTraj) :
    ∃ z : ℂ, c.K β = z • C.proj (c.report β) := by
  set F := Finset.univ.filter (fun β' : c.FTraj => c.report β' = c.report β)
  have h : ∀ ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ,
      ∑ β' : F, c.K β'.1 * ρ * (c.K β'.1)ᴴ =
        C.proj (c.report β) * ρ * (C.proj (c.report β))ᴴ := by
    intro ρ
    rw [t35_proj_herm C hC, ← hex (c.report β) ρ]
    exact Finset.sum_coe_sort F (fun β' => c.K β' * ρ * (c.K β')ᴴ)
  exact t35_kraus_prop (fun β' : F => c.K β'.1) (C.proj (c.report β)) h
    ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

lemma t35_rank_proj (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2)
    (U : Finset D) :
    (cutMatrix U (vecOp (C.proj s))).rank = 2 ^ chi C.space (U : Set D) := by
  have h34 := lemma_3_4 C hC hI s U
  simp only [] at h34
  obtain ⟨_, hrank, _⟩ := h34
  rw [Matrix.rank_self_mul_conjTranspose] at hrank
  set σ : ℂ := ((Real.sqrt (C.proj s).trace.re : ℝ) : ℂ)⁻¹
  have hM : cutMatrix U (fun p => σ * vecOp (C.proj s) p) = σ • cutMatrix U (vecOp (C.proj s)) := by
    ext p q
    simp [cutMatrix, vecOp]
  rw [hM] at hrank
  by_cases hσ : σ = 0
  · rw [hσ, zero_smul, Matrix.rank_zero] at hrank
    exact absurd hrank.symm (by positivity)
  · rw [t35_rank_smul σ hσ] at hrank
    exact hrank

lemma t35_part1 {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (β : c.FTraj) (hβ : c.K β ≠ 0) :
    chi C.space (dataIn pos L : Set D) ≤ 2 * c.cross L β := by
  obtain ⟨z, hz⟩ := t35_K_prop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  have h1 := t35_K_rank c L β
  rw [hz, t35_cut_smul, t35_rank_smul z hz0, t35_rank_proj C hC hI] at h1
  have h2 : 2 ^ chi C.space (dataIn pos L : Set D) ≤ 2 ^ (2 * c.cross L β) := by
    rw [pow_mul]; norm_num; exact h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

end Part1

/-! ### Parts 2 and 3 -/

section Parts23

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma t35_pair_eq (a b c d : V) (h : s(a, b) = s(c, d)) : ({a, b} : Finset V) = {c, d} := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Finset.pair_comm]

lemma t35_mem_edgeBoundary (G : SimpleGraph V) (L : Finset V) (u v : V) (h : G.Adj u v)
    (hu : u ∈ L) (hv : v ∉ L) : s(u, v) ∈ edgeBoundary G L := by
  classical
  unfold edgeBoundary
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h, u, v, rfl, hu, hv⟩

open Classical in
lemma t35_layer_cross_le (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G)) :
    (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card ≤ (edgeBoundary G L).card := by
  set F := Finset.univ.filter fun i => (Lr.prim i).Crosses L
  by_cases hF : F = ∅
  · rw [hF, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  have hcr0 : (Lr.prim i0).Crosses L := (Finset.mem_filter.mp hi0).2
  obtain ⟨v0, -, -, -, -, -⟩ := hcr0
  have hpair : ∀ i, (Lr.prim i).Crosses L →
      ∃ u v, G.Adj u v ∧ (Lr.prim i).sites = {u, v} ∧ u ∈ L ∧ v ∉ L := by
    intro i hi
    obtain ⟨a, ha, b, hb, haL, hbL⟩ := hi
    have hab : a ≠ b := fun h => hbL (h ▸ haL)
    rcases Lr.prim_ok i with h1 | ⟨u, v, huv, hS⟩
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      rw [hw, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · have ha' := ha
      have hb' := hb
      rw [hS] at ha' hb'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      refine ⟨a, b, ?_, ?_, haL, hbL⟩
      · rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> subst h1 <;> subst h2
        · exact absurd rfl hab
        · exact huv
        · exact huv.symm
        · exact absurd rfl hab
      · rw [hS]
        rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> subst h1 <;> subst h2
        · exact absurd rfl hab
        · rfl
        · exact Finset.pair_comm _ _
        · exact absurd rfl hab
  let f : Fin Lr.m → Sym2 V := fun i =>
    if h : (Lr.prim i).Crosses L then s((hpair i h).choose, (hpair i h).choose_spec.choose)
    else s(v0, v0)
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have hc : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    obtain ⟨huv, hS, hu, hv⟩ := (hpair i hc).choose_spec.choose_spec
    have : f i = s((hpair i hc).choose, (hpair i hc).choose_spec.choose) := dif_pos hc
    rw [this]
    exact t35_mem_edgeBoundary G L _ _ huv hu hv
  · intro i hi j hj hij
    have hci : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    have hcj : (Lr.prim j).Crosses L := (Finset.mem_filter.mp hj).2
    obtain ⟨-, hSi, -, -⟩ := (hpair i hci).choose_spec.choose_spec
    obtain ⟨-, hSj, -, -⟩ := (hpair j hcj).choose_spec.choose_spec
    have hfi : f i = s((hpair i hci).choose, (hpair i hci).choose_spec.choose) := dif_pos hci
    have hfj : f j = s((hpair j hcj).choose, (hpair j hcj).choose_spec.choose) := dif_pos hcj
    have hsame : (Lr.prim i).sites = (Lr.prim j).sites :=
      hSi.trans ((t35_pair_eq _ _ _ _ (hfi.symm.trans (hij.trans hfj))).trans hSj.symm)
    by_contra hne
    have hd := Lr.disj i j hne
    rw [hsame] at hd
    have hne' : (Lr.prim j).sites.Nonempty := ⟨_, hSj ▸ Finset.mem_insert_self _ _⟩
    rw [Finset.disjoint_self_iff_empty] at hd
    rw [hd] at hne'
    exact Finset.not_nonempty_empty hne'

open Classical in
lemma t35_cross_le_layers (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      t.countWith (fun p => p.Crosses L) β ≤ t.layers β * (edgeBoundary G L).card
  | GTree.stop _, β => by simp [GTree.countWith, GTree.layers]
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have ih := t35_cross_le_layers G L (next o) β
    simp only [GTree.countWith, GTree.layers]
    have hl := t35_layer_cross_le G L Lr
    by_cases hm : 0 < Lr.m
    · rw [if_pos hm]
      calc _ ≤ (edgeBoundary G L).card + GTree.layers (next o) β * (edgeBoundary G L).card := by
            convert Nat.add_le_add hl ih using 2
        _ = _ := by ring
    · rw [if_neg hm]
      have h0 : Lr.m = 0 := by omega
      have : (Finset.univ.filter fun i => (Lr.prim i).Crosses L) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i
        exact absurd i.2 (by omega)
      calc _ ≤ 0 + GTree.layers (next o) β * (edgeBoundary G L).card := by
            convert Nat.add_le_add (le_of_eq (Finset.card_eq_zero.mpr (by convert this))) ih using 2
        _ = _ := by ring
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.countWith, GTree.layers]
    exact t35_cross_le_layers G L (next i) β

lemma t35_exists_nonzero {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    ∃ β : c.FTraj, c.K β ≠ 0 := by
  have hr := t35_rank_proj C hC hI 0 ∅
  have hP : C.proj 0 ≠ 0 := by
    intro h
    rw [h] at hr
    have : cutMatrix (∅ : Finset D) (vecOp (0 : Matrix (D → Fin 2) (D → Fin 2) ℂ)) = 0 := by
      ext p q; simp [cutMatrix, vecOp]
    rw [this, Matrix.rank_zero] at hr
    exact absurd hr.symm (by positivity)
  by_contra hall
  push Not at hall
  have h := hex 0 1
  simp only [Matrix.mul_one, hall, Matrix.zero_mul, Finset.sum_const_zero] at h
  have h2 : (C.proj 0)ᴴ * C.proj 0 = 0 := by rw [t35_proj_herm C hC]; exact h.symm
  exact hP (Matrix.conjTranspose_mul_self_eq_zero.mp h2)

lemma t35_layers_le_depth {G : SimpleGraph V} {pos : D ↪ V} {R : Type} (c : HwCircuit G pos R)
    (β : c.FTraj) (hβ : c.K β ≠ 0) : c.tree.layers β.2.1 ≤ c.depth := by
  unfold HwCircuit.depth
  exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layers β.2.1) (by simp [hβ])

end Parts23


/-! ## Rank-two primitives -/

section RankTwo

variable {W : Type} [Fintype W] [DecidableEq W]

lemma f1_pair_cases (S : Finset W) (u v : W) (hS : S = {u, v}) (q : ↥S) :
    q.1 = u ∨ q.1 = v := by
  have h' : q.1 ∈ ({u, v} : Finset W) := by rw [← hS]; exact q.2
  simpa using h'

lemma f1_prod_pair (S : Finset W) (u v : W) (hS : S = {u, v}) (huv : u ≠ v)
    (hu : u ∈ S) (hv : v ∈ S) (f : ↥S → ℂ) : ∏ q, f q = f ⟨u, hu⟩ * f ⟨v, hv⟩ := by
  have huniv : (Finset.univ : Finset ↥S) = {⟨u, hu⟩, ⟨v, hv⟩} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases f1_pair_cases S u v hS q with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  rw [huniv, Finset.prod_pair (fun h => huv (congrArg Subtype.val h))]

lemma f1_fun_ext_pair (S : Finset W) (u v : W) (hS : S = {u, v}) (hu : u ∈ S) (hv : v ∈ S)
    (x y : ↥S → Fin 2) : x = y ↔ x ⟨u, hu⟩ = y ⟨u, hu⟩ ∧ x ⟨v, hv⟩ = y ⟨v, hv⟩ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext q
    rcases f1_pair_cases S u v hS q with h | h
    · have : q = ⟨u, hu⟩ := Subtype.ext h
      rw [this]; exact h1
    · have : q = ⟨v, hv⟩ := Subtype.ext h
      rw [this]; exact h2

/-- A two-site operator that is a sum of two products across the cut has Schmidt rank `≤ 2`. -/
lemma f1_SR_two (L S : Finset W) (u v : W) (hS : S = {u, v}) (hu : u ∈ L) (hv : v ∉ L)
    (huS : u ∈ S) (hvS : v ∈ S) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ)
    (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ x y : ↥S → Fin 2, M x y =
      ∑ k, A k (x ⟨u, huS⟩) (y ⟨u, huS⟩) * B k (x ⟨v, hvS⟩) (y ⟨v, hvS⟩)) :
    t35_SR L 2 (embedOp S M) := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  let P : Fin 2 → Matrix (↥L → Fin 2) (↥L → Fin 2) ℂ := fun k a b =>
    A k (a ⟨u, hu⟩) (b ⟨u, hu⟩) * (if (∀ w : ↥L, w.1 ≠ u → a w = b w) then 1 else 0)
  let Q : Fin 2 → Matrix ({w : W // w ∉ L} → Fin 2) ({w : W // w ∉ L} → Fin 2) ℂ := fun k c d =>
    B k (c ⟨v, hv⟩) (d ⟨v, hv⟩) * (if (∀ w : {w : W // w ∉ L}, w.1 ≠ v → c w = d w) then 1 else 0)
  refine ⟨P, Q, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, t35_tens, P, Q, embedOp]
  by_cases h : ∀ w, w ∉ S → x w = y w
  · have h1 : ∀ w : ↥L, w.1 ≠ u → restrictCfg L x w = restrictCfg L y w := by
      intro w hw
      apply h
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hw, fun h' => hv (h' ▸ w.2)⟩
    have h2 : ∀ w : {w : W // w ∉ L}, w.1 ≠ v → t35_rV L x w = t35_rV L y w := by
      intro w hw
      apply h
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h' => w.2 (h' ▸ hu), hw⟩
    rw [if_pos h, hM]
    apply Finset.sum_congr rfl
    intro k _
    rw [if_pos h1, if_pos h2]
    simp only [mul_one]
    rfl
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hwS, hne⟩ := h
    have hw' : w ≠ u ∧ w ≠ v := by
      rw [hS] at hwS
      simpa using hwS
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hwL : w ∈ L
    · rw [if_neg (show ¬ (∀ w' : ↥L, w'.1 ≠ u → restrictCfg L x w' = restrictCfg L y w') from
        fun h' => hne (h' ⟨w, hwL⟩ hw'.1))]
      simp
    · rw [if_neg (show ¬ (∀ w' : {w : W // w ∉ L}, w'.1 ≠ v → t35_rV L x w' = t35_rV L y w') from
        fun h' => hne (h' ⟨w, hwL⟩ hw'.2))]
      simp

end RankTwo

section Gates

variable {W : Type} [Fintype W] [DecidableEq W]

lemma f1_embed_smul (S : Finset W) (z : ℂ) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    embedOp S (z • M) = z • embedOp S M := by
  ext x y
  simp only [embedOp, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma f1_other (S : Finset W) (u v : W) (hS : S = {u, v}) (huS : u ∈ S) (hvS : v ∈ S)
    (c t : ↥S) (hct : c ≠ t) :
    (c = ⟨u, huS⟩ ∧ t = ⟨v, hvS⟩) ∨ (c = ⟨v, hvS⟩ ∧ t = ⟨u, huS⟩) := by
  rcases f1_pair_cases S u v hS c with hc | hc <;> rcases f1_pair_cases S u v hS t with ht | ht
  · exact absurd (Subtype.ext (hc.trans ht.symm)) hct
  · left; exact ⟨Subtype.ext hc, Subtype.ext ht⟩
  · right; exact ⟨Subtype.ext hc, Subtype.ext ht⟩
  · exact absurd (Subtype.ext (hc.trans ht.symm)) hct

lemma f1_forall_ne (S : Finset W) (u v : W) (hS : S = {u, v}) (huS : u ∈ S) (hvS : v ∈ S)
    (huv : u ≠ v) (x y : ↥S → Fin 2) :
    (∀ w : ↥S, w ≠ ⟨v, hvS⟩ → x w = y w) ↔ x ⟨u, huS⟩ = y ⟨u, huS⟩ := by
  constructor
  · intro h; exact h _ (fun h' => huv (congrArg Subtype.val h'))
  · intro h w hw
    rcases f1_pair_cases S u v hS w with h1 | h1
    · have : w = ⟨u, huS⟩ := Subtype.ext h1
      rw [this]; exact h
    · exact absurd (Subtype.ext h1) hw

lemma f1_cnot_decomp (S : Finset W) (u v : W) (hS : S = {u, v}) (huv : u ≠ v) (huS : u ∈ S)
    (hvS : v ∈ S) (c t : ↥S) (hct : c ≠ t) :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, ∀ x y : ↥S → Fin 2, QOp.cnotOn c t x y =
      ∑ k, A k (x ⟨u, huS⟩) (y ⟨u, huS⟩) * B k (x ⟨v, hvS⟩) (y ⟨v, hvS⟩) := by
  rcases f1_other S u v hS huS hvS c t hct with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun k a a' => if a = k ∧ a' = k then 1 else 0, fun k b b' => if b = b' + k then 1 else 0,
      ?_⟩
    intro x y
    simp only [QOp.cnotOn, f1_forall_ne S u v hS huS hvS huv x y, Fin.sum_univ_two]
    generalize x ⟨u, huS⟩ = a1
    generalize y ⟨u, huS⟩ = a2
    generalize x ⟨v, hvS⟩ = b1
    generalize y ⟨v, hvS⟩ = b2
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp <;> decide
  · refine ⟨fun k a a' => if a = a' + k then 1 else 0, fun k b b' => if b = k ∧ b' = k then 1 else 0,
      ?_⟩
    intro x y
    simp only [QOp.cnotOn, f1_forall_ne S v u (by rw [hS, Finset.pair_comm]) hvS huS (Ne.symm huv) x y,
      Fin.sum_univ_two]
    generalize x ⟨u, huS⟩ = a1
    generalize y ⟨u, huS⟩ = a2
    generalize x ⟨v, hvS⟩ = b1
    generalize y ⟨v, hvS⟩ = b2
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp <;> decide

lemma f1_cz_decomp (S : Finset W) (u v : W) (hS : S = {u, v}) (huv : u ≠ v) (huS : u ∈ S)
    (hvS : v ∈ S) (a b : ↥S) (hab : a ≠ b) :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, ∀ x y : ↥S → Fin 2, QOp.czOn a b x y =
      ∑ k, A k (x ⟨u, huS⟩) (y ⟨u, huS⟩) * B k (x ⟨v, hvS⟩) (y ⟨v, hvS⟩) := by
  refine ⟨fun k a1 a2 => if a1 = k ∧ a2 = k then 1 else 0,
    fun k b1 b2 => if b1 = b2 then (if k = 1 ∧ b1 = 1 then -1 else 1) else 0, ?_⟩
  intro x y
  have hext := f1_fun_ext_pair S u v hS huS hvS x y
  rcases f1_other S u v hS huS hvS a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [QOp.czOn, hext, Fin.sum_univ_two]
    generalize x ⟨u, huS⟩ = a1
    generalize y ⟨u, huS⟩ = a2
    generalize x ⟨v, hvS⟩ = b1
    generalize y ⟨v, hvS⟩ = b2
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp
  · simp only [QOp.czOn, hext, Fin.sum_univ_two]
    generalize x ⟨u, huS⟩ = a1
    generalize y ⟨u, huS⟩ = a2
    generalize x ⟨v, hvS⟩ = b1
    generalize y ⟨v, hvS⟩ = b2
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp

lemma f1_meas_decomp (S : Finset W) (u v : W) (hS : S = {u, v}) (huv : u ≠ v) (huS : u ∈ S)
    (hvS : v ∈ S) (w : BinVec ↥S) (σ : ℂ) :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, ∀ x y : ↥S → Fin 2,
      ((1 / 2 : ℂ) • (1 + σ • pauliOp w)) x y =
      ∑ k, A k (x ⟨u, huS⟩) (y ⟨u, huS⟩) * B k (x ⟨v, hvS⟩) (y ⟨v, hvS⟩) := by
  refine ⟨![(1 / 2 : ℂ) • 1, (σ / 2) • pauli1 (w (⟨u, huS⟩, 0)) (w (⟨u, huS⟩, 1))],
    ![1, pauli1 (w (⟨v, hvS⟩, 0)) (w (⟨v, hvS⟩, 1))], ?_⟩
  intro x y
  have hext := f1_fun_ext_pair S u v hS huS hvS x y
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, pauliOp]
  rw [f1_prod_pair S u v hS huv huS hvS]
  simp only [Matrix.one_apply, hext]
  by_cases h1 : x ⟨u, huS⟩ = y ⟨u, huS⟩ <;> by_cases h2 : x ⟨v, hvS⟩ = y ⟨v, hvS⟩ <;>
    simp [h1, h2] <;> ring

end Gates

section Tree2

variable {V : Type} [Fintype V] [DecidableEq V]

lemma f1_pair (G : SimpleGraph V) (L : Finset V) (p : QOp V) (hp : HwLocal G p)
    (hc : p.Crosses L) : ∃ u v, G.Adj u v ∧ p.sites = {u, v} ∧ u ∈ L ∧ v ∉ L := by
  obtain ⟨a, ha, b, hb, haL, hbL⟩ := hc
  have hab : a ≠ b := fun h => hbL (h ▸ haL)
  rcases hp with h1 | ⟨u, v, huv, hS⟩
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    rw [hw, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · have ha' := ha
    have hb' := hb
    rw [hS] at ha' hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    refine ⟨a, b, ?_, ?_, haL, hbL⟩
    · rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> subst h1 <;> subst h2
      · exact absurd rfl hab
      · exact huv
      · exact huv.symm
      · exact absurd rfl hab
    · rw [hS]
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> subst h1 <;> subst h2
      · exact absurd rfl hab
      · rfl
      · exact Finset.pair_comm _ _
      · exact absurd rfl hab

lemma f1_cross_twoQubit (G : SimpleGraph V) (L : Finset V) (p : QOp V) (hp : HwLocal G p)
    (hc : p.Crosses L) : p.IsTwoQubit := by
  obtain ⟨u, v, huv, hS, -, -⟩ := f1_pair G L p hp hc
  unfold QOp.IsTwoQubit
  rw [hS, Finset.card_pair (G.ne_of_adj huv)]

lemma f1_SR_prim2 (G : SimpleGraph V) (L : Finset V) (p : QOp V) (hp : HwLocal G p)
    (hc : p.Crosses L) (hr : p.IsRankTwo) (o : Fin p.nOut) (a : Fin p.nKr) :
    t35_SR L 2 (embedOp p.sites (p.kraus o a)) := by
  obtain ⟨u, v, huv, hS, hu, hv⟩ := f1_pair G L p hp hc
  have hne : u ≠ v := G.ne_of_adj huv
  have huS : u ∈ p.sites := by rw [hS]; simp
  have hvS : v ∈ p.sites := by rw [hS]; simp
  rcases hr with ⟨-, c, t, hct, hK⟩ | ⟨-, c, t, hct, hK⟩ | ⟨-, w, b, hK⟩
  · obtain ⟨z, hz⟩ := hK o a
    obtain ⟨A, B, hAB⟩ := f1_cnot_decomp p.sites u v hS hne huS hvS c t hct
    rw [hz, f1_embed_smul]
    exact t35_SR_smul L z (f1_SR_two L p.sites u v hS hu hv huS hvS _ A B hAB)
  · obtain ⟨z, hz⟩ := hK o a
    obtain ⟨A, B, hAB⟩ := f1_cz_decomp p.sites u v hS hne huS hvS c t hct
    rw [hz, f1_embed_smul]
    exact t35_SR_smul L z (f1_SR_two L p.sites u v hS hu hv huS hvS _ A B hAB)
  · obtain ⟨z, hz⟩ := hK o a
    obtain ⟨A, B, hAB⟩ := f1_meas_decomp p.sites u v hS hne huS hvS w
      (if b o = 1 then (-1 : ℂ) else 1)
    rw [hz, f1_embed_smul]
    exact t35_SR_smul L z (f1_SR_two L p.sites u v hS hu hv huS hvS _ A B hAB)

open Classical in
lemma f1_SR_layer2 (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G))
    (hr : ∀ i, (Lr.prim i).IsTwoQubit → (Lr.prim i).IsRankTwo) (o : Lr.Out) (a : Lr.KIdx) :
    t35_SR L (2 ^ (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) (Lr.op o a) := by
  have h := t35_SR_list L Lr.m (fun i => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) (a i)))
    (fun i => if (Lr.prim i).Crosses L then 2 else 1)
    (fun i => by
      by_cases hc : (Lr.prim i).Crosses L
      · rw [if_pos hc]
        exact f1_SR_prim2 G L (Lr.prim i) (Lr.prim_ok i) hc
          (hr i (f1_cross_twoQubit G L _ (Lr.prim_ok i) hc)) _ _
      · rw [if_neg hc]
        have := t35_SR_prim G L (Lr.prim i) (Lr.prim_ok i) ((Lr.prim i).kraus (o i) (a i))
        rw [if_neg hc] at this
        exact this)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h
  exact h

lemma f1_SR_tree2 (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R), t.AllPrims (fun p => p.IsTwoQubit → p.IsRankTwo) →
      ∀ (β : t.Traj), t35_SR L (2 ^ t.countWith (fun p => p.Crosses L) β) (t.op β)
  | GTree.stop _, _, β => by
    simpa [GTree.op, GTree.countWith] using t35_SR_one L
  | GTree.step Lr next, hall, ⟨o, a, β⟩ => by
    simp only [GTree.AllPrims] at hall
    have h1 := f1_SR_tree2 G L (next o) (hall.2 o) β
    have h2 := f1_SR_layer2 G L Lr hall.1 o a
    have h3 := t35_SR_mul L h1 h2
    simp only [GTree.op, GTree.countWith]
    convert h3 using 1
    rw [pow_add, mul_comm]
  | GTree.coin n p hp next, hall, ⟨i, β⟩ => by
    simp only [GTree.AllPrims] at hall
    simp only [GTree.op, GTree.countWith]
    exact t35_SR_smul L _ (f1_SR_tree2 G L (next i) (hall i) β)

end Tree2

section F1

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma f1_part1_rank2 {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (hr : c.AllPrims (fun p => p.IsTwoQubit → p.IsRankTwo)) (L : Finset V)
    (β : c.FTraj) (hβ : c.K β ≠ 0) :
    chi C.space (dataIn pos L : Set D) ≤ c.cross L β := by
  obtain ⟨z, hz⟩ := t35_K_prop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  have h1 : (cutMatrix (dataIn pos L) (vecOp (c.K β))).rank ≤ 2 ^ c.cross L β := by
    obtain ⟨P, Q, hPQ⟩ := f1_SR_tree2 G L c.tree hr β.2.1
    have hK : c.K β = t35_Phi pos β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w))
        (c.tree.op β.2.1) := rfl
    rw [hK, hPQ, t35_Phi_sum, t35_cut_sum]
    have := t35_rank_sum_le Finset.univ
      (fun i => cutMatrix (dataIn pos L) (vecOp (t35_Phi pos β.2.2
        (fun a => ∏ w, c.ancVec w (β.1 w) (a w)) (t35_tens L (P i) (Q i)))))
      (fun i => by
        rw [t35_cut_Phi_tens pos L β.2.2 (fun w t => c.ancVec w (β.1 w) t)]
        exact Matrix.rank_vecMulVec_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  rw [hz, t35_cut_smul, t35_rank_smul z hz0, t35_rank_proj C hC hI] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

open Classical in
lemma f1_layer_weight (G : SimpleGraph V) {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ)
    (y : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    (Lr : GLayer V (HwLocal G)) :
    ∑ i, w i * ((Finset.univ.filter fun j => (Lr.prim j).Crosses (W i)).card : ℝ) ≤
      (if ∃ j, (Lr.prim j).IsTwoQubit then 1 else 0) * ∑ v, y v := by
  -- per primitive bound
  have hprim : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)), w i ≤
      ∑ v ∈ (Lr.prim j).sites, y v := by
    intro j
    by_cases hex : ∃ i, (Lr.prim j).Crosses (W i)
    · obtain ⟨i0, hi0⟩ := hex
      obtain ⟨u, v, huv, hS, -, -⟩ := f1_pair G (W i0) (Lr.prim j) (Lr.prim_ok j) hi0
      have hsub : Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)) ⊆
          Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        obtain ⟨a, b, hab, hS', ha, hb⟩ := f1_pair G (W i) (Lr.prim j) (Lr.prim_ok j) hi
        have hpair : s(u, v) = s(a, b) := by
          have : ({u, v} : Finset V) = {a, b} := hS.symm.trans hS'
          have hu : u ∈ ({a, b} : Finset V) := this ▸ Finset.mem_insert_self _ _
          have hv : v ∈ ({a, b} : Finset V) := this ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          have hne : u ≠ v := G.ne_of_adj huv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
        rw [hpair]
        classical
        unfold edgeBoundary
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (SimpleGraph.mem_edgeSet G).mpr hab, a, b, rfl, ha, hb⟩
      calc ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)), w i
          ≤ ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
        _ ≤ y u + y v := hfeas u v huv
        _ = ∑ v ∈ (Lr.prim j).sites, y v := by
            rw [hS, Finset.sum_pair (G.ne_of_adj huv)]
    · push Not at hex
      rw [Finset.filter_false_of_mem (fun i _ => hex i), Finset.sum_empty]
      exact Finset.sum_nonneg (fun v _ => hy v)
  have hswap : ∑ i, w i * ((Finset.univ.filter fun j => (Lr.prim j).Crosses (W i)).card : ℝ) =
      ∑ j, ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)), w i := by
    simp only [Finset.sum_filter, Finset.card_filter]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> simp
  rw [hswap]
  by_cases h2 : ∃ j, (Lr.prim j).IsTwoQubit
  · rw [if_pos h2, one_mul]
    calc ∑ j, ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim j).Crosses (W i)), w i
        ≤ ∑ j, ∑ v ∈ (Lr.prim j).sites, y v := Finset.sum_le_sum (fun j _ => hprim j)
      _ = ∑ v ∈ Finset.univ.biUnion (fun j => (Lr.prim j).sites), y v := by
          rw [Finset.sum_biUnion]
          intro i _ j _ hij
          exact Lr.disj i j hij
      _ ≤ ∑ v, y v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => hy v)
  · rw [if_neg h2, zero_mul]
    push Not at h2
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.filter_false_of_mem, Finset.sum_empty]
    intro i _ hc
    exact h2 j (f1_cross_twoQubit G (W i) _ (Lr.prim_ok j) hc)

open Classical in
lemma f1_tree_weight (G : SimpleGraph V) {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ)
    (y : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    {R : Type} : ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      ∑ i, w i * (t.countWith (fun p => p.Crosses (W i)) β : ℝ) ≤
        (t.layersWith QOp.IsTwoQubit β : ℝ) * ∑ v, y v
  | GTree.stop _, β => by simp [GTree.countWith, GTree.layersWith]
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have ih := f1_tree_weight G W w y hw hy hfeas (next o) β
    have hl := f1_layer_weight G W w y hw hy hfeas Lr
    simp only [GTree.countWith, GTree.layersWith]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, add_mul]
    convert add_le_add hl ih using 2
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.countWith, GTree.layersWith]
    exact f1_tree_weight G W w y hw hy hfeas (next i) β

open Classical in
lemma f1_layersWith_le {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}
    (P : QOp X → Prop) : ∀ (t : GTree X ok R) (β : t.Traj), t.layersWith P β ≤ t.layers β
  | GTree.stop _, β => by simp [GTree.layersWith, GTree.layers]
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have ih := f1_layersWith_le P (next o) β
    simp only [GTree.layersWith, GTree.layers]
    have : (if ∃ i, P (Lr.prim i) then 1 else 0) ≤ (if 0 < Lr.m then 1 else 0) := by
      split_ifs with h1 h2
      · exact le_refl _
      · obtain ⟨i, _⟩ := h1
        exact absurd (Fin.pos i) h2
      · exact Nat.zero_le _
      · exact le_refl _
    omega
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.layersWith, GTree.layers]
    exact f1_layersWith_le P (next i) β

end F1


/-! ## Remark 3.6: refinements -/

section R36

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma r36_allPrims_mono {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}
    {P Q : QOp X → Prop} (h : ∀ p, P p → Q p) :
    ∀ (t : GTree X ok R), t.AllPrims P → t.AllPrims Q
  | GTree.stop _, _ => trivial
  | GTree.step Lr next, hall => by
    simp only [GTree.AllPrims] at hall ⊢
    exact ⟨fun i => h _ (hall.1 i), fun o => r36_allPrims_mono h (next o) (hall.2 o)⟩
  | GTree.coin n p hp next, hall => by
    simp only [GTree.AllPrims] at hall ⊢
    exact fun i => r36_allPrims_mono h (next i) (hall i)

open Classical in
lemma r36_SR_layerC (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G))
    (hr : ∀ i, (Lr.prim i).Crosses L → (Lr.prim i).IsRankTwo) (o : Lr.Out) (a : Lr.KIdx) :
    t35_SR L (2 ^ (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card) (Lr.op o a) := by
  have h := t35_SR_list L Lr.m (fun i => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) (a i)))
    (fun i => if (Lr.prim i).Crosses L then 2 else 1)
    (fun i => by
      by_cases hc : (Lr.prim i).Crosses L
      · rw [if_pos hc]
        exact f1_SR_prim2 G L (Lr.prim i) (Lr.prim_ok i) hc (hr i hc) _ _
      · rw [if_neg hc]
        have := t35_SR_prim G L (Lr.prim i) (Lr.prim_ok i) ((Lr.prim i).kraus (o i) (a i))
        rw [if_neg hc] at this
        exact this)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h
  exact h

lemma r36_SR_treeC (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R), t.AllPrims (fun p => p.Crosses L → p.IsRankTwo) →
      ∀ (β : t.Traj), t35_SR L (2 ^ t.countWith (fun p => p.Crosses L) β) (t.op β)
  | GTree.stop _, _, β => by
    simpa [GTree.op, GTree.countWith] using t35_SR_one L
  | GTree.step Lr next, hall, ⟨o, a, β⟩ => by
    simp only [GTree.AllPrims] at hall
    have h1 := r36_SR_treeC G L (next o) (hall.2 o) β
    have h2 := r36_SR_layerC G L Lr hall.1 o a
    have h3 := t35_SR_mul L h1 h2
    simp only [GTree.op, GTree.countWith]
    convert h3 using 1
    rw [pow_add, mul_comm]
  | GTree.coin n p hp next, hall, ⟨i, β⟩ => by
    simp only [GTree.AllPrims] at hall
    simp only [GTree.op, GTree.countWith]
    exact t35_SR_smul L _ (r36_SR_treeC G L (next i) (hall i) β)

/-- From a Schmidt bound `2^e` on every trajectory operator to `χ ≤ e`. -/
lemma r36_chi_le {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (β : c.FTraj) (hβ : c.K β ≠ 0) (e : ℕ) (hSR : t35_SR L (2 ^ e) (c.tree.op β.2.1)) :
    chi C.space (dataIn pos L : Set D) ≤ e := by
  obtain ⟨z, hz⟩ := t35_K_prop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  have h1 : (cutMatrix (dataIn pos L) (vecOp (c.K β))).rank ≤ 2 ^ e := by
    obtain ⟨P, Q, hPQ⟩ := hSR
    have hK : c.K β = t35_Phi pos β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w))
        (c.tree.op β.2.1) := rfl
    rw [hK, hPQ, t35_Phi_sum, t35_cut_sum]
    have := t35_rank_sum_le Finset.univ
      (fun i => cutMatrix (dataIn pos L) (vecOp (t35_Phi pos β.2.2
        (fun a => ∏ w, c.ancVec w (β.1 w) (a w)) (t35_tens L (P i) (Q i)))))
      (fun i => by
        rw [t35_cut_Phi_tens pos L β.2.2 (fun w t => c.ancVec w (β.1 w) t)]
        exact Matrix.rank_vecMulVec_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  rw [hz, t35_cut_smul, t35_rank_smul z hz0, t35_rank_proj C hC hI] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

open Classical in
lemma r36_SR_layerUM (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G))
    (hr : ∀ i, (Lr.prim i).Crosses L → (Lr.prim i).IsUnitary ∨ (Lr.prim i).IsPauliMeas)
    (o : Lr.Out) (a : Lr.KIdx) :
    t35_SR L (2 ^ (2 * (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧
        ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas)).card +
      (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas).card))
      (Lr.op o a) := by
  have h := t35_SR_list L Lr.m (fun i => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) (a i)))
    (fun i => if (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas then 2 else
      if (Lr.prim i).Crosses L ∧ ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas) then 4 else 1)
    (fun i => by
      by_cases hcm : (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas
      · rw [if_pos hcm]
        exact f1_SR_prim2 G L (Lr.prim i) (Lr.prim_ok i) hcm.1
          (Or.inr (Or.inr ⟨f1_cross_twoQubit G L _ (Lr.prim_ok i) hcm.1, hcm.2⟩)) _ _
      · rw [if_neg hcm]
        have hp := t35_SR_prim G L (Lr.prim i) (Lr.prim_ok i) ((Lr.prim i).kraus (o i) (a i))
        by_cases hc : (Lr.prim i).Crosses L
        · have hu : (Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas := by
            rcases hr i hc with h1 | h1
            · exact ⟨h1, fun h2 => hcm ⟨hc, h2⟩⟩
            · exact absurd ⟨hc, h1⟩ hcm
          rw [if_pos ⟨hc, hu⟩]
          rw [if_pos hc] at hp
          exact hp
        · rw [if_neg (fun h' => hc h'.1)]
          rw [if_neg hc] at hp
          exact hp)
  have hprod : ∏ i, (if (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas then 2 else
      if (Lr.prim i).Crosses L ∧ ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas) then 4 else 1) =
      2 ^ (2 * (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧
        ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas)).card +
      (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas).card) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, Finset.filter_filter]
    have hfil : (Finset.univ.filter fun i => ¬ ((Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas) ∧
        ((Lr.prim i).Crosses L ∧ ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas))) =
        Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧
          ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas) := by
      apply Finset.filter_congr
      intro i _
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨fun h' => h.2.2 h'.2, h⟩
    rw [hfil, pow_add, pow_mul]
    norm_num
    ring
  rw [hprod] at h
  exact h


open Classical in
lemma r36_SR_layerUM_gen (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G))
    (hr : ∀ i, (Lr.prim i).Crosses L → (Lr.prim i).IsUnitary ∨ (Lr.prim i).IsPauliMeas)
    (P1 P2 : QOp V → Prop)
    (hP1 : ∀ p, P1 p ↔ p.Crosses L ∧ (p.IsUnitary ∧ ¬ p.IsPauliMeas))
    (hP2 : ∀ p, P2 p ↔ p.Crosses L ∧ p.IsPauliMeas) (o : Lr.Out) (a : Lr.KIdx) :
    t35_SR L (2 ^ (2 * (Finset.univ.filter fun i => P1 (Lr.prim i)).card +
      (Finset.univ.filter fun i => P2 (Lr.prim i)).card)) (Lr.op o a) := by
  have h := r36_SR_layerUM G L Lr hr o a
  have e1 : (Finset.univ.filter fun i => P1 (Lr.prim i)).card =
      (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧
        ((Lr.prim i).IsUnitary ∧ ¬ (Lr.prim i).IsPauliMeas)).card := by
    congr 1
    exact Finset.filter_congr (fun i _ => hP1 _)
  have e2 : (Finset.univ.filter fun i => P2 (Lr.prim i)).card =
      (Finset.univ.filter fun i => (Lr.prim i).Crosses L ∧ (Lr.prim i).IsPauliMeas).card := by
    congr 1
    exact Finset.filter_congr (fun i _ => hP2 _)
  rw [e1, e2]
  exact h

lemma r36_SR_treeUM (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R),
      t.AllPrims (fun p => p.Crosses L → p.IsUnitary ∨ p.IsPauliMeas) →
      ∀ (β : t.Traj), t35_SR L (2 ^ (2 * t.countWith (fun p => p.Crosses L ∧
        (p.IsUnitary ∧ ¬ p.IsPauliMeas)) β + t.countWith (fun p => p.Crosses L ∧ p.IsPauliMeas) β))
        (t.op β)
  | GTree.stop _, _, β => by
    simpa [GTree.op, GTree.countWith] using t35_SR_one L
  | GTree.step Lr next, hall, ⟨o, a, β⟩ => by
    simp only [GTree.AllPrims] at hall
    have h1 := r36_SR_treeUM G L (next o) (hall.2 o) β
    have h2 := r36_SR_layerUM_gen G L Lr hall.1
      (fun p => p.Crosses L ∧ (p.IsUnitary ∧ ¬ p.IsPauliMeas)) (fun p => p.Crosses L ∧ p.IsPauliMeas)
      (fun p => Iff.rfl) (fun p => Iff.rfl) o a
    have h3 := t35_SR_mul L h1 h2
    rw [← pow_add] at h3
    simp only [GTree.op, GTree.countWith]
    convert h3 using 2
    ring
  | GTree.coin n p hp next, hall, ⟨i, β⟩ => by
    simp only [GTree.AllPrims] at hall
    simp only [GTree.op, GTree.countWith]
    exact t35_SR_smul L _ (r36_SR_treeUM G L (next i) (hall i) β)

end R36

section R36count

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

open Classical in
lemma r36_layer_edges (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G)) :
    ∃ E : Finset (Sym2 V), E ⊆ edgeBoundary G L ∧ IsMatching E ∧
      E.card = (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card := by
  set F := Finset.univ.filter fun i => (Lr.prim i).Crosses L
  by_cases hF : F = ∅
  · refine ⟨∅, Finset.empty_subset _, ?_, by rw [hF]; rfl⟩
    intro e he; simp at he
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  have hcr0 : (Lr.prim i0).Crosses L := (Finset.mem_filter.mp hi0).2
  obtain ⟨v0, -, -, -, -, -⟩ := hcr0
  have hpair : ∀ i, (Lr.prim i).Crosses L →
      ∃ u v, G.Adj u v ∧ (Lr.prim i).sites = {u, v} ∧ u ∈ L ∧ v ∉ L :=
    fun i hi => f1_pair G L (Lr.prim i) (Lr.prim_ok i) hi
  let f : Fin Lr.m → Sym2 V := fun i =>
    if h : (Lr.prim i).Crosses L then s((hpair i h).choose, (hpair i h).choose_spec.choose)
    else s(v0, v0)
  have hf : ∀ i (h : (Lr.prim i).Crosses L),
      f i = s((hpair i h).choose, (hpair i h).choose_spec.choose) := fun i h => dif_pos h
  have hfS : ∀ i (h : (Lr.prim i).Crosses L), ∀ x, x ∈ f i → x ∈ (Lr.prim i).sites := by
    intro i h x hx
    obtain ⟨-, hS, -, -⟩ := (hpair i h).choose_spec.choose_spec
    rw [hf i h, Sym2.mem_iff] at hx
    rw [hS]
    rcases hx with rfl | rfl <;> simp
  have hinj : Set.InjOn f F := by
    intro i hi j hj hij
    have hci : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    have hcj : (Lr.prim j).Crosses L := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hd := Lr.disj i j hne
    obtain ⟨-, hSi, -, -⟩ := (hpair i hci).choose_spec.choose_spec
    have hx : (hpair i hci).choose ∈ f i := by rw [hf i hci]; exact Sym2.mem_mk_left _ _
    have h1 := hfS i hci _ hx
    have h2 := hfS j hcj _ (hij ▸ hx)
    exact Finset.disjoint_left.mp hd h1 h2
  refine ⟨F.image f, ?_, ?_, Finset.card_image_of_injOn hinj⟩
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hc : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    obtain ⟨huv, -, hu, hv⟩ := (hpair i hc).choose_spec.choose_spec
    rw [hf i hc]
    exact t35_mem_edgeBoundary G L _ _ huv hu hv
  · intro e he e' he' hne x hx hx'
    rw [Finset.mem_image] at he he'
    obtain ⟨i, hi, rfl⟩ := he
    obtain ⟨j, hj, rfl⟩ := he'
    have hci : (Lr.prim i).Crosses L := (Finset.mem_filter.mp hi).2
    have hcj : (Lr.prim j).Crosses L := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    exact Finset.disjoint_left.mp (Lr.disj i j hij) (hfS i hci x hx) (hfS j hcj x hx')

open Classical in
lemma r36_layer_matching (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G)) :
    (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card ≤ bdryMatching G L := by
  obtain ⟨E, hE, hM, hcard⟩ := r36_layer_edges G L Lr
  rw [← hcard]
  unfold bdryMatching
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE, hM⟩)

open Classical in
lemma r36_cross_le_matching (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      t.countWith (fun p => p.Crosses L) β ≤ t.layers β * bdryMatching G L
  | GTree.stop _, β => by simp [GTree.countWith, GTree.layers]
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    have ih := r36_cross_le_matching G L (next o) β
    simp only [GTree.countWith, GTree.layers]
    have hl := r36_layer_matching G L Lr
    by_cases hm : 0 < Lr.m
    · rw [if_pos hm]
      calc _ ≤ bdryMatching G L + GTree.layers (next o) β * bdryMatching G L := by
            convert Nat.add_le_add hl ih using 2
        _ = _ := by ring
    · rw [if_neg hm]
      have : (Finset.univ.filter fun i => (Lr.prim i).Crosses L) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i
        exact absurd i.2 (by omega)
      calc _ ≤ 0 + GTree.layers (next o) β * bdryMatching G L := by
            convert Nat.add_le_add (le_of_eq (Finset.card_eq_zero.mpr (by convert this))) ih using 2
        _ = _ := by ring
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.countWith, GTree.layers]
    exact r36_cross_le_matching G L (next i) β

open Classical in
lemma r36_cross_le_cnot (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R), t.AllPrims (fun p => p.Crosses L → p.IsCNOT) →
      ∀ (β : t.Traj),
      t.countWith (fun p => p.Crosses L) β ≤ t.layersWith QOp.IsCNOT β * (edgeBoundary G L).card
  | GTree.stop _, _, β => by simp [GTree.countWith, GTree.layersWith]
  | GTree.step Lr next, hall, ⟨o, a, β⟩ => by
    simp only [GTree.AllPrims] at hall
    have ih := r36_cross_le_cnot G L (next o) (hall.2 o) β
    simp only [GTree.countWith, GTree.layersWith]
    have hl := t35_layer_cross_le G L Lr
    by_cases hc : ∃ i, (Lr.prim i).IsCNOT
    · rw [if_pos hc]
      calc _ ≤ (edgeBoundary G L).card + GTree.layersWith QOp.IsCNOT (next o) β *
            (edgeBoundary G L).card := by
            convert Nat.add_le_add hl ih using 2
        _ = _ := by ring
    · rw [if_neg hc]
      push Not at hc
      have : (Finset.univ.filter fun i => (Lr.prim i).Crosses L) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        rw [Finset.mem_filter] at hi
        exact hc i (hall.1 i hi.2)
      calc _ ≤ 0 + GTree.layersWith QOp.IsCNOT (next o) β * (edgeBoundary G L).card := by
            convert Nat.add_le_add (le_of_eq (Finset.card_eq_zero.mpr (by convert this))) ih using 2
        _ = _ := by ring
  | GTree.coin n p hp next, hall, ⟨i, β⟩ => by
    simp only [GTree.AllPrims] at hall
    simp only [GTree.countWith, GTree.layersWith]
    exact r36_cross_le_cnot G L (next i) (hall i) β

end R36count


lemma l33_mem_supportedIn' {D : Type} (S : Submodule (ZMod 2) (BinVec D)) (U : Set D)
    (v : BinVec D) : v ∈ supportedIn S U ↔ v ∈ S ∧ ∀ q, q ∉ U → ∀ i, v (q, i) = 0 := by
  unfold supportedIn
  rw [Submodule.mem_inf]
  rfl

lemma t35_mem_edgeBoundary_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : Finset V) (e : Sym2 V) :
    e ∈ edgeBoundary G L ↔ e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ L ∧ v ∉ L := by
  classical
  unfold edgeBoundary
  rw [Finset.mem_filter]
  simp

/-! ## The Bell-pair code -/

section Bell

def r36_v0 : BinVec (Fin 2) := fun x => if x.2 = 0 then 1 else 0
def r36_v1 : BinVec (Fin 2) := fun x => if x.2 = 1 then 1 else 0

lemma r36_bell_bin : (bellPairCode.bin : Fin 2 → BinVec (Fin 2)) = ![r36_v0, r36_v1] := rfl

lemma r36_bell_comm : bellPairCode.Commuting := by
  intro i j
  have hi : ∀ k : Fin bellPairCode.r, bellPairCode.bin k = r36_v0 ∨ bellPairCode.bin k = r36_v1 := by
    intro k
    have : ∀ k' : Fin 2, (![r36_v0, r36_v1] : Fin 2 → BinVec (Fin 2)) k' = r36_v0 ∨
        (![r36_v0, r36_v1] : Fin 2 → BinVec (Fin 2)) k' = r36_v1 := by
      intro k'; fin_cases k' <;> simp
    exact this k
  rcases hi i with h1 | h1 <;> rcases hi j with h2 | h2 <;> rw [h1, h2] <;>
    simp [symp, Fin.sum_univ_two, r36_v0, r36_v1] <;> decide

lemma r36_bell_indep : bellPairCode.Indep := by
  unfold PauliList.Indep
  show LinearIndependent (ZMod 2) (![r36_v0, r36_v1] : Fin 2 → BinVec (Fin 2))
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst ((0 : Fin 2), (0 : Fin 2))
  have h1 := congrFun hst ((0 : Fin 2), (1 : Fin 2))
  simp [r36_v0, r36_v1] at h0 h1
  exact ⟨h0, h1⟩

lemma r36_bell_mem (v : BinVec (Fin 2)) (hv : v ∈ bellPairCode.space) :
    ∃ a b : ZMod 2, v = a • r36_v0 + b • r36_v1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv
  have hc' : ∑ i : Fin 2, c i • (![r36_v0, r36_v1] : Fin 2 → BinVec (Fin 2)) i = v := hc
  rw [Fin.sum_univ_two] at hc'
  refine ⟨c (show Fin bellPairCode.r from (0 : Fin 2)), c (show Fin bellPairCode.r from (1 : Fin 2)), ?_⟩
  rw [← hc']
  rfl

lemma r36_bell_supp (U : Set (Fin 2)) (q : Fin 2) (hq : q ∉ U) :
    supportedIn bellPairCode.space U = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [l33_mem_supportedIn'] at hv
  obtain ⟨hvS, hvU⟩ := hv
  obtain ⟨a, b, rfl⟩ := r36_bell_mem v hvS
  have h0 := hvU q hq 0
  have h1 := hvU q hq 1
  simp [r36_v0, r36_v1] at h0 h1
  rw [Submodule.mem_bot, h0, h1]
  simp

lemma r36_bell_chi : chi bellPairCode.space ({0} : Set (Fin 2)) = 2 := by
  unfold chi
  rw [PauliList.space, finrank_span_eq_card r36_bell_indep, Fintype.card_fin]
  rw [← PauliList.space, r36_bell_supp ({0} : Set (Fin 2)) 1 (by simp),
    r36_bell_supp (({0} : Set (Fin 2))ᶜ) 0 (by simp), finrank_bot]
  rfl

lemma r36_bell_boundary : (edgeBoundary (⊤ : SimpleGraph (Fin 2)) {0}).card = 1 := by
  have : edgeBoundary (⊤ : SimpleGraph (Fin 2)) {0} = {s(0, 1)} := by
    ext e
    rw [t35_mem_edgeBoundary_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨-, u, v, rfl, hu, hv⟩
      rw [Finset.mem_singleton] at hu hv
      subst hu
      have : v = 1 := by
        fin_cases v
        · exact absurd rfl hv
        · rfl
      rw [this]
    · rintro rfl
      refine ⟨?_, 0, 1, rfl, Finset.mem_singleton_self _, by simp⟩
      rw [SimpleGraph.mem_edgeSet]
      simp
  rw [this, Finset.card_singleton]

end Bell

section BellCircuit

/-- Products of pairwise commuting idempotents are idempotent. -/
lemma r36_list_idem {n : Type} [Fintype n] [DecidableEq n] : ∀ (r : ℕ) (f : Fin r → Matrix n n ℂ),
    (∀ i j, f i * f j = f j * f i) → (∀ i, f i * f i = f i) →
      (List.ofFn f).prod * (List.ofFn f).prod = (List.ofFn f).prod
  | 0, f, _, _ => by simp
  | r + 1, f, hc, hi => by
    rw [List.ofFn_succ, List.prod_cons]
    have hcomm : Commute (f 0) (List.ofFn fun i => f i.succ).prod := by
      apply Commute.list_prod_right
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact hc 0 j.succ
    have ih := r36_list_idem r (fun i => f i.succ) (fun i j => hc _ _) (fun i => hi _)
    calc f 0 * (List.ofFn fun i => f i.succ).prod * (f 0 * (List.ofFn fun i => f i.succ).prod)
        = f 0 * (f 0 * ((List.ofFn fun i => f i.succ).prod *
            (List.ofFn fun i => f i.succ).prod)) := by
          rw [mul_assoc, ← mul_assoc (List.ofFn fun i => f i.succ).prod, ← hcomm.eq]
          simp only [mul_assoc]
      _ = f 0 * (List.ofFn fun i => f i.succ).prod := by rw [ih, ← mul_assoc, hi 0]

lemma r36_check_sq {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (j : Fin C.r) :
    C.check j * C.check j = 1 := by
  simp only [PauliList.check, Matrix.smul_mul, Matrix.mul_smul, smul_smul, l33_pauliOp_sq]
  split_ifs <;> simp

lemma r36_proj_idem {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (s : Fin C.r → ZMod 2) : C.proj s * C.proj s = C.proj s := by
  unfold PauliList.proj
  apply r36_list_idem
  · intro i j
    have hc : Commute (C.check i) (C.check j) := t35_check_comm C hC i j
    have h1 : Commute (C.check i) (1 + (if s j = 1 then (-1 : ℂ) else 1) • C.check j) :=
      (Commute.one_right _).add_right (hc.smul_right _)
    have h2 : Commute (1 + (if s i = 1 then (-1 : ℂ) else 1) • C.check i)
        (1 + (if s j = 1 then (-1 : ℂ) else 1) • C.check j) :=
      (Commute.one_left _).add_left (h1.smul_left _)
    exact ((h2.smul_left _).smul_right _).eq
  · intro i
    have hsq := r36_check_sq C i
    have hσ : (if s i = 1 then (-1 : ℂ) else 1) * (if s i = 1 then (-1 : ℂ) else 1) = 1 := by
      split_ifs <;> norm_num
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hsq, hσ, one_smul]
    rw [show (1 : Matrix _ _ ℂ) + (if s i = 1 then (-1 : ℂ) else 1) • C.check i +
        ((if s i = 1 then (-1 : ℂ) else 1) • C.check i + 1) =
        (2 : ℂ) • (1 + (if s i = 1 then (-1 : ℂ) else 1) • C.check i) by
      rw [two_smul]; abel]
    rw [smul_smul]
    norm_num

lemma r36_sum_cons {M : Type} [AddCommMonoid M] (r : ℕ) (f : (Fin (r + 1) → ZMod 2) → M) :
    ∑ e, f e = ∑ e0 : ZMod 2, ∑ e' : Fin r → ZMod 2, f (Fin.cons e0 e') := by
  rw [← (Fin.consEquiv (fun _ => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma r36_sum_list {n : Type} [Fintype n] [DecidableEq n] :
    ∀ (r : ℕ) (g : Fin r → ZMod 2 → Matrix n n ℂ),
      ∑ s : Fin r → ZMod 2, (List.ofFn fun j => g j (s j)).prod =
        (List.ofFn fun j => ∑ b : ZMod 2, g j b).prod
  | 0, g => by simp
  | r + 1, g => by
    rw [r36_sum_cons, List.ofFn_succ, List.prod_cons, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum]
    congr 1
    exact r36_sum_list r (fun j => g j.succ)

lemma r36_proj_sum {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) :
    ∑ s : Fin C.r → ZMod 2, C.proj s = 1 := by
  unfold PauliList.proj
  rw [r36_sum_list C.r (fun j b => (1 / 2 : ℂ) • (1 + (if b = 1 then (-1 : ℂ) else 1) • C.check j))]
  have : ∀ j : Fin C.r, ∑ b : ZMod 2, (1 / 2 : ℂ) • (1 + (if b = 1 then (-1 : ℂ) else 1) • C.check j)
      = 1 := by
    intro j
    rw [show (∑ b : ZMod 2, (1 / 2 : ℂ) • (1 + (if b = 1 then (-1 : ℂ) else 1) • C.check j)) =
      (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • C.check j) +
      (1 / 2 : ℂ) • (1 + (if (1 : ZMod 2) = 1 then (-1 : ℂ) else 1) • C.check j) from
      Fin.sum_univ_two _]
    have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
    rw [if_neg h10, if_pos rfl, ← smul_add]
    rw [show (1 : Matrix _ _ ℂ) + (1 : ℂ) • C.check j + (1 + (-1 : ℂ) • C.check j) = (2 : ℂ) • 1 by
      rw [one_smul, neg_one_smul, two_smul]; abel]
    rw [smul_smul]; norm_num
  simp only [this]
  clear this
  induction C.r with
  | zero => simp
  | succ r ih => rw [List.ofFn_succ, List.prod_cons, one_mul]; exact ih

end BellCircuit

section BellCirc2

def r36_eS : (↥(Finset.univ : Finset (Fin 2)) → Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun α q := α ⟨q, Finset.mem_univ q⟩
  invFun x := restrictCfg (Finset.univ : Finset (Fin 2)) x
  left_inv α := by funext ⟨q, hq⟩; rfl
  right_inv x := by funext q; rfl

/-- Transport of an operator on `Fin 2` qubits to the register `↥univ`. -/
def r36_T (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    Matrix (↥(Finset.univ : Finset (Fin 2)) → Fin 2) (↥(Finset.univ : Finset (Fin 2)) → Fin 2) ℂ :=
  fun α β => M (r36_eS α) (r36_eS β)

lemma r36_T_mul (M N : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    r36_T (M * N) = r36_T M * r36_T N := by
  ext α β
  simp only [r36_T, Matrix.mul_apply]
  exact (Equiv.sum_comp r36_eS (fun x => M (r36_eS α) x * N x (r36_eS β))).symm

lemma r36_T_one : r36_T 1 = 1 := by
  ext α β
  simp only [r36_T, Matrix.one_apply, r36_eS.injective.eq_iff]

lemma r36_T_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    r36_T (∑ i ∈ s, M i) = ∑ i ∈ s, r36_T (M i) := by
  ext α β
  simp [r36_T, Matrix.sum_apply]

lemma r36_T_conj (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) : (r36_T M)ᴴ = r36_T Mᴴ := by
  ext α β
  simp [r36_T, Matrix.conjTranspose_apply]

def r36_e4 : Fin (2 ^ 2) ≃ (Fin bellPairCode.r → ZMod 2) := finFunctionFinEquiv.symm

noncomputable def r36_p : QOp (Fin 2) where
  sites := Finset.univ
  nOut := 2 ^ 2
  nKr := 1
  kraus o _ := r36_T (bellPairCode.proj (r36_e4 o))
  tp := by
    simp only [Fin.sum_univ_one, r36_T_conj, ← r36_T_mul,
      t35_proj_herm bellPairCode r36_bell_comm, r36_proj_idem bellPairCode r36_bell_comm]
    rw [← r36_T_sum, ← r36_T_one]
    congr 1
    rw [Equiv.sum_comp r36_e4 (fun s => bellPairCode.proj s)]
    exact r36_proj_sum bellPairCode

lemma r36_p_local : HwLocal (⊤ : SimpleGraph (Fin 2)) r36_p := by
  right
  refine ⟨0, 1, by simp, ?_⟩
  ext q
  fin_cases q <;> simp [r36_p]

noncomputable def r36_layer : GLayer (Fin 2) (HwLocal (⊤ : SimpleGraph (Fin 2))) where
  m := 1
  prim := fun _ => r36_p
  prim_ok := fun _ => r36_p_local
  disj := fun i j hij => absurd (Subsingleton.elim i j) hij

def r36_i0 : Fin r36_layer.m := ⟨0, Nat.zero_lt_one⟩

noncomputable def r36_circ : HwCircuit (⊤ : SimpleGraph (Fin 2)) (Function.Embedding.refl (Fin 2))
    (Fin bellPairCode.r → ZMod 2) where
  ancK := fun _ => 1
  ancVec := fun _ _ _ => 1
  anc_norm := fun w => absurd rfl (w.2 w.1)
  tree := GTree.step r36_layer (fun o => GTree.stop (r36_e4 (o r36_i0)))

instance r36_anc_empty : IsEmpty (Anc (Function.Embedding.refl (Fin 2))) :=
  ⟨fun w => w.2 w.1 rfl⟩

lemma r36_fullCfg (x : Fin 2 → Fin 2) (a : Anc (Function.Embedding.refl (Fin 2)) → Fin 2) :
    fullCfg (Function.Embedding.refl (Fin 2)) x a = x := by
  funext w
  simp only [fullCfg]
  rw [dif_pos ⟨w, rfl⟩]
  congr 1
  have h := (⟨w, rfl⟩ : ∃ q, (Function.Embedding.refl (Fin 2)) q = w).choose_spec
  exact h

lemma r36_embed (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    embedOp (Finset.univ : Finset (Fin 2)) (r36_T M) = M := by
  ext x y
  simp only [embedOp, r36_T]
  rw [if_pos (fun w hw => absurd (Finset.mem_univ w) hw)]
  rfl

lemma r36_ofFn_one {M : Type} [Monoid M] (n : ℕ) (hn : n = 1) (f : Fin n → M) (i : Fin n) :
    (List.ofFn f).prod = f i := by
  subst hn
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  exact (Subsingleton.elim i 0).symm

lemma r36_K (β : r36_circ.FTraj) :
    r36_circ.K β = bellPairCode.proj (r36_circ.report β) := by
  obtain ⟨b1, ⟨o, k, u⟩, b2⟩ := β
  ext x y
  simp only [HwCircuit.K, HwCircuit.report, r36_circ, GTree.op, GTree.report, r36_fullCfg]
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Matrix.one_mul, GLayer.op]
  rw [r36_ofFn_one r36_layer.m rfl _ r36_i0]
  show embedOp (Finset.univ : Finset (Fin 2)) (r36_T (bellPairCode.proj (r36_e4 (o r36_i0)))) x y = _
  rw [r36_embed]

end BellCirc2

section BellCirc3

lemma r36_report (b1 : (w : Anc (Function.Embedding.refl (Fin 2))) → Fin (r36_circ.ancK w))
    (o : r36_layer.Out) (k : r36_layer.KIdx) (u : (GTree.stop (r36_e4 (o r36_i0)) :
      GTree (Fin 2) (HwLocal (⊤ : SimpleGraph (Fin 2))) (Fin bellPairCode.r → ZMod 2)).Traj)
    (b2 : Anc (Function.Embedding.refl (Fin 2)) → Fin 2) :
    r36_circ.report (b1, ⟨o, k, u⟩, b2) = r36_e4 (o r36_i0) := rfl

lemma r36_inj (β β' : r36_circ.FTraj) (h : r36_circ.report β = r36_circ.report β') : β = β' := by
  obtain ⟨b1, ⟨o, k, u⟩, b2⟩ := β
  obtain ⟨b1', ⟨o', k', u'⟩, b2'⟩ := β'
  rw [r36_report, r36_report] at h
  have ho : o = o' := by
    funext i
    have hi : i = r36_i0 := by
      apply Fin.ext
      have : (i : ℕ) < 1 := i.2
      show (i : ℕ) = 0
      omega
    subst hi
    exact r36_e4.injective h
  subst ho
  have hk : k = k' := by
    funext i
    apply Fin.ext
    have h1 : ((k i : ℕ)) < 1 := (k i).2
    have h2 : ((k' i : ℕ)) < 1 := (k' i).2
    omega
  subst hk
  have hb1 : b1 = b1' := funext fun w => isEmptyElim w
  have hb2 : b2 = b2' := funext fun w => isEmptyElim w
  subst hb1 hb2
  cases u
  cases u'
  rfl

noncomputable def r36_beta (s : Fin bellPairCode.r → ZMod 2) : r36_circ.FTraj :=
  (fun w => isEmptyElim w, ⟨fun _ => r36_e4.symm s, fun _ => ⟨0, Nat.zero_lt_one⟩, ()⟩,
    fun w => isEmptyElim w)

lemma r36_beta_report (s : Fin bellPairCode.r → ZMod 2) : r36_circ.report (r36_beta s) = s := by
  show r36_e4 (r36_e4.symm s) = s
  exact r36_e4.apply_symm_apply s

lemma r36_exact : r36_circ.IsExact bellPairCode := by
  intro s ρ
  refine (Finset.sum_eq_single_of_mem (r36_beta s) ?_ ?_).trans ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r36_beta_report s⟩
  · intro β hβ hne
    exact absurd (r36_inj β (r36_beta s)
      ((Finset.mem_filter.mp hβ).2.trans (r36_beta_report s).symm)) hne
  · rw [r36_K, r36_beta_report, t35_proj_herm bellPairCode r36_bell_comm]

lemma r36_proj_ne (s : Fin bellPairCode.r → ZMod 2) : bellPairCode.proj s ≠ 0 := by
  intro h
  have hr := t35_rank_proj bellPairCode r36_bell_comm r36_bell_indep s ∅
  rw [h] at hr
  have : cutMatrix (∅ : Finset (Fin 2)) (vecOp (0 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) = 0 := by
    ext p q; simp [cutMatrix, vecOp]
  rw [this, Matrix.rank_zero] at hr
  exact absurd hr.symm (by positivity)

lemma r36_layers (β : r36_circ.FTraj) : r36_circ.tree.layers β.2.1 = 1 := by
  obtain ⟨b1, ⟨o, k, u⟩, b2⟩ := β
  show (if 0 < r36_layer.m then 1 else 0) + GTree.layers _ u = 1
  rw [if_pos (show 0 < r36_layer.m from Nat.zero_lt_one)]
  rfl

lemma r36_depth : r36_circ.depth = 1 := by
  classical
  unfold HwCircuit.depth
  apply le_antisymm
  · apply Finset.sup_le
    intro β _
    rw [r36_layers]
  · have hmem : r36_beta 0 ∈ Finset.univ.filter (fun β : r36_circ.FTraj => r36_circ.K β ≠ 0) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [r36_K]
      exact r36_proj_ne _
    calc 1 = r36_circ.tree.layers (r36_beta 0).2.1 := (r36_layers _).symm
      _ ≤ _ := Finset.le_sup (f := fun β : r36_circ.FTraj => r36_circ.tree.layers β.2.1) hmem

lemma r36_twoQubit : r36_circ.AllPrims QOp.IsTwoQubit := by
  show (r36_circ.tree).AllPrims QOp.IsTwoQubit
  refine ⟨fun i => ?_, fun o => trivial⟩
  show (Finset.univ : Finset (Fin 2)).card = 2
  rfl

end BellCirc3

/-- Remark 3.6 (arXiv:2609.39705v2, p. 17, eqs. (3.9)-(3.11)), primitive-dependent refinements of
Theorem 3.5 for an exact circuit and a region `L` (`b_L = |∂L|`, `ν_L` the largest matching of
boundary edges):
1. if every crossing operation is a CNOT, every nonzero trajectory has `g_L^{CNOT}(β) ≥ χ` and,
   for `b_L > 0`, the worst-case number of layers containing CNOTs is at least `χ/b_L`;
2. the same crossing count holds when every crossing operation is a CNOT, a CZ or an individual
   projective two-qubit Pauli measurement;
3. if every crossing operation is a unitary or an individual Pauli measurement,
   `χ ≤ 2 g_L^{unitary}(β) + g_L^{Pauli}(β)` (an operation that is a Pauli measurement is counted
   in the second term);
4. `g_L(β) ≤ depth(C) ν_L`, and for `ν_L > 0`, `depth(C) ≥ χ/(2ν_L)`;
5. sharpness: for two data qubits joined by one hardware edge and `S = ⟨XX, ZZ⟩`, `χ = 2`,
   `b_L = 1`, and some exact circuit of depth one exists (a joint Bell-basis Lüders
   measurement), so the factor `1/2` cannot be improved. -/
theorem solution :
    (∀ {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
      (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (_hC : C.Commuting) (_hI : C.Indep)
      (c : HwCircuit G pos (Fin C.r → ZMod 2)) (_hex : c.IsExact C) (L : Finset V),
      (c.AllPrims (fun p => p.Crosses L → p.IsCNOT) →
          (∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ c.cross L β) ∧
          (0 < (edgeBoundary G L).card →
            (chi C.space (dataIn pos L : Set D) : ℝ) / (edgeBoundary G L).card ≤
              c.worstLayersWith QOp.IsCNOT)) ∧
      (c.AllPrims (fun p => p.Crosses L → p.IsRankTwo) →
          ∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ c.cross L β) ∧
      (c.AllPrims (fun p => p.Crosses L → p.IsUnitary ∨ p.IsPauliMeas) →
          ∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤
            2 * c.crossWith L (fun p => p.IsUnitary ∧ ¬ p.IsPauliMeas) β +
              c.crossWith L QOp.IsPauliMeas β) ∧
      (∀ β, c.K β ≠ 0 → c.cross L β ≤ c.depth * bdryMatching G L) ∧
      (0 < bdryMatching G L →
        (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * bdryMatching G L) ≤ c.depth)) ∧
    (chi bellPairCode.space ({0} : Set (Fin 2)) = 2 ∧
      (edgeBoundary (⊤ : SimpleGraph (Fin 2)) {0}).card = 1 ∧
      ∃ c : HwCircuit (⊤ : SimpleGraph (Fin 2)) (Function.Embedding.refl (Fin 2))
          (Fin bellPairCode.r → ZMod 2),
        c.IsExact bellPairCode ∧ c.depth = 1 ∧ c.AllPrims QOp.IsTwoQubit)
:= by
  refine ⟨?_, r36_bell_chi, r36_bell_boundary, r36_circ, r36_exact, r36_depth, r36_twoQubit⟩
  intro V D _ _ _ _ G pos C hC hI c hex L
  obtain ⟨β0, hβ0⟩ := t35_exists_nonzero C hC hI c hex
  refine ⟨fun hcn => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    have hr : c.tree.AllPrims (fun p => p.Crosses L → p.IsRankTwo) :=
      r36_allPrims_mono (fun p h hc => Or.inl (h hc)) c.tree hcn
    exact r36_chi_le C hC hI c hex L β hβ _ (r36_SR_treeC G L c.tree hr β.2.1)
  · intro hb
    have hr : c.tree.AllPrims (fun p => p.Crosses L → p.IsRankTwo) :=
      r36_allPrims_mono (fun p h hc => Or.inl (h hc)) c.tree hcn
    have h1 := r36_chi_le C hC hI c hex L β0 hβ0 _ (r36_SR_treeC G L c.tree hr β0.2.1)
    have h2 := r36_cross_le_cnot G L c.tree hcn β0.2.1
    have h3 : c.tree.layersWith QOp.IsCNOT β0.2.1 ≤ c.worstLayersWith QOp.IsCNOT := by
      classical
      unfold HwCircuit.worstLayersWith
      exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layersWith QOp.IsCNOT β.2.1)
        (by simp [hβ0])
    have hbR : (0 : ℝ) < (edgeBoundary G L).card := by exact_mod_cast hb
    rw [div_le_iff₀ hbR]
    have : chi C.space (dataIn pos L : Set D) ≤
        c.worstLayersWith QOp.IsCNOT * (edgeBoundary G L).card :=
      h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
    exact_mod_cast this
  · intro hr β hβ
    exact r36_chi_le C hC hI c hex L β hβ _ (r36_SR_treeC G L c.tree hr β.2.1)
  · intro hr β hβ
    exact r36_chi_le C hC hI c hex L β hβ _ (r36_SR_treeUM G L c.tree hr β.2.1)
  · intro β hβ
    exact (r36_cross_le_matching G L c.tree β.2.1).trans
      (Nat.mul_le_mul_right _ (t35_layers_le_depth c β hβ))
  · intro hν
    have h1 := t35_part1 C hC hI c hex L β0 hβ0
    have h2 := (r36_cross_le_matching G L c.tree β0.2.1).trans
      (Nat.mul_le_mul_right _ (t35_layers_le_depth c β0 hβ0))
    have hνR : (0 : ℝ) < 2 * (bdryMatching G L : ℝ) := by
      have : (0 : ℝ) < bdryMatching G L := by exact_mod_cast hν
      linarith
    rw [div_le_iff₀ hνR]
    have : chi C.space (dataIn pos L : Set D) ≤ 2 * (c.depth * bdryMatching G L) := by
      have : c.cross L β0 ≤ c.depth * bdryMatching G L := h2
      omega
    have : (chi C.space (dataIn pos L : Set D) : ℝ) ≤ 2 * ((c.depth : ℝ) * bdryMatching G L) := by
      exact_mod_cast this
    linarith
