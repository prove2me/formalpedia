-- Prove2me | solution 1 for QCatCVQC.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:27:06.558832+00:00
-- url     : https://prove2.me/submissions/cc901395-6605-4acc-8702-0293142198a3

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs
import Theorems.hex_df.hex_82.Thm_QCatCVQC_corollary_3

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC

set_option linter.unusedSectionVars false

namespace Lemma10Aux

/-- Entrywise complex conjugate of a vector. -/
def cv {ι : Type*} (v : ι → ℂ) : ι → ℂ := fun i => star (v i)

lemma isReal_add {ι : Type*} {A B : Matrix ι ι ℂ} (hA : IsRealMat A) (hB : IsRealMat B) :
    IsRealMat (A + B) := fun i j => by simp [hA i j, hB i j]

lemma isReal_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} (hA : IsRealMat A)
    (hB : IsRealMat B) : IsRealMat (A * B) := fun i j => by
  simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hA _ _, hB _ _]

lemma isReal_one {ι : Type*} [DecidableEq ι] : IsRealMat (1 : Matrix ι ι ℂ) := fun i j => by
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma isReal_on1 {m : ℕ} (i : Fin m) {M : Matrix Bool Bool ℂ} (hM : IsRealMat M) :
    IsRealMat (on1 i M) := fun y y' => by
  unfold on1
  simp only [Matrix.of_apply]
  split_ifs
  · exact hM _ _
  · simp

lemma isReal_proj_ket (b : Bool) : IsRealMat (proj (ket b)) := fun a a' => by
  simp only [proj, ket, Matrix.vecMulVec_apply, Pi.star_apply]
  split_ifs <;> simp

lemma isReal_matX : IsRealMat matX := fun a b => by
  simp only [matX]; split_ifs <;> simp

lemma isReal_matZ : IsRealMat matZ := fun a b => by
  simp only [matZ]
  by_cases h : a = b
  · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ h]

lemma isReal_matH : IsRealMat matH := fun a b => by
  simp only [matH]
  split_ifs
  · rw [Complex.div_im]; simp
  · rw [Complex.div_im]; simp

lemma isReal_ctrl {m : ℕ} (c t : Fin m) {M : Matrix Bool Bool ℂ} (hM : IsRealMat M) :
    IsRealMat (ctrl c t M) := by
  unfold ctrl
  exact isReal_add (isReal_on1 c (isReal_proj_ket false))
    (isReal_mul (isReal_on1 c (isReal_proj_ket true)) (isReal_on1 t hM))

lemma isReal_compiled {w m : ℕ} (h : w + 1 ≤ m) (gs : List (CGate w)) :
    ∀ g ∈ compileC gs, IsRealMat (g.mat h) := by
  intro g hg
  unfold compileC at hg
  rw [List.mem_flatMap] at hg
  obtain ⟨g', _, hg'⟩ := hg
  cases g' with
  | H i =>
    simp only [List.mem_singleton] at hg'; subst hg'
    exact isReal_on1 _ isReal_matH
  | T i =>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl
    · exact isReal_ctrl _ _ isReal_matZ
    · exact isReal_ctrl _ _ isReal_matH
  | X i =>
    simp only [List.mem_singleton] at hg'; subst hg'
    exact isReal_on1 _ isReal_matX
  | Z i =>
    simp only [List.mem_singleton] at hg'; subst hg'
    exact isReal_on1 _ isReal_matZ
  | CNOT c t =>
    simp only [List.mem_singleton] at hg'; subst hg'
    exact isReal_ctrl _ _ isReal_matX

lemma isReal_foldl {m : ℕ} {α : Type} (F : α → Matrix (Bits m) (Bits m) ℂ) (l : List α)
    (hF : ∀ g ∈ l, IsRealMat (F g)) (U : Matrix (Bits m) (Bits m) ℂ) (hU : IsRealMat U) :
    IsRealMat (l.foldl (fun U g => F g * U) U) := by
  induction l generalizing U with
  | nil => exact hU
  | cons g l ih =>
    simp only [List.foldl_cons]
    exact ih (fun g' hg' => hF g' (List.mem_cons_of_mem _ hg')) _
      (isReal_mul (hF g (List.mem_cons_self ..)) hU)

lemma isReal_rcirc {w : ℕ} (gs : List (CGate w)) :
    IsRealMat (rcircMat (le_refl (w + 1)) (compileC gs)) :=
  isReal_foldl _ _ (isReal_compiled _ gs) _ isReal_one

lemma real_mulVec_cv {ι : Type*} [Fintype ι] {U : Matrix ι ι ℂ} (hU : IsRealMat U)
    (v : ι → ℂ) : U *ᵥ cv v = cv (U *ᵥ v) := by
  funext i
  simp only [cv, Matrix.mulVec, dotProduct, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ => ?_
  have : star (U i j) = U i j := by
    apply Complex.ext <;> simp [hU i j]
  rw [this]

lemma cv_cv {ι : Type*} (v : ι → ℂ) : cv (cv v) = v := by
  funext i; simp [cv]

lemma cv_withAnc {w : ℕ} (α : Bits w → ℂ) (a : Bool → ℂ) :
    cv (withAnc α a) = withAnc (cv α) (cv a) := by
  funext y; simp [cv, withAnc]

lemma sqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

lemma sqrt2_mul : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [sq, sqrt2_mul]

lemma star_sqrt2 : star ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

lemma cv_minusY : cv minusY = plusY := by
  funext b
  cases b <;> simp [cv, minusY, plusY, star_sqrt2]

lemma cv_padZeros (n k : ℕ) (ψ : Bits n → ℂ) : cv (padZeros n k ψ) = padZeros n k (cv ψ) := by
  funext y; simp only [cv, padZeros]; split_ifs <;> simp

lemma withAnc_add {w : ℕ} (α β : Bits w → ℂ) (a : Bool → ℂ) :
    withAnc (α + β) a = withAnc α a + withAnc β a := by
  funext y; simp [withAnc, add_mul]

lemma withAnc_snoc {w : ℕ} (α : Bits w → ℂ) (a : Bool → ℂ) (x : Bits w) (b : Bool) :
    withAnc α a (Fin.snoc x b) = α x * a b := by
  simp [withAnc, Fin.snoc_castSucc, Fin.snoc_last]

lemma sum_bits_succ {m : ℕ} (f : Bits (m + 1) → ℝ) :
    ∑ y, f y = ∑ x : Bits m, ∑ b : Bool, f (Fin.snoc x b) := by
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma on1_proj_true {m : ℕ} (i : Fin m) :
    on1 i (proj (ket true)) = Matrix.diagonal (fun y : Bits m => if y i = true then (1 : ℂ) else 0) := by
  ext y y'
  simp only [on1, proj, ket, Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply,
    Pi.star_apply]
  by_cases hyy : y = y'
  · subst hyy; split_ifs <;> simp_all
  · rw [if_neg hyy]
    split_ifs with h1 h2 h3
    · exfalso
      apply hyy
      funext k
      by_cases hk : k = i
      · subst hk; rw [h2, h3]
      · exact h1 k hk
    · simp
    · simp
    · simp
    · rfl

/-- `⟨v|A†B A|v⟩`-type identity: `star u ⬝ (Aᴴ x) = star (A u) ⬝ x`. -/
lemma star_dot_conjTranspose {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) (u : β → ℂ)
    (x : α → ℂ) : star u ⬝ᵥ (Aᴴ *ᵥ x) = star (A *ᵥ u) ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_conjTranspose, star_star]

/-- The witness embedding `|ψ⟩ ↦ |ψ⟩|0^k⟩` of `E_V`. -/
def Jm (n k : ℕ) : Matrix (Bits (n + k)) (Bits n) ℂ := Matrix.of fun y v =>
  if ∀ u : Fin (n + k), (∀ t : Fin n, u.val = t.val → y u = v t) ∧ (n ≤ u.val → y u = false)
  then 1 else 0

lemma Jm_mulVec (n k : ℕ) (φ : Bits n → ℂ) : Jm n k *ᵥ φ = padZeros n k φ := by
  funext y
  simp only [Matrix.mulVec, dotProduct, Jm, Matrix.of_apply, ite_mul, one_mul, zero_mul, padZeros]
  by_cases hy : ∀ u : Fin (n + k), n ≤ u.val → y u = false
  · rw [if_pos hy]
    rw [Finset.sum_eq_single (fun t => y (Fin.castLE (Nat.le_add_right n k) t))]
    · rw [if_pos]
      intro u
      refine ⟨fun t ht => ?_, hy u⟩
      congr 1
      exact Fin.ext ht
    · intro v _ hv
      rw [if_neg]
      intro hc
      apply hv
      funext t
      have := (hc (Fin.castLE (Nat.le_add_right n k) t)).1 t rfl
      exact this.symm
    · simp
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [if_neg]
    intro hc
    exact hy fun u hu => (hc u).2 hu

lemma re_star_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → Prop) [DecidablePred c]
    (W : ι → ℂ) :
    (star W ⬝ᵥ (Matrix.diagonal (fun y => if c y then (1 : ℂ) else 0) *ᵥ W)).re =
      ∑ y, if c y then Complex.normSq (W y) else 0 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [one_mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  · simp

/-- `expect (E_V) φ` as the acceptance weight of `V |φ, 0^k⟩`. -/
lemma expect_EV (n k : ℕ) (gs : List (CGate (n + k))) (h0 : 0 < n + k) (φ : Bits n → ℂ) :
    expect (EV n k gs h0) φ = ∑ y : Bits (n + k), if y ⟨0, h0⟩ = true then
      Complex.normSq ((circMat (le_refl _) gs *ᵥ padZeros n k φ) y) else 0 := by
  change (star φ ⬝ᵥ (((Jm n k)ᴴ * (circMat (le_refl _) gs)ᴴ * on1 ⟨0, h0⟩ (proj (ket true)) *
    circMat (le_refl _) gs * Jm n k) *ᵥ φ)).re = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, star_dot_conjTranspose, Jm_mulVec, star_dot_conjTranspose,
    on1_proj_true, re_star_diag]

lemma expect_conjEntry {ι : Type*} [Fintype ι] (E : Matrix ι ι ℂ) (φ : ι → ℂ) :
    expect (conjEntry E) φ = expect E (cv φ) := by
  unfold expect conjEntry cv
  rw [← Complex.conj_re]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, map_sum, map_mul, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.star_def]

lemma re_star_dot_self {ι : Type*} [Fintype ι] (φ : ι → ℂ) :
    (star φ ⬝ᵥ φ).re = ∑ t, Complex.normSq (φ t) := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

lemma star_dot_self_eq {ι : Type*} [Fintype ι] (φ : ι → ℂ) :
    star φ ⬝ᵥ φ = (((star φ ⬝ᵥ φ).re : ℝ) : ℂ) := by
  rw [re_star_dot_self]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]

lemma normSq_parallelogram (a c : ℂ) :
    Complex.normSq (a + c) + Complex.normSq (c - a) =
      2 * (Complex.normSq a + Complex.normSq c) := by
  rw [Complex.normSq_add, Complex.normSq_sub]
  have : (c * (starRingEnd ℂ) a).re = (a * (starRingEnd ℂ) c).re := by
    rw [← Complex.conj_re]; simp [mul_comm]
  rw [this]; ring

lemma normSq_div_sqrt2 (z : ℂ) :
    Complex.normSq (z / ((Real.sqrt 2 : ℝ) : ℂ)) = Complex.normSq z / 2 := by
  rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

lemma normSq_pm (a c : ℂ) :
    ∑ b : Bool, Complex.normSq (a * minusY b + c * plusY b) =
      Complex.normSq a + Complex.normSq c := by
  rw [Fintype.sum_bool]
  simp only [minusY, plusY, if_true, Bool.false_eq_true, if_false]
  have h1 : a * (-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) + c * (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ))
      = (Complex.I * (c - a)) / ((Real.sqrt 2 : ℝ) : ℂ) := by ring
  have h2 : a * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) + c * (1 / ((Real.sqrt 2 : ℝ) : ℂ))
      = (a + c) / ((Real.sqrt 2 : ℝ) : ℂ) := by ring
  rw [h1, h2, normSq_div_sqrt2, normSq_div_sqrt2, Complex.normSq_mul, Complex.normSq_I, one_mul]
  have := normSq_parallelogram a c
  linarith

lemma normSq_pair (x y : ℂ) :
    Complex.normSq ((x + Complex.I * y) / ((Real.sqrt 2 : ℝ) : ℂ)) +
      Complex.normSq (star ((x - Complex.I * y) / ((Real.sqrt 2 : ℝ) : ℂ))) =
      Complex.normSq x + Complex.normSq y := by
  rw [Complex.star_def, Complex.normSq_conj, normSq_div_sqrt2, normSq_div_sqrt2]
  have := normSq_parallelogram x (Complex.I * y)
  have h3 : Complex.normSq (Complex.I * y - x) = Complex.normSq (x - Complex.I * y) := by
    rw [← Complex.normSq_neg]; congr 1; ring
  rw [h3, Complex.normSq_mul, Complex.normSq_I, one_mul] at this
  linarith

lemma expect_smul_real {ι : Type*} [Fintype ι] (E : Matrix ι ι ℂ) (r : ℝ) (φ : ι → ℂ) :
    expect E (((r : ℝ) : ℂ) • φ) = r * r * expect E φ := by
  unfold expect
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

lemma expect_bound {ι : Type*} [Fintype ι] (E : Matrix ι ι ℂ) (s : ℝ)
    (hs : ∀ ψ : ι → ℂ, IsUnitVec ψ → expect E ψ ≤ s) (φ : ι → ℂ) :
    expect E φ ≤ s * (star φ ⬝ᵥ φ).re := by
  set c := (star φ ⬝ᵥ φ).re with hc
  have hc0 : 0 ≤ c := by rw [hc, re_star_dot_self]; exact Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _
  rcases hc0.lt_or_eq with hpos | hzero
  · set r : ℝ := (Real.sqrt c)⁻¹ with hr
    have hrr : r * r * c = 1 := by
      rw [hr, ← mul_inv, Real.mul_self_sqrt hc0, inv_mul_cancel₀ hpos.ne']
    have hunit : IsUnitVec (((r : ℝ) : ℂ) • φ) := by
      unfold IsUnitVec
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal, star_dot_self_eq, ← hc, ← mul_assoc, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, hrr, Complex.ofReal_one]
    have h := hs _ hunit
    rw [expect_smul_real] at h
    have hr2 : 0 < r * r := by
      have : 0 < r := by rw [hr]; exact inv_pos.mpr (Real.sqrt_pos.mpr hpos)
      positivity
    have : expect E φ = c * (r * r * expect E φ) := by
      rw [← mul_assoc, mul_comm c, hrr, one_mul]
    rw [this, mul_comm s]
    exact mul_le_mul_of_nonneg_left h hc0
  · have hφ : φ = 0 := by
      have h0 : ∑ t, Complex.normSq (φ t) = 0 := by rw [← re_star_dot_self]; exact hzero.symm
      funext t
      have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => Complex.normSq_nonneg (φ t)).mp h0 t
        (Finset.mem_univ _)
      exact Complex.normSq_eq_zero.mp this
    rw [← hzero, mul_zero, hφ]
    simp [expect]

end Lemma10Aux

open Lemma10Aux in
/-- **Lemma 10 (General-witness acceptance decomposition)** (arXiv:2602.09282v2, p. 73, PDF 76). Let
`|χ⟩ = |χ₀⟩|0⟩_anc + |χ₁⟩|1⟩_anc`, `‖χ₀‖² + ‖χ₁‖² = 1`, be any state of the witness and encoding-ancilla
registers, and `|φ_∓⟩ = (|χ₀⟩ ± i|χ₁⟩)/√2` (unnormalized). Then
`P_{\tilde V}(χ) = ⟨φ₋|E_V|φ₋⟩ + ⟨φ₊|E_V^*|φ₊⟩`, `E_V^*` the entrywise complex conjugate. In particular,
if `P_V(ψ) ≤ s` for every normalized witness `|ψ⟩` (as on a NO instance), then `P_{\tilde V}(χ) ≤ s`. -/
theorem solution (n k : ℕ) (gs : List (CGate (n + k))) (hgs : ∀ g ∈ gs, g.Valid) (h0 : 0 < n + k)
    (χ₀ χ₁ : Bits n → ℂ) (hχ : (star χ₀ ⬝ᵥ χ₀).re + (star χ₁ ⬝ᵥ χ₁).re = 1) :
    let χ : Bits n × Bool → ℂ := fun p => if p.2 then χ₁ p.1 else χ₀ p.1
    let φm : Bits n → ℂ := fun t => (χ₀ t + Complex.I * χ₁ t) / (Real.sqrt 2 : ℂ)
    let φp : Bits n → ℂ := fun t => (χ₀ t - Complex.I * χ₁ t) / (Real.sqrt 2 : ℂ)
    PVtilde n k gs h0 χ = expect (EV n k gs h0) φm + expect (conjEntry (EV n k gs h0)) φp ∧
    ∀ s : ℝ, (∀ ψ : Bits n → ℂ, IsUnitVec ψ → PV n k gs h0 ψ ≤ s) → PVtilde n k gs h0 χ ≤ s := by
  intro χ φm φp
  set V := circMat (le_refl (n + k)) gs with hV
  set U := rcircMat (le_refl (n + k + 1)) (compileC gs) with hU
  -- the input vector in the `±Y` basis of the encoding ancilla
  have hv : (fun y : Bits (n + k + 1) =>
      padZeros n k (fun t => χ (t, y (Fin.last _))) (fun t => y (Fin.castSucc t))) =
      withAnc (padZeros n k φm) minusY + withAnc (padZeros n k φp) plusY := by
    funext y
    simp only [Pi.add_apply, withAnc, padZeros, χ, φm, φp, minusY, plusY]
    split_ifs with h hb
    · field_simp
      rw [sqrt2_sq]
      ring_nf
      rw [Complex.I_sq]
      ring
    · field_simp
      rw [sqrt2_sq]
      ring
    all_goals simp
  -- the action of the compiled circuit
  have hUv : U *ᵥ (withAnc (padZeros n k φm) minusY + withAnc (padZeros n k φp) plusY) =
      withAnc (V *ᵥ padZeros n k φm) minusY +
        withAnc (cv (V *ᵥ padZeros n k (cv φp))) plusY := by
    have hp : withAnc (padZeros n k φp) plusY = cv (withAnc (padZeros n k (cv φp)) minusY) := by
      rw [cv_withAnc, cv_padZeros, cv_cv, cv_minusY]
    rw [Matrix.mulVec_add, hp, real_mulVec_cv (isReal_rcirc gs), hU,
      corollary_3 n k gs hgs, corollary_3 n k gs hgs, cv_withAnc, cv_minusY]
  -- the acceptance weight in terms of the two branches
  have hmain : PVtilde n k gs h0 χ =
      expect (EV n k gs h0) φm + expect (EV n k gs h0) (cv φp) := by
    have h0' : (⟨0, Nat.lt_succ_of_lt h0⟩ : Fin (n + k + 1)) = Fin.castSucc ⟨0, h0⟩ := rfl
    change (star _ ⬝ᵥ ((Uᴴ * on1 (⟨0, Nat.lt_succ_of_lt h0⟩ : Fin (n + k + 1)) (proj (ket true)) *
      U) *ᵥ _)).re = _
    rw [hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, star_dot_conjTranspose, hUv,
      on1_proj_true, re_star_diag, sum_bits_succ, expect_EV, expect_EV, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [h0', Fin.snoc_castSucc, Pi.add_apply, withAnc_snoc]
    split_ifs with hx
    · rw [normSq_pm]
      congr 1
      simp only [cv, Complex.star_def, Complex.normSq_conj]
      rfl
    · simp
  refine ⟨by rw [hmain, expect_conjEntry], ?_⟩
  intro s hs
  rw [hmain]
  have hb : ∀ φ : Bits n → ℂ, expect (EV n k gs h0) φ ≤ s * (star φ ⬝ᵥ φ).re :=
    expect_bound _ s hs
  have hnorm : (star φm ⬝ᵥ φm).re + (star (cv φp) ⬝ᵥ cv φp).re = 1 := by
    rw [re_star_dot_self, re_star_dot_self, ← Finset.sum_add_distrib, ← hχ, re_star_dot_self,
      re_star_dot_self, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact normSq_pair (χ₀ t) (χ₁ t)
  calc expect (EV n k gs h0) φm + expect (EV n k gs h0) (cv φp)
      ≤ s * (star φm ⬝ᵥ φm).re + s * (star (cv φp) ⬝ᵥ cv φp).re := add_le_add (hb _) (hb _)
    _ = s := by rw [← mul_add, hnorm, mul_one]
