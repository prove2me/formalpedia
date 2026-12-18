-- Prove2me | solution 1 for DepolGaussianAux.lemma_II_2_eta_zero
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:56:25.72353+00:00
-- url     : https://prove2.me/submissions/0225a95d-682e-49a9-b441-67411f0c933e

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Theorems.hex_60.hex_0b.Thm_DepolGaussian_lemma_II_1

set_option autoImplicit false

open scoped ComplexConjugate ComplexOrder

open DepolGaussian

namespace W64L22

open Matrix

/-! ### Single-site operators -/

lemma sum_site {M : ℕ} (x : Fin M → Fin 2) (i : Fin M) (F : (Fin M → Fin 2) → ℂ) :
    ∑ z, (if ∀ j, j ≠ i → x j = z j then F z else 0) = ∑ c : Fin 2, F (Function.update x i c) := by
  rw [← Finset.sum_filter]
  have hfil : Finset.univ.filter (fun z : Fin M → Fin 2 => ∀ j, j ≠ i → x j = z j) =
      Finset.univ.image (fun c : Fin 2 => Function.update x i c) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨z i, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact h j hj
    · rintro ⟨c, rfl⟩ j hj
      rw [Function.update_of_ne hj]
  rw [hfil, Finset.sum_image]
  intro c _ c' _ h
  have := congrFun h i
  simpa using this

lemma siteOp_add (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin M) :
    siteOp M (A + B) i = siteOp M A i + siteOp M B i := by
  ext x y; simp only [siteOp, Matrix.add_apply, add_mul]

lemma siteOp_smul (M : ℕ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin M) :
    siteOp M (c • A) i = c • siteOp M A i := by
  ext x y; simp only [siteOp, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma siteOp_conjTranspose (M : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin M) :
    (siteOp M A i)ᴴ = siteOp M Aᴴ i := by
  ext x y
  simp only [siteOp, conjTranspose_apply, star_mul']
  have h : (∀ j, j ≠ i → y j = x j) ↔ (∀ j, j ≠ i → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp only [h]
  split_ifs <;> simp

lemma siteOp_mul_same (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin M) :
    siteOp M A i * siteOp M B i = siteOp M (A * B) i := by
  ext x y
  simp only [mul_apply, siteOp]
  have h1 : ∀ z : Fin M → Fin 2, A (x i) (z i) * (if ∀ j, j ≠ i → x j = z j then 1 else 0) *
      (B (z i) (y i) * if ∀ j, j ≠ i → z j = y j then 1 else 0) =
      if ∀ j, j ≠ i → x j = z j then A (x i) (z i) * B (z i) (y i) *
        (if ∀ j, j ≠ i → z j = y j then 1 else 0) else 0 := by
    intro z; split_ifs <;> ring
  simp_rw [h1]
  rw [sum_site x i (fun z => A (x i) (z i) * B (z i) (y i) *
    (if ∀ j, j ≠ i → z j = y j then 1 else 0))]
  have h2 : ∀ c : Fin 2, (∀ j, j ≠ i → Function.update x i c j = y j) ↔
      (∀ j, j ≠ i → x j = y j) := by
    intro c
    constructor
    · intro h j hj; have := h j hj; rwa [Function.update_of_ne hj] at this
    · intro h j hj; rw [Function.update_of_ne hj]; exact h j hj
  simp only [Function.update_self, h2]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  split_ifs <;> ring

lemma siteOp_mul_ne_apply (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (i i' : Fin M) (hii : i ≠ i')
    (x y : Fin M → Fin 2) :
    (siteOp M A i * siteOp M B i') x y =
      A (x i) (y i) * B (x i') (y i') * (if ∀ j, j ≠ i → j ≠ i' → x j = y j then 1 else 0) := by
  rw [mul_apply, Finset.sum_eq_single (Function.update x i (y i))]
  · simp only [siteOp, Function.update_self, Function.update_of_ne hii.symm]
    have h1 : ∀ j, j ≠ i → x j = Function.update x i (y i) j := by
      intro j hj; rw [Function.update_of_ne hj]
    rw [if_pos h1]
    by_cases h : ∀ j, j ≠ i → j ≠ i' → x j = y j
    · have h2 : ∀ j, j ≠ i' → Function.update x i (y i) j = y j := by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]; exact h j hji hj
      rw [if_pos h2, if_pos h]; ring
    · have h2 : ¬ ∀ j, j ≠ i' → Function.update x i (y i) j = y j := by
        intro h2; apply h; intro j hj hj'
        have := h2 j hj'; rwa [Function.update_of_ne hj] at this
      rw [if_neg h2, if_neg h]; ring
  · intro z _ hz
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ i → x j = z j
    · by_cases h2 : ∀ j, j ≠ i' → z j = y j
      · exfalso; apply hz; funext j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact h2 _ hii
        · rw [Function.update_of_ne hji]; exact (h1 j hji).symm
      · rw [if_neg h2]; ring
    · rw [if_neg h1]; ring
  · simp

lemma siteOp_comm_ne (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (i i' : Fin M) (hii : i ≠ i') :
    siteOp M A i * siteOp M B i' = siteOp M B i' * siteOp M A i := by
  ext x y
  rw [siteOp_mul_ne_apply M A B i i' hii, siteOp_mul_ne_apply M B A i' i (Ne.symm hii)]
  have h : (∀ j, j ≠ i → j ≠ i' → x j = y j) ↔ (∀ j, j ≠ i' → j ≠ i → x j = y j) :=
    ⟨fun h j h1 h2 => h j h2 h1, fun h j h1 h2 => h j h2 h1⟩
  simp only [h]
  ring

/-! ### Ladder operators -/

/-- `σ₊ = |0⟩⟨1|`. -/
def sp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
/-- `σ₋ = |1⟩⟨0|`. -/
def sm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- `∑ᵢ A⁽ⁱ⁾`. -/
def S (M : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
  ∑ i, siteOp M A i

/-- `J₊`. -/
def Jp (M : ℕ) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ := S M sp
/-- `J₋`. -/
def Jm (M : ℕ) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ := S M sm
/-- `J_z`. -/
noncomputable def Jz (M : ℕ) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ := (1 / 2 : ℂ) • S M pauliZ

lemma S_add (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) : S M (A + B) = S M A + S M B := by
  simp only [S, siteOp_add, Finset.sum_add_distrib]

lemma S_smul (M : ℕ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : S M (c • A) = c • S M A := by
  simp only [S, siteOp_smul, Finset.smul_sum]

lemma S_sub (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) : S M (A - B) = S M A - S M B := by
  rw [sub_eq_add_neg, S_add, show -B = (-1 : ℂ) • B by simp, S_smul]; simp [sub_eq_add_neg]

lemma pauliX_eq : pauliX = sp + sm := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, sp, sm]

lemma pauliY_eq : pauliY = (-Complex.I) • sp + Complex.I • sm := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY, sp, sm]

lemma pauliZ_eq : pauliZ = sp * sm - sm * sp := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, sp, sm, mul_apply, Fin.sum_univ_two]

lemma comm_Jp_Jm (M : ℕ) : Jp M * Jm M - Jm M * Jp M = S M pauliZ := by
  have h : ∀ i : Fin M, ∑ i', siteOp M sp i * siteOp M sm i' - ∑ i', siteOp M sm i' * siteOp M sp i =
      siteOp M (sp * sm) i - siteOp M (sm * sp) i := by
    intro i
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [siteOp_mul_same, siteOp_mul_same]
    · intro i' _ hi'
      rw [siteOp_comm_ne M sp sm i i' (Ne.symm hi'), sub_self]
    · simp
  calc Jp M * Jm M - Jm M * Jp M
      = ∑ i, (∑ i', siteOp M sp i * siteOp M sm i' - ∑ i', siteOp M sm i' * siteOp M sp i) := by
        simp only [Jp, Jm, S, Finset.sum_mul_sum]
        rw [Finset.sum_comm (f := fun i i' => siteOp M sm i * siteOp M sp i'),
          ← Finset.sum_sub_distrib]
    _ = ∑ i, (siteOp M (sp * sm) i - siteOp M (sm * sp) i) :=
        Finset.sum_congr rfl (fun i _ => h i)
    _ = S M pauliZ := by rw [pauliZ_eq, S_sub, S, S, Finset.sum_sub_distrib]

lemma casimir_ladder (M : ℕ) : casimir M = Jm M * Jp M + Jz M + Jz M * Jz M := by
  have hX : S M pauliX = Jp M + Jm M := by rw [pauliX_eq, S_add]; rfl
  have hY : S M pauliY = Complex.I • (Jm M - Jp M) := by
    rw [pauliY_eq, S_add, S_smul, S_smul]
    show (-Complex.I) • Jp M + Complex.I • Jm M = Complex.I • (Jm M - Jp M)
    rw [smul_sub, neg_smul]; abel
  have hc := comm_Jp_Jm M
  have hts : ∀ σ, totalSpin M σ = (1 / 2 : ℂ) • S M σ := fun σ => rfl
  have hsq : ∀ D : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ,
      ((1 / 2 : ℂ) • (Complex.I • D)) * ((1 / 2 : ℂ) • (Complex.I • D)) = (-(1 / 4) : ℂ) • (D * D) := by
    intro D
    rw [smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  unfold casimir Jz
  rw [hts, hts, hts, hX, hY, hsq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, smul_add, smul_sub, smul_smul]
  rw [← hc]
  simp only [smul_sub]
  module

lemma casimir_ladder' (M : ℕ) : casimir M = Jp M * Jm M - Jz M + Jz M * Jz M := by
  have hc := comm_Jp_Jm M
  rw [casimir_ladder]
  unfold Jz
  rw [← hc]
  module

lemma siteOp_pauliZ (M : ℕ) (i : Fin M) :
    siteOp M pauliZ i = diagonal (fun x => if x i = 0 then 1 else -1) := by
  ext x y
  simp only [siteOp, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true, implies_true, mul_one]
    rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h, pauliZ]
  · rw [if_neg hxy]
    by_cases hi : x i = y i
    · have hn : ¬ ∀ j, j ≠ i → x j = y j := fun h =>
        hxy (funext fun j => if hj : j = i then hj ▸ hi else h j hj)
      simp [hn]
    · have h0 : pauliZ (x i) (y i) = 0 := by
        rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;>
          rcases Fin.exists_fin_two.mp ⟨y i, rfl⟩ with h' | h' <;>
          simp_all [pauliZ]
      simp [h0]

lemma Jz_eq (M : ℕ) : Jz M = diagonal (fun x => ((M : ℂ) - 2 * (weight x : ℂ)) / 2) := by
  unfold Jz S
  simp_rw [siteOp_pauliZ]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, diagonal_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun i => x i = 0)
    have hw : (Finset.univ.filter (fun i => ¬ x i = 0)).card = weight x := by
      unfold weight; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]
    rw [Finset.card_univ, Fintype.card_fin] at hc
    rw [hw] at hc ⊢
    have hc' : ((Finset.univ.filter (fun i => x i = 0)).card : ℂ) = (M : ℂ) - weight x := by
      have h3 : ((Finset.univ.filter (fun i => x i = 0)).card : ℂ) + (weight x : ℂ) = (M : ℂ) := by
        exact_mod_cast hc
      linear_combination h3
    simp only [nsmul_eq_mul, mul_one, hc']
    ring
  · simp [hxy]

lemma sp_conjTranspose : spᴴ = sm := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sp, sm]

lemma Jp_conjTranspose (M : ℕ) : (Jp M)ᴴ = Jm M := by
  unfold Jp Jm S
  rw [conjTranspose_sum]
  simp_rw [siteOp_conjTranspose, sp_conjTranspose]

lemma Jm_conjTranspose (M : ℕ) : (Jm M)ᴴ = Jp M := by
  rw [← Jp_conjTranspose, conjTranspose_conjTranspose]


/-! ### Copied from the accepted proof of Lemma II.1 -/

lemma card_weight (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Fin 2 => weight x = k)).card = n.choose k := by
  let e : (Fin n → Fin 2) ≃ Finset (Fin n) :=
    { toFun := fun x => Finset.univ.filter (fun i => x i = 1)
      invFun := fun s i => if i ∈ s then 1 else 0
      left_inv := fun x => by
        funext i
        rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]
      right_inv := fun s => by ext i; simp }
  have : (Finset.univ.filter (fun x : Fin n → Fin 2 => weight x = k)).map e.toEmbedding =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hs; exact ⟨e.symm s, by simp [weight, e, hs], by simp⟩
  rw [← Finset.card_map, this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]


/-- The transposition operator `|x⟩ ↦ |x ∘ (i i')⟩`. -/
def swapOp (M : ℕ) (i i' : Fin M) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
  fun x y => if y = x ∘ Equiv.swap i i' then 1 else 0

lemma swapOp_comm (M : ℕ) (i i' : Fin M) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    swapOp M i i' * tpow B M = tpow B M * swapOp M i i' := by
  ext x y
  simp only [mul_apply, swapOp, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (x ∘ Equiv.swap i i')]
  have h : ∀ z : Fin M → Fin 2, (y = z ∘ Equiv.swap i i') ↔ z = y ∘ Equiv.swap i i' := by
    intro z
    constructor
    · rintro rfl; funext j; simp
    · rintro rfl; funext j; simp
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ (y ∘ Equiv.swap i i')]
  simp only [Finset.mem_univ, if_true, tpow, Function.comp]
  rw [← Equiv.prod_comp (Equiv.swap i i') (fun j => B (x j) (y (Equiv.swap i i' j)))]
  simp [Equiv.swap_apply_self]

/-- `Σ_α σ_α(a,b) σ_α(c,d) = 2 δ_{ad} δ_{bc} − δ_{ab} δ_{cd}`. -/
lemma pauli_sum (a b c d : Fin 2) :
    pauliX a b * pauliX c d + pauliY a b * pauliY c d + pauliZ a b * pauliZ c d =
      2 * (if a = d ∧ b = c then 1 else 0) - (if a = b ∧ c = d then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauliX, pauliY, pauliZ] <;> norm_num

lemma siteOp_mul_ne (M : ℕ) (σ : Matrix (Fin 2) (Fin 2) ℂ) (i i' : Fin M) (hii : i ≠ i')
    (x y : Fin M → Fin 2) :
    (siteOp M σ i * siteOp M σ i') x y =
      σ (x i) (y i) * σ (x i') (y i') * (if ∀ j, j ≠ i → j ≠ i' → x j = y j then 1 else 0) := by
  rw [mul_apply, Finset.sum_eq_single (Function.update x i (y i))]
  · simp only [siteOp, Function.update_self, Function.update_of_ne hii.symm]
    have h1 : ∀ j, j ≠ i → x j = Function.update x i (y i) j := by
      intro j hj; rw [Function.update_of_ne hj]
    rw [if_pos h1]
    by_cases h : ∀ j, j ≠ i → j ≠ i' → x j = y j
    · have h2 : ∀ j, j ≠ i' → Function.update x i (y i) j = y j := by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]; exact h j hji hj
      rw [if_pos h2, if_pos h]; ring
    · have h2 : ¬ ∀ j, j ≠ i' → Function.update x i (y i) j = y j := by
        intro h2; apply h; intro j hj hj'
        have := h2 j hj'; rwa [Function.update_of_ne hj] at this
      rw [if_neg h2, if_neg h]; ring
  · intro z _ hz
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ i → x j = z j
    · by_cases h2 : ∀ j, j ≠ i' → z j = y j
      · exfalso; apply hz; funext j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact h2 _ hii
        · rw [Function.update_of_ne hji]; exact (h1 j hji).symm
      · rw [if_neg h2]; ring
    · rw [if_neg h1]; ring
  · simp

lemma pauli_sq (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ = pauliX ∨ σ = pauliY ∨ σ = pauliZ) :
    σ * σ = 1 := by
  rcases hσ with rfl | rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliX, pauliY, pauliZ, mul_apply, Fin.sum_univ_two]

lemma siteOp_mul_self (M : ℕ) (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ * σ = 1) (i : Fin M) :
    siteOp M σ i * siteOp M σ i = 1 := by
  ext x y
  rw [mul_apply, Finset.sum_eq_add (Function.update x i 0) (Function.update x i 1)]
  · simp only [siteOp, Function.update_self]
    have hx : ∀ c : Fin 2, ∀ j, j ≠ i → x j = Function.update x i c j := by
      intro c j hj; rw [Function.update_of_ne hj]
    rw [if_pos (hx 0), if_pos (hx 1)]
    have hy : ∀ c : Fin 2, (∀ j, j ≠ i → Function.update x i c j = y j) ↔
        (∀ j, j ≠ i → x j = y j) := by
      intro c
      constructor
      · intro h j hj; have := h j hj; rwa [Function.update_of_ne hj] at this
      · intro h j hj; rw [Function.update_of_ne hj]; exact h j hj
    simp only [hy]
    have hσ' := congrFun (congrFun hσ (x i)) (y i)
    rw [mul_apply, Fin.sum_univ_two] at hσ'
    rw [one_apply]
    by_cases h : ∀ j, j ≠ i → x j = y j
    · rw [if_pos h]
      by_cases hxy : x = y
      · subst hxy; rw [if_pos rfl]; rw [one_apply_eq] at hσ'; linear_combination hσ'
      · rw [if_neg hxy]
        have hi : x i ≠ y i := by
          intro hi; apply hxy; funext j; by_cases hj : j = i
          · subst hj; exact hi
          · exact h j hj
        rw [one_apply_ne hi] at hσ'; linear_combination hσ'
    · rw [if_neg h]
      have hxy : x ≠ y := by rintro rfl; exact h (fun j _ => rfl)
      rw [if_neg hxy]; ring
  · simp [Function.update_eq_iff]
  · intro z _ hz
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ i → x j = z j
    · exfalso
      rcases Fin.exists_fin_two.mp ⟨z i, rfl⟩ with hz0 | hz1
      · apply hz.1; funext j; by_cases hj : j = i
        · subst hj; simp [hz0]
        · rw [Function.update_of_ne hj]; exact (h1 j hj).symm
      · apply hz.2; funext j; by_cases hj : j = i
        · subst hj; simp [hz1]
        · rw [Function.update_of_ne hj]; exact (h1 j hj).symm
    · rw [if_neg h1]; ring
  · simp
  · simp

lemma pair_ne (M : ℕ) (i i' : Fin M) (hii : i ≠ i') :
    siteOp M pauliX i * siteOp M pauliX i' + siteOp M pauliY i * siteOp M pauliY i' +
      siteOp M pauliZ i * siteOp M pauliZ i' = (2 : ℂ) • swapOp M i i' - 1 := by
  ext x y
  simp only [Matrix.add_apply, siteOp_mul_ne M _ i i' hii, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, swapOp, one_apply]
  have hp := pauli_sum (x i) (y i) (x i') (y i')
  by_cases hoff : ∀ j, j ≠ i → j ≠ i' → x j = y j
  · simp only [if_pos hoff, mul_one]
    rw [show pauliX (x i) (y i) * pauliX (x i') (y i') + pauliY (x i) (y i) * pauliY (x i') (y i') +
      pauliZ (x i) (y i) * pauliZ (x i') (y i') = _ from hp]
    have e1 : (y = x ∘ Equiv.swap i i') ↔ (x i = y i' ∧ y i = x i') := by
      constructor
      · rintro rfl; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rintro ⟨h1, h2⟩; funext j
        by_cases hj : j = i
        · subst hj; simp [h2]
        · by_cases hj' : j = i'
          · subst hj'; simp [h1]
          · simp [Equiv.swap_apply_of_ne_of_ne hj hj', hoff j hj hj']
    have e2 : (x = y) ↔ (x i = y i ∧ x i' = y i') := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; funext j
        by_cases hj : j = i
        · subst hj; exact h1
        · by_cases hj' : j = i'
          · subst hj'; exact h2
          · exact hoff j hj hj'
    simp only [e1, e2]
  · simp only [if_neg hoff, mul_zero]
    have e1 : ¬ (y = x ∘ Equiv.swap i i') := by
      rintro rfl; apply hoff; intro j hj hj'; simp [Equiv.swap_apply_of_ne_of_ne hj hj']
    have e2 : ¬ (x = y) := by rintro rfl; exact hoff (fun j _ _ => rfl)
    simp only [if_neg e1, if_neg e2]; ring

lemma pair_comm (M : ℕ) (i i' : Fin M) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteOp M pauliX i * siteOp M pauliX i' + siteOp M pauliY i * siteOp M pauliY i' +
      siteOp M pauliZ i * siteOp M pauliZ i') * tpow B M =
    tpow B M * (siteOp M pauliX i * siteOp M pauliX i' + siteOp M pauliY i * siteOp M pauliY i' +
      siteOp M pauliZ i * siteOp M pauliZ i') := by
  by_cases hii : i = i'
  · subst hii
    rw [siteOp_mul_self M _ (pauli_sq _ (Or.inl rfl)), siteOp_mul_self M _ (pauli_sq _ (Or.inr (Or.inl rfl))),
      siteOp_mul_self M _ (pauli_sq _ (Or.inr (Or.inr rfl)))]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  · rw [pair_ne M i i' hii, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      swapOp_comm, Matrix.one_mul, Matrix.mul_one]

lemma casimir_eq (M : ℕ) : casimir M = (1 / 4 : ℂ) • ∑ i', ∑ i,
    (siteOp M pauliX i * siteOp M pauliX i' + siteOp M pauliY i * siteOp M pauliY i' +
      siteOp M pauliZ i * siteOp M pauliZ i') := by
  simp only [casimir, totalSpin, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, smul_smul]
  norm_num

lemma casimir_comm (M : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    casimir M * tpow B M = tpow B M * casimir M := by
  rw [casimir_eq, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i' _
  exact pair_comm M i' i B


lemma tpow_mul (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tpow (A * B) M = tpow A M * tpow B M := by
  ext x y
  simp only [tpow, mul_apply]
  rw [Fintype.prod_sum (fun i c => A (x i) c * B c (y i))]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.prod_mul_distrib]

lemma tpow_one (M : ℕ) : tpow (1 : Matrix (Fin 2) (Fin 2) ℂ) M = 1 := by
  ext x y
  simp only [tpow, one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)



/-! ### Weight spaces -/

/-- The Hilbert space of `M` qubits. -/
abbrev V (M : ℕ) := EuclideanSpace ℂ (Fin M → Fin 2)

lemma toE_apply {M : ℕ} (A : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ) (v : V M)
    (x : Fin M → Fin 2) : (Matrix.toEuclideanLin A v) x = ∑ y, A x y * v y := rfl

/-- The weight-`w` subspace `span{|x⟩ : |x| = w}`. -/
def Hw (M w : ℕ) : Submodule ℂ (V M) where
  carrier := {v | ∀ x, weight x ≠ w → v x = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  zero_mem' := by intro x _; simp
  smul_mem' := by
    intro c v hv x hx
    simp [hv x hx]

lemma mem_Hw {M w : ℕ} (v : V M) : v ∈ Hw M w ↔ ∀ x, weight x ≠ w → v x = 0 := Iff.rfl

/-- Coordinates on `Hw`. -/
noncomputable def HwEquiv (M w : ℕ) :
    Hw M w ≃ₗ[ℂ] ({x : Fin M → Fin 2 // weight x = w} → ℂ) where
  toFun v := fun x => (v : V M) x.1
  invFun f := ⟨WithLp.toLp 2 (fun x => if h : weight x = w then f ⟨x, h⟩ else 0), by
    intro x hx; simp [hx]⟩
  map_add' := by intro a b; funext x; simp
  map_smul' := by intro c a; funext x; simp
  left_inv := by
    intro v
    apply Subtype.ext
    apply PiLp.ext
    intro x
    by_cases h : weight x = w
    · simp [h]
    · simp only [h, dite_false]
      exact (v.2 x h).symm
  right_inv := by
    intro f; funext x; simp [x.2]

lemma finrank_Hw (M w : ℕ) : Module.finrank ℂ (Hw M w) = M.choose w := by
  rw [(HwEquiv M w).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype,
    card_weight]

lemma weight_raise {M : ℕ} (i : Fin M) (x y : Fin M → Fin 2) (hx : x i = 1) (hy : y i = 0)
    (h : ∀ j, j ≠ i → x j = y j) : weight x = weight y + 1 := by
  unfold weight
  have e : Finset.univ.filter (fun j => x j = 1) =
      insert i (Finset.univ.filter (fun j => y j = 1)) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hx]
    · simp [hj, h j hj]
  rw [e, Finset.card_insert_of_notMem (by simp [hy])]

lemma Jm_entry {M : ℕ} {x y : Fin M → Fin 2} (h : Jm M x y ≠ 0) : weight x = weight y + 1 := by
  unfold Jm S at h
  rw [Matrix.sum_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [siteOp] at hi
  by_cases hc : ∀ j, j ≠ i → x j = y j
  · rw [if_pos hc, mul_one] at hi
    have hx : x i = 1 ∧ y i = 0 := by
      rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h1 | h1 <;>
        rcases Fin.exists_fin_two.mp ⟨y i, rfl⟩ with h2 | h2 <;>
        simp_all [sm]
    exact weight_raise i x y hx.1 hx.2 hc
  · rw [if_neg hc, mul_zero] at hi; exact absurd rfl hi

lemma Jp_apply_eq {M : ℕ} (x y : Fin M → Fin 2) : Jp M x y = star (Jm M y x) := by
  rw [← Jm_conjTranspose]; rfl

lemma Jp_entry {M : ℕ} {x y : Fin M → Fin 2} (h : Jp M x y ≠ 0) : weight y = weight x + 1 := by
  rw [Jp_apply_eq] at h
  exact Jm_entry (fun h' => h (by rw [h', star_zero]))

lemma Jm_mem {M u : ℕ} {v : V M} (hv : v ∈ Hw M u) :
    Matrix.toEuclideanLin (Jm M) v ∈ Hw M (u + 1) := by
  intro x hx
  rw [toE_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hJ : Jm M x y = 0
  · simp [hJ]
  · have h1 := Jm_entry hJ
    have hy : weight y ≠ u := by omega
    simp [hv y hy]

lemma Jp_mem {M u : ℕ} {v : V M} (hv : v ∈ Hw M u) :
    Matrix.toEuclideanLin (Jp M) v ∈ Hw M (u - 1) := by
  intro x hx
  rw [toE_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hJ : Jp M x y = 0
  · simp [hJ]
  · have h1 := Jp_entry hJ
    have hy : weight y ≠ u := by omega
    simp [hv y hy]

lemma Jp_zero {M : ℕ} {v : V M} (hv : v ∈ Hw M 0) : Matrix.toEuclideanLin (Jp M) v = 0 := by
  apply PiLp.ext
  intro x
  rw [toE_apply]
  simp only [PiLp.zero_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hJ : Jp M x y = 0
  · simp [hJ]
  · have h1 := Jp_entry hJ
    have hy : weight y ≠ 0 := by omega
    simp [hv y hy]

lemma Jz_act {M u : ℕ} {v : V M} (hv : v ∈ Hw M u) :
    Matrix.toEuclideanLin (Jz M) v = ((((M : ℂ) - 2 * (u : ℂ)) / 2)) • v := by
  apply PiLp.ext
  intro x
  rw [toE_apply, Jz_eq]
  simp only [diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    PiLp.smul_apply, smul_eq_mul]
  by_cases h : weight x = u
  · rw [h]
  · rw [hv x h]; ring


/-! ### Eigenspaces of the Casimir -/

lemma toE_mul {n : Type} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    Matrix.toEuclideanLin (X * Y) = (Matrix.toEuclideanLin X).comp (Matrix.toEuclideanLin Y) := by
  ext v
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

lemma toE_mul_apply {M : ℕ} (X Y : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ) (v : V M) :
    Matrix.toEuclideanLin (X * Y) v = Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y v) := by
  rw [toE_mul]; rfl

/-- The eigenspace `ker(J² − c)`. -/
noncomputable def Ec (M : ℕ) (c : ℂ) : Submodule ℂ (V M) :=
  LinearMap.ker (Matrix.toEuclideanLin (casimir M - c • (1 : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ)))

lemma mem_Ec {M : ℕ} {c : ℂ} (v : V M) :
    v ∈ Ec M c ↔ Matrix.toEuclideanLin (casimir M) v = c • v := by
  rw [Ec, LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero, map_smul,
    LinearMap.smul_apply]
  have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ) v = v := by
    apply PiLp.ext; intro x
    rw [toE_apply]
    simp [Matrix.one_apply]
  rw [h1]

/-- `c(u) = j(j+1)`, `j = (M − 2u)/2`. -/
noncomputable def cv (M u : ℕ) : ℂ := (((M : ℂ) - 2 * (u : ℂ)) / 2) * (((M : ℂ) - 2 * (u : ℂ)) / 2 + 1)

lemma casimir_Hw {M u : ℕ} {v : V M} (hv : v ∈ Hw M u) :
    Matrix.toEuclideanLin (casimir M) v ∈ Hw M u := by
  rw [casimir_ladder, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, toE_mul_apply,
    toE_mul_apply, Jz_act hv, map_smul, Jz_act hv]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ hv))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv))
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu; rw [Jp_zero hv, map_zero]; exact Submodule.zero_mem _
  · have := Jm_mem (Jp_mem hv)
    rwa [Nat.sub_add_cancel hu] at this

/-- Highest-weight vectors of weight `u`. -/
noncomputable def F (M u : ℕ) : Submodule ℂ (V M) := Hw M u ⊓ LinearMap.ker (Matrix.toEuclideanLin (Jp M))

lemma F_le_Ec (M u : ℕ) : F M u ≤ Ec M (cv M u) := by
  intro v hv
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
  rw [LinearMap.mem_ker] at hv2
  rw [mem_Ec, casimir_ladder, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    toE_mul_apply, toE_mul_apply, hv2, map_zero, zero_add, Jz_act hv1, map_smul, Jz_act hv1,
    smul_smul, ← add_smul]
  congr 1
  unfold cv; ring

lemma finrank_F (M u : ℕ) :
    M.choose u ≤ Module.finrank ℂ (F M u) + (if u = 0 then 0 else M.choose (u - 1)) := by
  set f := (Matrix.toEuclideanLin (Jp M)).domRestrict (Hw M u) with hf
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [finrank_Hw] at hrn
  have hker : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ (F M u) := by
    rw [← Submodule.finrank_map_subtype_eq (Hw M u) (LinearMap.ker f), hf,
      LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
    rfl
  have hrange : Module.finrank ℂ (LinearMap.range f) ≤ (if u = 0 then 0 else M.choose (u - 1)) := by
    split_ifs with hu
    · subst hu
      have : LinearMap.range f = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨v, rfl⟩
        simp only [Submodule.mem_bot, hf, LinearMap.domRestrict_apply]
        exact Jp_zero v.2
      rw [this, finrank_bot]
    · have hle : LinearMap.range f ≤ Hw M (u - 1) := by
        rintro _ ⟨v, rfl⟩
        exact Jp_mem v.2
      calc Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ (Hw M (u - 1)) :=
            Submodule.finrank_mono hle
        _ = M.choose (u - 1) := finrank_Hw M (u - 1)
  omega

lemma Jz_Jm (M : ℕ) : Jz M * Jm M = Jm M * Jz M - Jm M := by
  rw [Jz_eq]
  ext x y
  rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.mul_diagonal]
  by_cases hJ : Jm M x y = 0
  · simp [hJ]
  · rw [Jm_entry hJ]; push_cast; ring

lemma casimir_Jm (M : ℕ) : casimir M * Jm M = Jm M * casimir M := by
  have h := Jz_Jm M
  have h2 : Jz M * (Jz M * Jm M) = Jm M * (Jz M * Jz M) - (2 : ℂ) • (Jm M * Jz M) + Jm M := by
    rw [h, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc]
    module
  calc casimir M * Jm M = Jm M * (Jp M * Jm M) + Jz M * Jm M + Jz M * (Jz M * Jm M) := by
        rw [casimir_ladder]; simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = Jm M * (Jp M * Jm M - Jz M + Jz M * Jz M) := by
        rw [h2, h]; simp only [Matrix.mul_add, Matrix.mul_sub]; module
    _ = Jm M * casimir M := by rw [casimir_ladder']

lemma Jm_Ec {M : ℕ} {c : ℂ} {v : V M} (hv : v ∈ Ec M c) :
    Matrix.toEuclideanLin (Jm M) v ∈ Ec M c := by
  rw [mem_Ec] at hv ⊢
  rw [← toE_mul_apply, casimir_Jm, toE_mul_apply, hv, map_smul]

lemma Jm_inj {M u0 u : ℕ} (h0 : u0 ≤ u) (h1 : u + u0 < M) {v : V M}
    (hv : v ∈ Ec M (cv M u0) ⊓ Hw M u) (hJ : Matrix.toEuclideanLin (Jm M) v = 0) : v = 0 := by
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
  rw [mem_Ec] at hv1
  have key : Matrix.toEuclideanLin (Jp M) (Matrix.toEuclideanLin (Jm M) v) =
      (cv M u0 + (((M : ℂ) - 2 * (u : ℂ)) / 2) - (((M : ℂ) - 2 * (u : ℂ)) / 2) ^ 2) • v := by
    have e : Jp M * Jm M = casimir M + Jz M - Jz M * Jz M := by
      rw [casimir_ladder']; abel
    rw [← toE_mul_apply, e, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hv1,
      toE_mul_apply, Jz_act hv2, map_smul, Jz_act hv2, smul_smul, ← add_smul, ← sub_smul]
    congr 1; ring
  rw [hJ, map_zero] at key
  have hne : cv M u0 + (((M : ℂ) - 2 * (u : ℂ)) / 2) - (((M : ℂ) - 2 * (u : ℂ)) / 2) ^ 2 ≠ 0 := by
    have e2 : cv M u0 + (((M : ℂ) - 2 * (u : ℂ)) / 2) - (((M : ℂ) - 2 * (u : ℂ)) / 2) ^ 2 =
        (((u - u0 + 1 : ℕ) : ℂ)) * (((M - u - u0 : ℕ) : ℂ)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub h0]
      unfold cv; push_cast; ring
    rw [e2]
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact Nat.cast_ne_zero.mpr (by omega)
  exact (smul_eq_zero.mp key.symm).resolve_left hne


lemma step {M u0 u : ℕ} (h0 : u0 ≤ u) (h1 : u + u0 < M) :
    Module.finrank ℂ ↥(Ec M (cv M u0) ⊓ Hw M u) ≤
      Module.finrank ℂ ↥(Ec M (cv M u0) ⊓ Hw M (u + 1)) := by
  let g : (Ec M (cv M u0) ⊓ Hw M u : Submodule ℂ (V M)) →ₗ[ℂ]
      (Ec M (cv M u0) ⊓ Hw M (u + 1) : Submodule ℂ (V M)) :=
    ((Matrix.toEuclideanLin (Jm M)).comp (Ec M (cv M u0) ⊓ Hw M u).subtype).codRestrict
      (Ec M (cv M u0) ⊓ Hw M (u + 1)) (fun v => by
        obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp v.2
        exact Submodule.mem_inf.mpr ⟨Jm_Ec hv1, Jm_mem hv2⟩)
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h2 : Matrix.toEuclideanLin (Jm M) (a : V M) = 0 := by
    have := congrArg Subtype.val ha
    simpa [g] using this
  exact Subtype.ext (Jm_inj h0 h1 a.2 h2)

lemma chain {M u0 w : ℕ} (h0 : u0 ≤ w) (hw : 2 * w ≤ M) :
    Module.finrank ℂ (F M u0) ≤ Module.finrank ℂ ↥(Ec M (cv M u0) ⊓ Hw M w) := by
  have base : Module.finrank ℂ (F M u0) ≤ Module.finrank ℂ ↥(Ec M (cv M u0) ⊓ Hw M u0) :=
    Submodule.finrank_mono (le_inf (F_le_Ec M u0) inf_le_left)
  have hk : ∀ k, u0 + k ≤ w → Module.finrank ℂ ↥(Ec M (cv M u0) ⊓ Hw M u0) ≤
      Module.finrank ℂ ↥(Ec M (cv M u0) ⊓ Hw M (u0 + k)) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (step (by omega) (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h0
  exact base.trans (hk k le_rfl)

lemma eig_eq (M : ℕ) (c : ℂ) :
    Module.End.eigenspace (Matrix.toEuclideanLin (casimir M)) c = Ec M c := by
  ext v; rw [Module.End.mem_eigenspace_iff, mem_Ec]

lemma sum_finrank_le {M : ℕ} (W : Submodule ℂ (V M)) (cs : ℕ → ℂ) (n : ℕ)
    (hinj : ∀ i < n, ∀ j < n, cs i = cs j → i = j) :
    ∑ i ∈ Finset.range n, Module.finrank ℂ ↥(Ec M (cs i) ⊓ W) ≤ Module.finrank ℂ W := by
  have key : ∀ m ≤ n, ∑ i ∈ Finset.range m, Module.finrank ℂ ↥(Ec M (cs i) ⊓ W) =
      Module.finrank ℂ (⨆ i ∈ Finset.range m, Ec M (cs i) ⊓ W : Submodule ℂ (V M)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Finset.range_zero, Finset.sum_empty]
      rw [show (⨆ i ∈ (∅ : Finset ℕ), Ec M (cs i) ⊓ W) = ⊥ by simp, finrank_bot]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), Finset.range_add_one, Finset.iSup_insert]
      have hdis : (Ec M (cs m) ⊓ W) ⊓ (⨆ i ∈ Finset.range m, Ec M (cs i) ⊓ W) = ⊥ := by
        have hind := Module.End.eigenspaces_iSupIndep (Matrix.toEuclideanLin (casimir M))
        rw [iSupIndep_def] at hind
        have hd := hind (cs m)
        rw [disjoint_iff] at hd
        apply le_bot_iff.mp
        calc (Ec M (cs m) ⊓ W) ⊓ (⨆ i ∈ Finset.range m, Ec M (cs i) ⊓ W)
            ≤ Module.End.eigenspace (Matrix.toEuclideanLin (casimir M)) (cs m) ⊓
                (⨆ ν, ⨆ (_ : ν ≠ cs m),
                  Module.End.eigenspace (Matrix.toEuclideanLin (casimir M)) ν) := by
              apply inf_le_inf
              · rw [eig_eq]; exact inf_le_left
              · apply iSup₂_le
                intro i hi
                rw [Finset.mem_range] at hi
                have hne : cs i ≠ cs m := fun h => by
                  have := hinj i (by omega) m (by omega) h
                  omega
                calc Ec M (cs i) ⊓ W ≤ Ec M (cs i) := inf_le_left
                  _ = Module.End.eigenspace (Matrix.toEuclideanLin (casimir M)) (cs i) :=
                      (eig_eq M (cs i)).symm
                  _ ≤ _ := le_iSup₂_of_le (cs i) hne le_rfl
          _ = ⊥ := hd
      have := Submodule.finrank_sup_add_finrank_inf_eq (Ec M (cs m) ⊓ W)
        (⨆ i ∈ Finset.range m, Ec M (cs i) ⊓ W)
      rw [hdis, finrank_bot, add_zero] at this
      omega
  rw [key n le_rfl]
  apply Submodule.finrank_mono
  apply iSup₂_le
  intro i _
  exact inf_le_right

/-- `C(M, u − 1)`, with `C(M, −1) = 0`. -/
def pc (M u : ℕ) : ℕ := if u = 0 then 0 else M.choose (u - 1)

lemma telescope (M w : ℕ) :
    ∑ u ∈ Finset.range (w + 1), ((M.choose u : ℤ) - (pc M u : ℤ)) = M.choose w := by
  induction w with
  | zero => simp [pc]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih]
    simp [pc]

lemma cv_inj {M u u' : ℕ} (hu : 2 * u ≤ M) (hu' : 2 * u' ≤ M) (h : cv M u = cv M u') :
    u = u' := by
  have e : ((u' : ℂ) - u) * (((M - u - u' : ℕ) : ℂ) + 1) = 0 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    unfold cv at h
    linear_combination h
  have hne : (((M - u - u' : ℕ) : ℂ) + 1) ≠ 0 := by
    have h5 : ((M - u - u' : ℕ) : ℂ) + 1 = ((M - u - u' + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h5]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have := (mul_eq_zero.mp e).resolve_right hne
  exact_mod_cast (sub_eq_zero.mp this).symm

lemma dim_main {M w : ℕ} (hw : 2 * w ≤ M) :
    (∀ u ≤ w, Module.finrank ℂ ↥(Ec M (cv M u) ⊓ Hw M w) = M.choose u - pc M u) ∧
    (∀ c : ℂ, (∀ u ≤ w, c ≠ cv M u) → Module.finrank ℂ ↥(Ec M c ⊓ Hw M w) = 0) := by
  have hlow : ∀ u ≤ w, (M.choose u : ℤ) - pc M u ≤
      (Module.finrank ℂ ↥(Ec M (cv M u) ⊓ Hw M w) : ℤ) := by
    intro u hu
    have h1 := finrank_F M u
    have h2 := chain hu hw
    have h3 : pc M u = (if u = 0 then 0 else M.choose (u - 1)) := rfl
    rw [← h3] at h1
    omega
  have hsum := sum_finrank_le (Hw M w) (cv M) (w + 1)
    (fun i hi j hj h => cv_inj (by omega) (by omega) h)
  rw [finrank_Hw] at hsum
  have htel := telescope M w
  have hsumZ : (∑ i ∈ Finset.range (w + 1),
      (Module.finrank ℂ ↥(Ec M (cv M i) ⊓ Hw M w) : ℤ)) ≤ M.choose w := by
    exact_mod_cast hsum
  have heq : ∀ u ∈ Finset.range (w + 1), (Module.finrank ℂ ↥(Ec M (cv M u) ⊓ Hw M w) : ℤ) -
      ((M.choose u : ℤ) - pc M u) = 0 := by
    have hnn : ∀ u ∈ Finset.range (w + 1), 0 ≤ (Module.finrank ℂ ↥(Ec M (cv M u) ⊓ Hw M w) : ℤ) -
        ((M.choose u : ℤ) - pc M u) := by
      intro u hu
      rw [Finset.mem_range] at hu
      linarith [hlow u (by omega)]
    apply (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    apply le_antisymm
    · rw [Finset.sum_sub_distrib, htel]; linarith
    · exact Finset.sum_nonneg hnn
  constructor
  · intro u hu
    have := heq u (by rw [Finset.mem_range]; omega)
    omega
  · intro c hc
    have hsum2 := sum_finrank_le (Hw M w) (fun i => if i ≤ w then cv M i else c) (w + 2) (by
      intro i hi j hj h
      by_cases hi' : i ≤ w <;> by_cases hj' : j ≤ w
      · simp only [hi', hj', if_true] at h; exact cv_inj (by omega) (by omega) h
      · simp only [hi', hj', if_true, if_false] at h; exact absurd h.symm (hc i hi')
      · simp only [hi', hj', if_true, if_false] at h; exact absurd h (hc j hj')
      · omega)
    rw [Finset.sum_range_succ, finrank_Hw] at hsum2
    rw [if_neg (show ¬ (w + 1 ≤ w) by omega)] at hsum2
    have hc2 : ∑ i ∈ Finset.range (w + 1),
        Module.finrank ℂ ↥(Ec M (if i ≤ w then cv M i else c) ⊓ Hw M w) =
        ∑ i ∈ Finset.range (w + 1), Module.finrank ℂ ↥(Ec M (cv M i) ⊓ Hw M w) :=
      Finset.sum_congr rfl (fun i hi => by
        rw [Finset.mem_range] at hi
        rw [if_pos (show i ≤ w by omega)])
    rw [hc2] at hsum2
    have hsumeq : (∑ i ∈ Finset.range (w + 1),
        (Module.finrank ℂ ↥(Ec M (cv M i) ⊓ Hw M w) : ℤ)) = M.choose w := by
      rw [← htel]
      apply Finset.sum_congr rfl
      intro u hu
      linarith [heq u hu]
    have h4 : ((∑ i ∈ Finset.range (w + 1), Module.finrank ℂ ↥(Ec M (cv M i) ⊓ Hw M w) : ℕ) : ℤ) =
        M.choose w := by push_cast; exact hsumeq
    omega


/-! ### The global flip `X^{⊗M}` -/

/-- Bitwise complement. -/
def flipx {M : ℕ} (x : Fin M → Fin 2) : Fin M → Fin 2 := fun i => if x i = 0 then 1 else 0

lemma flipx_flipx {M : ℕ} (x : Fin M → Fin 2) : flipx (flipx x) = x := by
  funext i
  simp only [flipx]
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]

lemma weight_flipx {M : ℕ} (x : Fin M → Fin 2) : weight (flipx x) = M - weight x := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
    (fun i => x i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have e : Finset.univ.filter (fun i => flipx x i = 1) =
      Finset.univ.filter (fun i => ¬ x i = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipx]
    rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]
  unfold weight
  rw [e]
  omega

lemma weight_le {n : ℕ} (x : Fin n → Fin 2) : weight x ≤ n := by
  unfold weight
  calc (Finset.univ.filter (fun i => x i = 1)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

lemma tpow_pauliX_apply {M : ℕ} (x y : Fin M → Fin 2) :
    tpow pauliX M x y = if y = flipx x then 1 else 0 := by
  simp only [tpow]
  by_cases h : y = flipx x
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i _
    rw [h]
    simp only [flipx]
    rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h' | h' <;> simp [h', pauliX]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ flipx x i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [flipx] at hi
    rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h' | h' <;>
      rcases Fin.exists_fin_two.mp ⟨y i, rfl⟩ with h'' | h'' <;>
      simp_all [pauliX]

lemma toE_flip {M : ℕ} (v : V M) (x : Fin M → Fin 2) :
    Matrix.toEuclideanLin (tpow pauliX M) v x = v (flipx x) := by
  rw [toE_apply]
  simp only [tpow_pauliX_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

lemma flip_le {M w : ℕ} (hw : w ≤ M) (c : ℂ) :
    Module.finrank ℂ ↥(Ec M c ⊓ Hw M w) ≤ Module.finrank ℂ ↥(Ec M c ⊓ Hw M (M - w)) := by
  let g : (Ec M c ⊓ Hw M w : Submodule ℂ (V M)) →ₗ[ℂ] (Ec M c ⊓ Hw M (M - w) : Submodule ℂ (V M)) :=
    ((Matrix.toEuclideanLin (tpow pauliX M)).comp (Ec M c ⊓ Hw M w).subtype).codRestrict
      (Ec M c ⊓ Hw M (M - w)) (fun v => by
        obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp v.2
        refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
        · rw [mem_Ec] at hv1 ⊢
          simp only [LinearMap.comp_apply, Submodule.subtype_apply]
          rw [← toE_mul_apply, casimir_comm, toE_mul_apply, hv1, map_smul]
        · intro x hx
          simp only [LinearMap.comp_apply, Submodule.subtype_apply]
          rw [toE_flip]
          apply hv2
          rw [weight_flipx]
          have := weight_le x
          omega)
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h2 : Matrix.toEuclideanLin (tpow pauliX M) (a : V M) = 0 := by
    have := congrArg Subtype.val ha
    simpa [g] using this
  apply Subtype.ext
  apply PiLp.ext
  intro x
  have := congrArg (fun v : V M => v (flipx x)) h2
  simp only [toE_flip, flipx_flipx, PiLp.zero_apply] at this
  simpa using this

lemma flip_eq {M w : ℕ} (hw : w ≤ M) (c : ℂ) :
    Module.finrank ℂ ↥(Ec M c ⊓ Hw M w) = Module.finrank ℂ ↥(Ec M c ⊓ Hw M (M - w)) := by
  apply le_antisymm (flip_le hw c)
  have := flip_le (show M - w ≤ M by omega) c
  rwa [show M - (M - w) = w by omega] at this

/-- **Dimension of the weight spaces of an isotypic component.** -/
theorem dim_formula (M N : ℕ) (hNM : N ≤ M) (hpar : N % 2 = M % 2) (w : ℕ) :
    Module.finrank ℂ ↥(Ec M (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) ⊓ Hw M w) =
      if (M - N) / 2 ≤ w ∧ w ≤ (M + N) / 2 then multN M N else 0 := by
  set l2 := (M - N) / 2 with hl2
  have h2l2 : 2 * l2 = M - N := by omega
  have hcN : ((N : ℂ) / 2) * ((N : ℂ) / 2 + 1) = cv M l2 := by
    have : (M : ℂ) - 2 * (l2 : ℂ) = N := by
      have h3 : (2 * l2 : ℕ) + N = M := by omega
      have h4 : ((2 * l2 : ℕ) : ℂ) + (N : ℂ) = (M : ℂ) := by exact_mod_cast h3
      push_cast at h4
      linear_combination -h4
    unfold cv; rw [this]
  have hmult : multN M N = M.choose l2 - pc M l2 := rfl
  rw [hcN]
  -- the case `2w ≤ M`
  have small : ∀ w', 2 * w' ≤ M → Module.finrank ℂ ↥(Ec M (cv M l2) ⊓ Hw M w') =
      if l2 ≤ w' then multN M N else 0 := by
    intro w' hw'
    obtain ⟨hA, hB⟩ := dim_main hw'
    split_ifs with h
    · rw [hA l2 h, hmult]
    · apply hB
      intro u hu heq
      have := cv_inj (by omega) (by omega) heq
      omega
  by_cases hw1 : 2 * w ≤ M
  · rw [small w hw1]
    congr 1
    apply propext
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro h; exact h.1
  · by_cases hw2 : w ≤ M
    · rw [flip_eq hw2, small (M - w) (by omega)]
      congr 1
      apply propext
      constructor
      · intro h; exact ⟨by omega, by omega⟩
      · intro h; omega
    · have hz : Module.finrank ℂ ↥(Ec M (cv M l2) ⊓ Hw M w) = 0 := by
        have h1 : Module.finrank ℂ ↥(Ec M (cv M l2) ⊓ Hw M w) ≤ Module.finrank ℂ (Hw M w) :=
          Submodule.finrank_mono inf_le_right
        rw [finrank_Hw, Nat.choose_eq_zero_of_lt (by omega)] at h1
        omega
      rw [hz, if_neg]
      omega


/-! ### Traces -/

lemma trace_toE {M : ℕ} (A : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ) :
    LinearMap.trace ℂ (V M) (Matrix.toEuclideanLin A) = A.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin M → Fin 2) ℂ).toBasis,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- The projector onto `Hw M w` as a diagonal matrix. -/
def Qw (M w : ℕ) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
  diagonal (fun x => if weight x = w then 1 else 0)

lemma toE_Qw_apply {M w : ℕ} (v : V M) (x : Fin M → Fin 2) :
    Matrix.toEuclideanLin (Qw M w) v x = if weight x = w then v x else 0 := by
  rw [toE_apply]
  simp only [Qw, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> simp

lemma toE_Qw_mem {M w : ℕ} (v : V M) : Matrix.toEuclideanLin (Qw M w) v ∈ Hw M w := by
  intro x hx
  rw [toE_Qw_apply, if_neg hx]

lemma toE_Qw_of_mem {M w : ℕ} {v : V M} (hv : v ∈ Hw M w) :
    Matrix.toEuclideanLin (Qw M w) v = v := by
  apply PiLp.ext; intro x
  rw [toE_Qw_apply]
  split_ifs with h
  · rfl
  · exact (hv x h).symm

lemma casimir_entry {M : ℕ} {x y : Fin M → Fin 2} (h : weight x ≠ weight y) :
    casimir M x y = 0 := by
  have hv : EuclideanSpace.single y (1 : ℂ) ∈ Hw M (weight y) := by
    intro z hz
    have : z ≠ y := fun e => hz (e ▸ rfl)
    simp [PiLp.single_apply, this]
  have := casimir_Hw hv x h
  rw [toE_apply] at this
  simpa [PiLp.single_apply] using this

lemma casimir_Qw (M w : ℕ) : casimir M * Qw M w = Qw M w * casimir M := by
  unfold Qw
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hxy : weight x = weight y
  · rw [hxy]; ring
  · rw [casimir_entry hxy]; ring

lemma Qw_conjTranspose (M w : ℕ) : (Qw M w)ᴴ = Qw M w := by
  unfold Qw
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma isoProj_toE (M N : ℕ) : Matrix.toEuclideanLin (isoProj M N) =
    ((Ec M (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1))).starProjection : V M →ₗ[ℂ] V M) := by
  unfold isoProj
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma proj_comm {M w : ℕ} (c : ℂ) (v : V M) :
    (Ec M c).starProjection (Matrix.toEuclideanLin (Qw M w) v) =
      Matrix.toEuclideanLin (Qw M w) ((Ec M c).starProjection v) := by
  set K := Ec M c with hK
  have hinv : ∀ k ∈ K, Matrix.toEuclideanLin (Qw M w) k ∈ K := by
    intro k hk
    rw [hK, mem_Ec] at hk ⊢
    rw [← toE_mul_apply, casimir_Qw, toE_mul_apply, hk, map_smul]
  have hinvo : ∀ q ∈ Kᗮ, Matrix.toEuclideanLin (Qw M w) q ∈ Kᗮ := by
    intro q hq
    rw [Submodule.mem_orthogonal] at hq ⊢
    intro k hk
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Qw_conjTranspose]
    exact hq _ (hinv k hk)
  have hp : K.starProjection v ∈ K := Submodule.starProjection_apply_mem K v
  have hq : v - K.starProjection v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hv : v = K.starProjection v + (v - K.starProjection v) := by abel
  conv_lhs => rw [hv, map_add, map_add]
  rw [Submodule.starProjection_eq_self_iff.mpr (hinv _ hp),
    (Submodule.starProjection_apply_eq_zero_iff K).mpr (hinvo _ hq), add_zero]

lemma trace_isoProj_Qw (M N w : ℕ) :
    (isoProj M N * Qw M w).trace =
      (Module.finrank ℂ ↥(Ec M (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) ⊓ Hw M w) : ℂ) := by
  rw [← trace_toE, toE_mul, isoProj_toE]
  apply LinearMap.IsProj.trace
  constructor
  · intro v
    simp only [LinearMap.comp_apply]
    refine Submodule.mem_inf.mpr ⟨Submodule.starProjection_apply_mem _ _, ?_⟩
    rw [ContinuousLinearMap.coe_coe, proj_comm]
    exact toE_Qw_mem _
  · intro v hv
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
    simp only [LinearMap.comp_apply]
    rw [toE_Qw_of_mem hv2, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff.mpr hv1]


/-! ### Copied from the accepted proof of Proposition II.8 -/

lemma tpow_vecMulVec (u v : Fin 2 → ℂ) (n : ℕ) :
    tpow (vecMulVec u (star v)) n =
      vecMulVec (fun x : Fin n → Fin 2 => ∏ i, u (x i)) (star (fun y : Fin n → Fin 2 => ∏ i, v (y i))) := by
  ext x y
  simp only [tpow, vecMulVec_apply, Pi.star_apply, star_prod, Finset.prod_mul_distrib]

lemma conj_vecMulVec {α β : Type} [Fintype α] [Fintype β] (K : Matrix α β ℂ) (a b : α → ℂ) :
    Kᴴ * vecMulVec a (star b) * K = vecMulVec (Kᴴ *ᵥ a) (star (Kᴴ *ᵥ b)) := by
  ext i j
  simp only [mul_apply, vecMulVec_apply, conjTranspose_apply, mulVec, dotProduct, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma prod_weight {n : ℕ} (u : Fin 2 → ℂ) (x : Fin n → Fin 2) :
    ∏ i, u (x i) = u 0 ^ (n - weight x) * u 1 ^ weight x := by
  have h : ∀ i, u (x i) = if x i = 1 then u 1 else u 0 := by
    intro i
    rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => x i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  simp only [weight]
  rw [mul_comm]
  congr 2
  omega

lemma conj_vecMulVec' {α β : Type} [Fintype α] [Fintype β] (K : Matrix α β ℂ) (a b : β → ℂ) :
    K * vecMulVec a (star b) * Kᴴ = vecMulVec (K *ᵥ a) (star (K *ᵥ b)) := by
  have := conj_vecMulVec Kᴴ a b
  rwa [conjTranspose_conjTranspose] at this

lemma sum_sum_prod {n : ℕ} (f : Fin n → Fin 2 → Fin 2 → ℂ) :
    ∑ x' : Fin n → Fin 2, ∑ y' : Fin n → Fin 2, ∏ i, f i (x' i) (y' i) =
      ∏ i, ∑ a, ∑ b, f i a b := by
  have h1 : ∏ i, ∑ a, ∑ b, f i a b = ∏ i, ∑ p : Fin 2 × Fin 2, f i p.1 p.2 := by
    apply Finset.prod_congr rfl; intro i _; rw [Fintype.sum_prod_type]
  rw [h1, Finset.prod_univ_sum]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2)
    (fun _ => Fin 2)).symm _ _ (fun p => rfl))

lemma depol_lin (η : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin 2) :
    ∑ a, ∑ b, B a b * depol η (Matrix.single a b 1) r c = depol η B r c := by
  fin_cases r <;> fin_cases c <;>
    simp [depol, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.single_apply] <;> ring

lemma mapTpow_tpow (η : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    mapTpow (depol η) n (tpow B n) = tpow (depol η B) n := by
  ext x y
  simp only [mapTpow, tpow]
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_sum_prod (fun i a b => B a b * depol η (Matrix.single a b 1) (x i) (y i))]
  apply Finset.prod_congr rfl; intro i _
  exact depol_lin η B (x i) (y i)

/-! ### The closed form -/

lemma single_eq_vecMulVec {n : Type} [DecidableEq n] (a : n) :
    Matrix.single a a (1 : ℂ) = vecMulVec (Pi.single a 1) (star (Pi.single a 1)) := by
  ext i j
  simp only [Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
  by_cases hi : i = a <;> by_cases hj : j = a
  · subst hi; subst hj; simp
  · subst hi; simp [hj, Ne.symm hj]
  · subst hj; simp [hi, Ne.symm hi]
  · simp [hi, hj, Ne.symm hi, Ne.symm hj]

lemma symLift_single (M : ℕ) :
    symLift M (Matrix.single (0 : Fin (M + 1)) (0 : Fin (M + 1)) (1 : ℂ)) =
      tpow (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) M := by
  have hf : dickeIso M *ᵥ (Pi.single 0 1) =
      fun x => ∏ i, (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) (x i) := by
    funext x
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, dickeIso, dicke]
    have hw : weight x = 0 ↔ ∀ i, x i = 0 := by
      unfold weight
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h i
        have := h (Finset.mem_univ i)
        rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h' | h' <;> simp_all
      · intro h i _; simp [h i]
    by_cases hx : ∀ i, x i = 0
    · rw [if_pos (by simpa using hw.mpr hx)]
      simp [hx]
    · rw [if_neg (by simpa using fun h => hx (hw.mp h))]
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h' | h' <;> simp_all
  rw [single_eq_vecMulVec, single_eq_vecMulVec, symLift, conj_vecMulVec', tpow_vecMulVec, hf]

lemma depol_single (η : ℝ) :
    depol η (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) =
      diagonal ![(((1 + η) / 2 : ℝ) : ℂ), (((1 - η) / 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depol, Matrix.trace_fin_two, Matrix.single_apply, diagonal] <;> push_cast <;> ring

lemma tpow_diagonal (d : Fin 2 → ℂ) (M : ℕ) :
    tpow (diagonal d) M = diagonal (fun x => d 0 ^ (M - weight x) * d 1 ^ weight x) := by
  ext x y
  simp only [tpow, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true]
    exact prod_weight d x
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma diagonal_eq_sum (M : ℕ) (G : ℕ → ℂ) :
    diagonal (fun x : Fin M → Fin 2 => G (weight x)) =
      ∑ w ∈ Finset.range (M + 1), G w • Qw M w := by
  ext x y
  simp only [diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Qw, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le x)))]
  · simp [hxy]

theorem closed_form (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (ρ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) (hρ : IsDensity ρ) :
    (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace =
      (((multN M N : ℝ) * (((1 + η) / 2) * ((1 - η) / 2)) ^ ((M - N) / 2) *
        ∑ k ∈ Finset.range (N + 1), ((1 + η) / 2) ^ (N - k) * ((1 - η) / 2) ^ k : ℝ) : ℂ) := by
  have hρ0 : IsDensity (Matrix.single (0 : Fin (M + 1)) (0 : Fin (M + 1)) (1 : ℂ)) := by
    refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
    rw [single_eq_vecMulVec]
    exact Matrix.posSemidef_vecMulVec_self_star _
  rw [DepolGaussian.lemma_II_1 η hη0 hη1 M N hNM hpar ρ _ hρ hρ0]
  rw [symLift_single, mapTpow_tpow, depol_single, tpow_diagonal]
  set A : ℂ := (((1 + η) / 2 : ℝ) : ℂ) with hA
  set B : ℂ := (((1 - η) / 2 : ℝ) : ℂ) with hB
  have hG : (diagonal fun x : Fin M → Fin 2 =>
      (![A, B] : Fin 2 → ℂ) 0 ^ (M - weight x) * (![A, B] : Fin 2 → ℂ) 1 ^ weight x) =
      diagonal (fun x : Fin M → Fin 2 => (fun w => A ^ (M - w) * B ^ w) (weight x)) := by
    simp
  rw [hG, diagonal_eq_sum M (fun w => A ^ (M - w) * B ^ w), Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, trace_isoProj_Qw, dim_formula M N hNM hpar,
    smul_eq_mul]
  set l2 := (M - N) / 2 with hl2
  set l1 := (M + N) / 2 with hl1
  have hl : l1 = l2 + N := by omega
  have hfil : (Finset.range (M + 1)).filter (fun w => l2 ≤ w ∧ w ≤ l1) = Finset.Ico l2 (l1 + 1) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  rw [← Finset.sum_filter, hfil, Finset.sum_Ico_eq_sum_range, show l1 + 1 - l2 = N + 1 by omega]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show M - (l2 + k) = l2 + (N - k) by omega, pow_add, pow_add]
  rw [hA, hB]
  push_cast
  simp only [mul_pow]
  ring

end W64L22

open W64L22 in
/-- Literal conjunct of Lemma II.2. -/
theorem solution (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (ρ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) (hρ : IsDensity ρ) :
    let a : ℝ := (1 + η) / 2
    let b : ℝ := (1 - η) / 2
    let l1 : ℕ := (M + N) / 2
    let l2 : ℕ := (M - N) / 2
    let p : ℂ := (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace
    η = 0 → p = ((multN M N : ℝ) * (N + 1) / 2 ^ M : ℝ) := by
  intro a b l1 l2 p hη
  show (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace =
    (((multN M N : ℝ) * (N + 1) / 2 ^ M : ℝ) : ℂ)
  rw [closed_form η hη0 hη1 M N hNM hpar ρ hρ]
  congr 1
  subst hη
  set l2' := (M - N) / 2 with hl2'
  have hM : M = 2 * l2' + N := by omega
  have hk : ∀ k ∈ Finset.range (N + 1),
      ((1 + 0) / 2 : ℝ) ^ (N - k) * ((1 - 0) / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ N := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show ((1 + 0) / 2 : ℝ) = 1 / 2 by norm_num, show ((1 - 0) / 2 : ℝ) = 1 / 2 by norm_num,
      ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show ((1 + 0) / 2 : ℝ) * ((1 - 0) / 2) = 1 / 2 * (1 / 2) by norm_num]
  rw [show (2 : ℝ) ^ M = 2 ^ (2 * l2' + N) by rw [← hM]]
  rw [pow_add, pow_mul]
  push_cast
  have h4 : (1 / 2 * (1 / 2) : ℝ) ^ l2' * (2 ^ 2) ^ l2' = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : (1 / 2 : ℝ) ^ N * 2 ^ N = 1 := by
    rw [← mul_pow]; norm_num
  have hpos1 : ((2 : ℝ) ^ 2) ^ l2' ≠ 0 := by positivity
  have hpos2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hpos1 hpos2)]
  linear_combination ((multN M N : ℝ) * ((N : ℝ) + 1)) * ((1 / 2 : ℝ) ^ N * 2 ^ N) * h4 +
    ((multN M N : ℝ) * ((N : ℝ) + 1)) * h2
