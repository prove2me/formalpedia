-- Prove2me | solution 1 for RealQT.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:34:32.479974+00:00
-- url     : https://prove2.me/submissions/eb4f145d-dc45-4f03-b38b-27a68e2f59fa

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

set_option autoImplicit false

open scoped Kronecker Matrix ComplexOrder

open RealQT

namespace P3Aux

variable {n p : ℕ} {κ : Fin n → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- Regrouping the subsystems into the blocks of `b`. -/
def bEquiv (b : Fin n → Fin p) : (∀ i, κ i) ≃ (∀ s, BlockSpace κ b s) where
  toFun u s := fun i => u i.1
  invFun W i := W (b i) ⟨i, rfl⟩
  left_inv u := rfl
  right_inv W := by
    funext s i
    obtain ⟨i, hi⟩ := i
    subst hi
    rfl

lemma restrict_symm (b : Fin n → Fin p) (W : ∀ s, BlockSpace κ b s) (s : Fin p) :
    (fun i : {i // b i = s} => (bEquiv b).symm W i.1) = W s :=
  congrFun ((bEquiv b).apply_symm_apply W) s

lemma restrict_inj (b : Fin n → Fin p) {u v : ∀ i, κ i}
    (h : ∀ s, (fun i : {i // b i = s} => u i.1) = fun i : {i // b i = s} => v i.1) : u = v := by
  funext i
  exact congrFun (h (b i)) ⟨i, rfl⟩

lemma prod_sum_univ' {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] {R : Type} [CommSemiring R] (f : ∀ i, β i → R) :
    ∏ i, ∑ j, f i j = ∑ x : ∀ i, β i, ∏ i, f i (x i) := by
  rw [Finset.prod_univ_sum]
  simp

variable {R : Type} [CommSemiring R]

lemma blockKron_mul (b : Fin n → Fin p)
    (M N : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    blockKron b M * blockKron b N = blockKron b (fun s => M s * N s) := by
  ext u v
  simp only [Matrix.mul_apply, blockKron, Matrix.of_apply]
  rw [← (bEquiv b).symm.sum_comp]
  simp only [restrict_symm]
  simp_rw [← Finset.prod_mul_distrib]
  exact (prod_sum_univ' (fun s j => M s (fun i => u i.1) j * N s j (fun i => v i.1))).symm

lemma trace_blockKron (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    (blockKron b M).trace = ∏ s, (M s).trace := by
  simp only [Matrix.trace, Matrix.diag, blockKron, Matrix.of_apply]
  rw [← (bEquiv b).symm.sum_comp]
  simp only [restrict_symm]
  exact (prod_sum_univ' (fun s j => M s j j)).symm

lemma blockKron_one (b : Fin n → Fin p) :
    blockKron b (fun s => (1 : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R)) = 1 := by
  ext u v
  simp only [blockKron, Matrix.of_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ (b i)) ?_
    apply Matrix.one_apply_ne
    intro heq
    exact hi (congrFun heq ⟨i, rfl⟩)

lemma blockKron_sum (b : Fin n → Fin p) {α : Fin p → Type} [∀ s, Fintype (α s)]
    [∀ s, DecidableEq (α s)]
    (G : ∀ s, α s → Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    ∑ a : ∀ s, α s, blockKron b (fun s => G s (a s)) = blockKron b (fun s => ∑ x, G s x) := by
  ext u v
  simp only [Matrix.sum_apply, blockKron, Matrix.of_apply]
  rw [prod_sum_univ']

lemma blockKron_smul (b : Fin n → Fin p) (c : Fin p → R)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    blockKron b (fun s => c s • M s) = (∏ s, c s) • blockKron b M := by
  ext u v
  simp only [blockKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma blockKron_transpose (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    (blockKron b M)ᵀ = blockKron b (fun s => (M s)ᵀ) := by
  ext u v
  rfl

lemma blockKron_conjTranspose {R : Type} [CommSemiring R] [StarRing R] (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    (blockKron b M)ᴴ = blockKron b (fun s => (M s)ᴴ) := by
  ext u v
  simp only [Matrix.conjTranspose_apply, blockKron, Matrix.of_apply, star_prod]

lemma blockKron_single (b : Fin n → Fin p) (u v : ∀ i, κ i) :
    blockKron b (fun s => Matrix.single (fun i : {i // b i = s} => v i.1)
      (fun i : {i // b i = s} => u i.1) (1 : R)) = Matrix.single v u 1 := by
  ext w w'
  simp only [blockKron, Matrix.of_apply, Matrix.single_apply]
  by_cases h : v = w ∧ u = w'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have : ∃ s, ¬ ((fun i : {i // b i = s} => v i.1) = (fun i : {i // b i = s} => w i.1) ∧
        (fun i : {i // b i = s} => u i.1) = (fun i : {i // b i = s} => w' i.1)) := by
      by_contra hc
      push_neg at hc
      exact h ⟨restrict_inj b fun s => (hc s).1, restrict_inj b fun s => (hc s).2⟩
    obtain ⟨s, hs⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

/-- `M` on block `s`, identity on the other blocks. -/
def emb (b : Fin n → Fin p) (s : Fin p) (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    Matrix (∀ i, κ i) (∀ i, κ i) R :=
  blockKron b (Function.update (fun t => (1 : Matrix (BlockSpace κ b t) (BlockSpace κ b t) R)) s M)

lemma emb_apply (b : Fin n → Fin p) (s : Fin p)
    (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) (u v : ∀ i, κ i) :
    emb b s M u v = M (fun i => u i.1) (fun i => v i.1) *
      ∏ t ∈ Finset.univ.erase s,
        (1 : Matrix (BlockSpace κ b t) (BlockSpace κ b t) R) (fun i => u i.1) (fun i => v i.1) := by
  unfold emb blockKron
  rw [Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

/-- Marginal identification: if a family of POVM statistics factorizes, each factor is the
statistics of the corresponding block observable. -/
lemma marg_ident {𝕜 : Type} [RCLike 𝕜] (b : Fin n → Fin p)
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) 𝕜) {α : Fin p → Type} [∀ s, Fintype (α s)]
    (F : ∀ s, α s → Matrix (BlockSpace κ b s) (BlockSpace κ b s) 𝕜)
    (hF1 : ∀ s, ∑ a, F s a = 1) (q : ∀ s, α s → ℝ) (hq1 : ∀ s, ∑ a, q s a = 1)
    (hqa : ∀ a : ∀ s, α s, RCLike.re (ρ * blockKron b (fun s => F s (a s))).trace = ∏ s, q s (a s))
    (s0 : Fin p) (a0 : α s0) :
    q s0 a0 = RCLike.re (ρ * emb b s0 (F s0 a0)).trace := by
  classical
  let Gf : ∀ s, α s → Matrix (BlockSpace κ b s) (BlockSpace κ b s) 𝕜 :=
    Function.update (fun s => F s) s0 (fun x => if x = a0 then F s0 x else 0)
  let qf : ∀ s, α s → ℝ :=
    Function.update (fun s x => q s x) s0 (fun x => if x = a0 then q s0 x else 0)
  have hstep : ∀ a : ∀ s, α s,
      RCLike.re (ρ * blockKron b (fun s => Gf s (a s))).trace = ∏ s, qf s (a s) := by
    intro a
    by_cases ha : a s0 = a0
    · have h1 : (fun s => Gf s (a s)) = fun s => F s (a s) := by
        funext s
        by_cases hs : s = s0
        · subst hs; simp [Gf, ha]
        · simp [Gf, Function.update_of_ne hs]
      have h2 : ∀ s, qf s (a s) = q s (a s) := by
        intro s
        by_cases hs : s = s0
        · subst hs; simp [qf, ha]
        · simp [qf, Function.update_of_ne hs]
      rw [h1, hqa a]
      exact Finset.prod_congr rfl fun s _ => (h2 s).symm
    · have h1 : blockKron b (fun s => Gf s (a s)) = 0 := by
        ext u v
        simp only [blockKron, Matrix.of_apply, Matrix.zero_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ s0) ?_
        simp [Gf, ha]
      have h2 : qf s0 (a s0) = 0 := by simp [qf, ha]
      rw [h1, Matrix.mul_zero, Matrix.trace_zero, map_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ s0) h2).symm
  have hsumG : (fun s => ∑ x, Gf s x) =
      Function.update (fun t => (1 : Matrix (BlockSpace κ b t) (BlockSpace κ b t) 𝕜))
        s0 (F s0 a0) := by
    funext s
    by_cases hs : s = s0
    · subst hs; simp [Gf]
    · simp [Gf, Function.update_of_ne hs, hF1 s]
  have hsumq : (fun s => ∑ x, qf s x) = Function.update (fun _ => (1 : ℝ)) s0 (q s0 a0) := by
    funext s
    by_cases hs : s = s0
    · subst hs; simp [qf]
    · simp [qf, Function.update_of_ne hs, hq1 s]
  calc q s0 a0
      = ∏ s, Function.update (fun _ => (1 : ℝ)) s0 (q s0 a0) s := by
        rw [Finset.prod_update_of_mem (Finset.mem_univ s0)]; simp
    _ = ∏ s, ∑ x, qf s x := by rw [← hsumq]
    _ = ∑ a : ∀ s, α s, ∏ s, qf s (a s) := prod_sum_univ' qf
    _ = ∑ a : ∀ s, α s, RCLike.re (ρ * blockKron b (fun s => Gf s (a s))).trace :=
        Finset.sum_congr rfl fun a _ => (hstep a).symm
    _ = RCLike.re (ρ * ∑ a : ∀ s, α s, blockKron b (fun s => Gf s (a s))).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum, map_sum]
    _ = RCLike.re (ρ * emb b s0 (F s0 a0)).trace := by
        rw [blockKron_sum, hsumG]; rfl

/-- `tr[AB] ≥ 0` for positive semidefinite `A, B`. -/
lemma trace_mul_nonneg' {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  open scoped MatrixOrder in
  have hB0 : 0 ≤ B := hB.nonneg
  open scoped MatrixOrder in
  have hS : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB0
  open scoped MatrixOrder in
  have hSh : (CFC.sqrt B)ᴴ = CFC.sqrt B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  rw [← hS, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have := hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [hSh] at this
  exact this.trace_nonneg

end P3Aux

namespace P3Aux

lemma trace_mul_herm_im {ι : Type} [Fintype ι] {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) : (X * Y).trace.im = 0 := by
  have h : star ((X * Y).trace) = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

/-- A scaled rank-one projector `c |w⟩⟨w|` with `c ‖w‖² ≤ 1` is an effect. -/
lemma isEffect_rankOne {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hw : c * ∑ i, ‖w i‖ ^ 2 ≤ 1) :
    IsEffect ((c : ℂ) • Matrix.vecMulVec w (star w)) := by
  have hP : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have hcC : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  refine ⟨hP.smul hcC, ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.isHermitian_one.sub (hP.smul hcC).1
  · intro y
    set z : ℂ := star w ⬝ᵥ y with hz
    have hyy : star y ⬝ᵥ y = ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hyw : star y ⬝ᵥ w = (starRingEnd ℂ) z := by
      simp only [hz, dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def,
        Complex.conj_conj]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hq : star y ⬝ᵥ ((1 - (c : ℂ) • Matrix.vecMulVec w (star w)) *ᵥ y) =
        ((∑ i, ‖y i‖ ^ 2 - c * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        op_smul_eq_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, hyy, hyw, ← hz]
      rw [smul_eq_mul, smul_eq_mul, mul_comm z, Complex.conj_mul']
      push_cast
      ring
    rw [hq, Complex.zero_le_real]
    -- Cauchy–Schwarz
    have h1 : ‖z‖ ≤ ∑ i, ‖w i‖ * ‖y i‖ := by
      rw [hz, dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, Pi.star_apply, norm_star]
    have h2 : (∑ i, ‖w i‖ * ‖y i‖) ^ 2 ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : ‖z‖ ^ 2 ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hY : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hW : 0 ≤ ∑ i, ‖w i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h3 hc, mul_le_mul_of_nonneg_right hw hY]

lemma isEffect_zero {ι : Type} [Fintype ι] [DecidableEq ι] : IsEffect (0 : Matrix ι ι ℂ) :=
  ⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩

lemma isEffect_one {ι : Type} [Fintype ι] [DecidableEq ι] : IsEffect (1 : Matrix ι ι ℂ) :=
  ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩

/-- Every matrix unit is a complex combination of four effects. -/
lemma single_decomp {ι : Type} [Fintype ι] [DecidableEq ι] (x y : ι) :
    ∃ (c : Fin 4 → ℂ) (E : Fin 4 → Matrix ι ι ℂ), (∀ k, IsEffect (E k)) ∧
      Matrix.single y x 1 = ∑ k, c k • E k := by
  have hconj : ∀ (P : Prop) [Decidable P], star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
    intro P _; split_ifs <;> simp
  by_cases hxy : x = y
  · subst hxy
    let ex : ι → ℂ := fun i => if x = i then 1 else 0
    refine ⟨![1, 0, 0, 0], ![((1 : ℝ) : ℂ) • Matrix.vecMulVec ex (star ex), 0, 0, 0], ?_, ?_⟩
    · intro k
      fin_cases k
      · refine isEffect_rankOne ex 1 zero_le_one ?_
        have : ∀ i, ‖ex i‖ ^ 2 = if x = i then 1 else 0 := by
          intro i; by_cases h : x = i <;> simp [ex, h]
        simp [this]
      all_goals exact isEffect_zero
    · ext a b
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_smul,
        Matrix.zero_apply, add_zero, one_mul, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.single_apply, ex, Complex.ofReal_one, hconj]
      by_cases ha : x = a <;> by_cases hb : x = b <;> simp [ha, hb]
  · have hyx : ¬ y = x := fun h => hxy h.symm
    let w : ℂ → ι → ℂ := fun t i => (if x = i then 1 else 0) + t * (if y = i then 1 else 0)
    have hnorm : ∀ t : ℂ, ‖t‖ = 1 → (1 / 2 : ℝ) * ∑ i, ‖w t i‖ ^ 2 ≤ 1 := by
      intro t ht
      have : ∀ i, ‖w t i‖ ^ 2 = (if x = i then 1 else 0) + (if y = i then 1 else 0) := by
        intro i
        by_cases h1 : x = i
        · subst h1; simp [w, hyx]
        · by_cases h2 : y = i
          · subst h2; simp [w, h1, ht]
          · simp [w, h1, h2]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
      simp
      norm_num
    have key : ∀ (A B C D : ℂ),
      (1 / 2 : ℂ) * (((1 / 2 : ℝ) : ℂ) * ((A + 1 * B) * (C + star (1 : ℂ) * D))) +
      (-1 / 2 : ℂ) * (((1 / 2 : ℝ) : ℂ) * ((A + -1 * B) * (C + star (-1 : ℂ) * D))) +
      (-Complex.I / 2) * (((1 / 2 : ℝ) : ℂ) * ((A + Complex.I * B) * (C + star Complex.I * D))) +
      (Complex.I / 2) * (((1 / 2 : ℝ) : ℂ) *
        ((A + -Complex.I * B) * (C + star (-Complex.I) * D))) = B * C := by
      intro A B C D
      simp only [star_one, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      push_cast
      linear_combination ((A * D - B * C) / 2) * Complex.I_sq
    refine ⟨![1 / 2, -1 / 2, -Complex.I / 2, Complex.I / 2],
      ![((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (w 1) (star (w 1)),
        ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (w (-1)) (star (w (-1))),
        ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (w Complex.I) (star (w Complex.I)),
        ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (w (-Complex.I)) (star (w (-Complex.I)))], ?_, ?_⟩
    · intro k
      fin_cases k
      · exact isEffect_rankOne _ _ (by norm_num) (hnorm 1 (by simp))
      · exact isEffect_rankOne _ _ (by norm_num) (hnorm (-1) (by simp))
      · exact isEffect_rankOne _ _ (by norm_num) (hnorm Complex.I (by simp))
      · exact isEffect_rankOne _ _ (by norm_num) (hnorm (-Complex.I) (by simp))
    · ext a b
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Pi.star_apply, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      simp only [w, star_add, star_mul', hconj]
      rw [key, Matrix.single_apply]
      by_cases h1 : y = a <;> by_cases h2 : x = b <;> simp [h1, h2]

/-- Tomography: a Hermitian matrix that has zero expectation against every Kronecker product of
block effects vanishes. -/
lemma tomography {n p : ℕ} {κ : Fin n → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin p) (D : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hD : D.IsHermitian)
    (h : ∀ E : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ, (∀ s, IsEffect (E s)) →
      (D * blockKron b E).trace.re = 0) : D = 0 := by
  have h0 : ∀ E : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ, (∀ s, IsEffect (E s)) →
      (D * blockKron b E).trace = 0 := by
    intro E hE
    have hBH : (blockKron b E).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [blockKron_conjTranspose]
      congr 1
      funext s
      exact (hE s).1.1.eq
    exact Complex.ext (h E hE) (trace_mul_herm_im hD hBH)
  choose c E hE hdec using fun (s : Fin p) (x y : BlockSpace κ b s) => single_decomp x y
  ext u v
  have huv : D u v = (D * Matrix.single v u 1).trace := by
    rw [Matrix.trace_mul_single]; simp
  rw [huv, ← blockKron_single b u v]
  have hexp : blockKron b (fun s => Matrix.single (fun i : {i // b i = s} => v i.1)
      (fun i : {i // b i = s} => u i.1) (1 : ℂ)) =
      ∑ K : Fin p → Fin 4, (∏ s, c s (fun i => u i.1) (fun i => v i.1) (K s)) •
        blockKron b (fun s => E s (fun i => u i.1) (fun i => v i.1) (K s)) := by
    have : (fun s => Matrix.single (fun i : {i // b i = s} => v i.1)
        (fun i : {i // b i = s} => u i.1) (1 : ℂ)) =
        fun s => ∑ k, c s (fun i => u i.1) (fun i => v i.1) k •
          E s (fun i => u i.1) (fun i => v i.1) k := by
      funext s
      exact hdec s _ _
    rw [this, ← blockKron_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [blockKron_smul]
  rw [hexp, Matrix.mul_sum, Matrix.trace_sum, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun K _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, h0 _ (fun s => hE s _ _ (K s)), smul_zero]

end P3Aux

namespace P3Aux

variable {n p : ℕ} {κ : Fin n → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The marginal of `ρ` on block `s`: `ρ_s(x, y) = tr[ρ (|y⟩⟨x|_s ⊗ 1)]`. -/
def marg {R : Type} [CommSemiring R] (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) R)
    (s : Fin p) : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R :=
  Matrix.of fun x y => (ρ * emb b s (Matrix.single y x 1)).trace

lemma emb_lin {R : Type} [CommSemiring R] (b : Fin n → Fin p) (s : Fin p)
    (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    emb b s M = ∑ x, ∑ y, M y x • emb b s (Matrix.single y x 1) := by
  ext u v
  simp only [emb_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    ite_and]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma emb_smul {R : Type} [CommSemiring R] (b : Fin n → Fin p) (s : Fin p) (c : R)
    (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    emb b s (c • M) = c • emb b s M := by
  ext u v
  simp only [emb_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma marg_dual {R : Type} [CommSemiring R] (b : Fin n → Fin p)
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) R) (s : Fin p)
    (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    (marg b ρ s * M).trace = (ρ * emb b s M).trace := by
  have hL : (marg b ρ s * M).trace = ∑ x, ∑ y, marg b ρ s x y * M y x := by
    simp [Matrix.trace, Matrix.mul_apply]
  have hR : (ρ * emb b s M).trace = ∑ x, ∑ y, M y x * marg b ρ s x y := by
    conv_lhs => rw [emb_lin b s M]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, marg, Matrix.of_apply]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma emb_one {R : Type} [CommSemiring R] (b : Fin n → Fin p) (s : Fin p) :
    emb b s (1 : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) = 1 := by
  unfold emb
  rw [Function.update_eq_self]
  exact blockKron_one b

lemma emb_conjTranspose (b : Fin n → Fin p) (s : Fin p)
    (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) :
    emb b s Mᴴ = (emb b s M)ᴴ := by
  unfold emb
  rw [blockKron_conjTranspose]
  congr 1
  funext t
  by_cases ht : t = s
  · subst ht; simp
  · simp [Function.update_of_ne ht]

lemma marg_herm (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hρH : ρᴴ = ρ)
    (s : Fin p) : (marg b ρ s).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, marg, Matrix.of_apply]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρH, ← emb_conjTranspose,
    Matrix.conjTranspose_single, star_one, Matrix.trace_mul_comm]

lemma marg_trace {R : Type} [CommSemiring R] (b : Fin n → Fin p)
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) R) (hρ : ρ.trace = 1) (s : Fin p) :
    (marg b ρ s).trace = 1 := by
  have := marg_dual b ρ s 1
  rw [Matrix.mul_one, emb_one, Matrix.mul_one, hρ] at this
  exact this

lemma marg_psd (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hρH : ρᴴ = ρ)
    (hnonneg : ∀ E : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ,
      (∀ s, IsEffect (E s)) → 0 ≤ (ρ * blockKron b E).trace.re) (s : Fin p) :
    (marg b ρ s).PosSemidef := by
  classical
  have hherm := marg_herm b ρ hρH s
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
  set N : ℝ := ∑ i, ‖x i‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  set c : ℝ := N + 1 with hc
  have hc0 : 0 < c := by linarith
  set x' : BlockSpace κ b s → ℂ := fun i => ((c⁻¹ : ℝ) : ℂ) * x i with hx'
  set E : Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ :=
    ((1 : ℝ) : ℂ) • Matrix.vecMulVec x' (star x') with hE
  have hEeff : IsEffect E := by
    refine isEffect_rankOne x' 1 zero_le_one ?_
    have : ∑ i, ‖x' i‖ ^ 2 = c⁻¹ ^ 2 * N := by
      rw [hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc0)]
      ring
    rw [this, one_mul, inv_pow]
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith
  let E' : ∀ t, Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℂ :=
    Function.update (fun t => (1 : Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℂ)) s E
  have hE' : ∀ t, IsEffect (E' t) := by
    intro t
    by_cases ht : t = s
    · subst ht; simpa [E'] using hEeff
    · simp only [E', Function.update_of_ne ht]; exact isEffect_one
  have h0 : 0 ≤ (ρ * emb b s E).trace.re := hnonneg E' hE'
  have himE : (ρ * emb b s E).trace.im = 0 := by
    rw [← marg_dual]; exact trace_mul_herm_im hherm hEeff.1.1
  have hxx : star x ⬝ᵥ (marg b ρ s *ᵥ x) = (marg b ρ s * Matrix.vecMulVec x (star x)).trace := by
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hvv : Matrix.vecMulVec x (star x) = ((c ^ 2 : ℝ) : ℂ) • E := by
    rw [hE, hx']
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp
  rw [hxx, marg_dual, hvv, emb_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hz : (ρ * emb b s E).trace = (((ρ * emb b s E).trace.re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [himE])
  rw [hz, ← Complex.ofReal_mul, Complex.zero_le_real]
  exact mul_nonneg (by positivity) h0

lemma povm_two {ι' : Type} [Fintype ι'] [DecidableEq ι'] (E : Matrix ι' ι' ℂ) (hE : IsEffect E) :
    IsPOVM (fun c : Bool => if c then E else 1 - E) := by
  refine ⟨fun c => ?_, ?_⟩
  · cases c
    · simpa using hE.2
    · simpa using hE.1
  · simp

lemma stat_nonneg (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
    (hind : IsOpIndep b ρ) (E : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ)
    (hE : ∀ s, IsEffect (E s)) : 0 ≤ (ρ * blockKron b E).trace.re := by
  obtain ⟨q, hq0, _, hqa⟩ := hind (fun _ => Unit) (fun _ => Bool)
    (fun s _ c => if c then E s else 1 - E s) (fun s _ => povm_two (E s) (hE s))
  have := hqa (fun _ => ()) (fun _ => true)
  simp only [if_true] at this
  change 0 ≤ RCLike.re (ρ * blockKron b E).trace
  rw [this]
  exact Finset.prod_nonneg fun s _ => hq0 s () true

lemma stat_eq (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
    (hind : IsOpIndep b ρ) (E : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ)
    (hE : ∀ s, IsEffect (E s)) :
    (ρ * blockKron b E).trace.re = ∏ s, (marg b ρ s * E s).trace.re := by
  obtain ⟨q, _, hq1, hqa⟩ := hind (fun _ => Unit) (fun _ => Bool)
    (fun s _ c => if c then E s else 1 - E s) (fun s _ => povm_two (E s) (hE s))
  have hqa' : ∀ a : ∀ s, Bool, RCLike.re (ρ * blockKron b
      (fun s => (fun c : Bool => if c then E s else 1 - E s) (a s))).trace =
        ∏ s, q s () (a s) := fun a => hqa (fun _ => ()) a
  have hm := marg_ident b ρ (fun s => fun c : Bool => if c then E s else 1 - E s)
    (fun s => by simp) (fun s => q s ()) (fun s => hq1 s ()) hqa'
  have := hqa' (fun _ => true)
  simp only [if_true] at this
  change RCLike.re (ρ * blockKron b E).trace = _
  rw [this]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [hm s true, marg_dual]
  simp

lemma blockKron_herm (b : Fin n → Fin p) (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ)
    (hM : ∀ s, (M s).IsHermitian) : (blockKron b M).IsHermitian := by
  have h : (fun s => (M s)ᴴ) = M := funext fun s => (hM s).eq
  unfold Matrix.IsHermitian
  rw [blockKron_conjTranspose, h]

lemma partA_mp (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hρ : IsDensity ρ)
    (hind : IsOpIndep b ρ) : IsProductState b ρ := by
  have hρH : ρᴴ = ρ := hρ.1.1
  have hρsD : ∀ s, IsDensity (marg b ρ s) := fun s =>
    ⟨marg_psd b ρ hρH (stat_nonneg b ρ hind) s, marg_trace b ρ hρ.2 s⟩
  refine ⟨marg b ρ, hρsD, ?_⟩
  have hBH : (blockKron b (marg b ρ)).IsHermitian := blockKron_herm b _ fun s => (hρsD s).1.1
  have key : ∀ E : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ, (∀ s, IsEffect (E s)) →
      ((ρ - blockKron b (marg b ρ)) * blockKron b E).trace.re = 0 := by
    intro E hE
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, stat_eq b ρ hind E hE, blockKron_mul,
      trace_blockKron]
    have hreal : ∀ s, (marg b ρ s * E s).trace = (((marg b ρ s * E s).trace.re : ℝ) : ℂ) :=
      fun s => Complex.ext (by simp) (by simp [trace_mul_herm_im (hρsD s).1.1 (hE s).1.1])
    rw [Finset.prod_congr rfl fun s _ => hreal s, ← Complex.ofReal_prod, Complex.ofReal_re,
      sub_self]
  have hD := tomography b (ρ - blockKron b (marg b ρ)) (hρ.1.1.sub hBH) key
  exact (sub_eq_zero.mp hD)

lemma partA_mpr (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
    (hprod : IsProductState b ρ) : IsOpIndep b ρ := by
  obtain ⟨σ, hσ, rfl⟩ := hprod
  intro Xs As _ F hF
  have hreal : ∀ s x a, (σ s * F s x a).trace = (((σ s * F s x a).trace.re : ℝ) : ℂ) := by
    intro s x a
    have h0 := trace_mul_nonneg' (hσ s).1 ((hF s x).1 a)
    rw [Complex.nonneg_iff] at h0
    exact Complex.ext (by simp) (by simp [h0.2.symm])
  refine ⟨fun s x a => (σ s * F s x a).trace.re, fun s x a => ?_, fun s x => ?_, fun x a => ?_⟩
  · exact (Complex.nonneg_iff.mp (trace_mul_nonneg' (hσ s).1 ((hF s x).1 a))).1
  · rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, (hF s x).2, Matrix.mul_one,
      (hσ s).2, Complex.one_re]
  · change ((blockKron b σ * blockKron b (fun s => F s (x s) (a s))).trace).re = _
    rw [blockKron_mul, trace_blockKron,
      Finset.prod_congr rfl fun s _ => hreal s (x s) (a s), ← Complex.ofReal_prod,
      Complex.ofReal_re]

lemma partB (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℝ)
    (hprod : IsProductState b ρ) : IsOpIndep b ρ := by
  obtain ⟨σ, hσ, rfl⟩ := hprod
  intro Xs As _ F hF
  refine ⟨fun s x a => (σ s * F s x a).trace,
    fun s x a => trace_mul_nonneg' (hσ s).1 ((hF s x).1 a), fun s x => ?_, fun x a => ?_⟩
  · rw [← Matrix.trace_sum, ← Matrix.mul_sum, (hF s x).2, Matrix.mul_one, (hσ s).2]
  · rw [RCLike.re_to_real, blockKron_mul, trace_blockKron]

end P3Aux

namespace P3Aux

lemma sum_fin2fun (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv (fun _ => Fin 2)).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [piFinTwoEquiv_symm_apply]
  have e : ∀ a b : Fin 2, (Fin.cons a (Fin.cons b finZeroElim) : Fin 2 → Fin 2) = ![a, b] := by
    intro a b; rfl
  simp only [e]
  ring

lemma J2_diag (a : Fin 2) : J2 a a = 0 := by fin_cases a <;> simp [J2]

lemma J2_anti (a b : Fin 2) : J2 b a = -J2 a b := by
  fin_cases a <;> fin_cases b <;> simp [J2]

/-- The block form of `J ⊗ J`. -/
noncomputable def Js (s : Fin 2) :
    Matrix (BlockSpace (fun _ : Fin 2 => Fin 2) id s) (BlockSpace (fun _ : Fin 2 => Fin 2) id s) ℝ :=
  Matrix.of fun X Y => J2 (X ⟨s, rfl⟩) (Y ⟨s, rfl⟩)

lemma Js_transpose (s : Fin 2) : (Js s)ᵀ = -Js s := by
  ext X Y
  simp only [Matrix.transpose_apply, Js, Matrix.of_apply, Matrix.neg_apply]
  exact J2_anti _ _

lemma trace_Js_mul (s : Fin 2)
    (G : Matrix (BlockSpace (fun _ : Fin 2 => Fin 2) id s) (BlockSpace (fun _ : Fin 2 => Fin 2) id s) ℝ)
    (hG : Gᵀ = G) : (Js s * G).trace = 0 := by
  have h : (Js s * G).trace = -(Js s * G).trace := by
    conv_lhs => rw [← Matrix.trace_transpose, Matrix.transpose_mul, hG, Js_transpose,
      Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  linarith

lemma K_eq : (piKron (fun _ : Fin 2 => J2) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ) =
    blockKron (id : Fin 2 → Fin 2) Js := by
  ext x y
  simp [piKron, blockKron, Js]

lemma card_block (s : Fin 2) : Fintype.card (BlockSpace (fun _ : Fin 2 => Fin 2) id s) = 2 := by
  simp [BlockSpace, Fintype.card_pi]

lemma symm_of_psd {ι : Type} [Fintype ι] {G : Matrix ι ι ℝ} (hG : G.PosSemidef) : Gᵀ = G := by
  have h := hG.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma partC (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
      (1 / 4 : ℝ) • (1 - α • piKron (fun _ : Fin 2 => J2))
    IsDensity ρ ∧ IsOpIndep (id : Fin 2 → Fin 2) ρ ∧ ¬ IsProductState (id : Fin 2 → Fin 2) ρ := by
  intro ρ
  set K : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ := piKron (fun _ : Fin 2 => J2) with hK
  have hρ : ρ = (1 / 4 : ℝ) • (1 - α • K) := rfl
  have hKentry : ∀ x y : Fin 2 → Fin 2, K x y = J2 (x 0) (y 0) * J2 (x 1) (y 1) := by
    intro x y
    simp [hK, piKron, Fin.prod_univ_two]
  have htrK : K.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, hKentry, J2_diag, zero_mul, Finset.sum_const_zero]
  have hKT : Kᵀ = K := by
    ext x y
    rw [Matrix.transpose_apply, hKentry, hKentry, J2_anti (x 0), J2_anti (x 1)]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- positivity
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hρ,
        Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hKT]
    · intro v
      rw [star_trivial, hρ]
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        sum_fin2fun, hKentry, Matrix.one_apply]
      simp [J2]
      nlinarith [sq_nonneg (v ![0, 0] - v ![1, 1]), sq_nonneg (v ![0, 1] + v ![1, 0]),
        sq_nonneg (v ![0, 0]), sq_nonneg (v ![0, 1]), sq_nonneg (v ![1, 0]), sq_nonneg (v ![1, 1]),
        mul_nonneg (sub_nonneg.mpr hα1) (add_nonneg (add_nonneg (sq_nonneg (v ![0, 0]))
          (sq_nonneg (v ![0, 1]))) (add_nonneg (sq_nonneg (v ![1, 0])) (sq_nonneg (v ![1, 1])))),
        mul_nonneg hα0.le (add_nonneg (sq_nonneg (v ![0, 0] - v ![1, 1]))
          (sq_nonneg (v ![0, 1] + v ![1, 0])))]
  · -- trace one
    rw [hρ, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, htrK, Matrix.trace_one]
    simp
  · -- operational independence
    intro Xs As _ F hF
    refine ⟨fun s x a => (F s x a).trace / 2, fun s x a => ?_, fun s x => ?_, fun x a => ?_⟩
    · exact div_nonneg ((hF s x).1 a).trace_nonneg (by norm_num)
    · rw [← Finset.sum_div, ← Matrix.trace_sum, (hF s x).2, Matrix.trace_one, card_block]
      norm_num
    · rw [RCLike.re_to_real, hρ, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hK, K_eq, blockKron_mul,
        trace_blockKron, trace_blockKron]
      have h0 : ∀ s, (Js s * F s (x s) (a s)).trace = 0 := fun s =>
        trace_Js_mul s _ (symm_of_psd ((hF s (x s)).1 (a s)))
      have hp0 : ∏ s, (Js s * F s (x s) (a s)).trace = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (h0 0)
      rw [hp0]
      simp only [mul_zero, sub_zero, smul_eq_mul, Fin.prod_univ_two]
      ring
  · -- not a product state
    rintro ⟨σ, hσ, hρeq⟩
    have h1 : (ρ * K).trace = -α := by
      have hKK : (K * K).trace = 4 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_fin2fun, hKentry]
        simp [J2]
        norm_num
      rw [hρ, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.trace_sub, Matrix.trace_smul, htrK, hKK]
      simp
      ring
    have h2 : (ρ * K).trace = 0 := by
      rw [hρeq, hK, K_eq, blockKron_mul, trace_blockKron]
      have h0 : ∀ s, (σ s * Js s).trace = 0 := fun s => by
        rw [Matrix.trace_mul_comm]; exact trace_Js_mul s _ (symm_of_psd (hσ s).1)
      simp [h0]
    linarith

end P3Aux

open P3Aux in
theorem solution :
    (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (p : ℕ)
        (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ),
      IsDensity ρ → (IsOpIndep b ρ ↔ IsProductState b ρ)) ∧
    (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (p : ℕ)
        (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℝ),
      IsProductState b ρ → IsOpIndep b ρ) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      let ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
        (1 / 4 : ℝ) • (1 - α • piKron (fun _ : Fin 2 => J2))
      IsDensity ρ ∧ IsOpIndep (id : Fin 2 → Fin 2) ρ ∧ ¬ IsProductState (id : Fin 2 → Fin 2) ρ) :=
  ⟨fun _ _ _ _ _ b ρ hρ => ⟨partA_mp b ρ hρ, partA_mpr b ρ⟩, fun _ _ _ _ _ b ρ => partB b ρ,
    fun α hα0 hα1 => partC α hα0 hα1⟩
