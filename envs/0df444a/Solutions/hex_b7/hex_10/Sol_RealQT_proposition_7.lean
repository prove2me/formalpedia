-- Prove2me | solution 1 for RealQT.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:07:49.163873+00:00
-- url     : https://prove2.me/submissions/3453feb7-73f8-41af-a63b-ffa8244bc8e7

import Mathlib
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

open scoped Kronecker Matrix ComplexOrder

open RealQT

namespace P7Aux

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

lemma blockKron_transpose (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    (blockKron b M)ᵀ = blockKron b (fun s => (M s)ᵀ) := by
  ext u v
  rfl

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

end P7Aux

open P7Aux in
theorem solution (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (p : ℕ) (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℝ)
    (hρ : IsDensity ρ) (hind : IsOpIndep b ρ) :
    ∃ ρs : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ, (∀ s, IsDensity (ρs s)) ∧
      ∀ (α : Fin p → Type) [∀ s, Fintype (α s)]
        (F : ∀ s, α s → Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ),
        (∀ s, IsPOVM (F s)) → ∀ a : ∀ s, α s,
          (ρ * blockKron b (fun s => F s (a s))).trace =
            (blockKron b ρs * blockKron b (fun s => F s (a s))).trace := by
  classical
  -- the marginals `ρ_s(x, y) = tr[ρ (|y⟩⟨x|_s ⊗ 1)]`
  set ρs : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ :=
    fun s => Matrix.of fun x y => (ρ * emb b s (Matrix.single y x 1)).trace with hρs
  -- linearity of `emb`
  have hlin : ∀ s (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ),
      emb b s M = ∑ x, ∑ y, M y x • emb b s (Matrix.single y x 1) := by
    intro s M
    ext u v
    simp only [emb_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      ite_and]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsmul : ∀ s (c : ℝ) (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ),
      emb b s (c • M) = c • emb b s M := by
    intro s c M
    ext u v
    simp only [emb_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  -- duality `tr[ρ_s M] = tr[ρ (M ⊗ 1)]`
  have hdual : ∀ s (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ),
      (ρs s * M).trace = (ρ * emb b s M).trace := by
    intro s M
    have hL : (ρs s * M).trace = ∑ x, ∑ y, ρs s x y * M y x := by
      simp [Matrix.trace, Matrix.mul_apply]
    have hR : (ρ * emb b s M).trace = ∑ x, ∑ y, M y x * ρs s x y := by
      conv_lhs => rw [hlin s M]
      simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, hρs, Matrix.of_apply]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  -- `emb` of an update of the identity family is a block Kronecker product
  have hembone : ∀ s, emb b s (1 : Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ) = 1 := by
    intro s
    unfold emb
    rw [Function.update_eq_self]
    exact blockKron_one b
  have hembT : ∀ s (M : Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ),
      emb b s Mᵀ = (emb b s M)ᵀ := by
    intro s M
    unfold emb
    rw [blockKron_transpose]
    congr 1
    funext t
    by_cases ht : t = s
    · subst ht; simp
    · simp [Function.update_of_ne ht]
  have hρsym : ρᵀ = ρ := by
    have h := hρ.1.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  refine ⟨ρs, fun s => ?_, ?_⟩
  · -- each marginal is a state
    refine ⟨?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · -- symmetric
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext x y
        simp only [Matrix.transpose_apply, hρs, Matrix.of_apply]
        have : Matrix.single x y (1 : ℝ) = (Matrix.single y x 1)ᵀ := by
          rw [Matrix.transpose_single]
        rw [this, hembT, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
          hρsym, Matrix.trace_mul_comm]
      · -- nonnegative quadratic form
        intro x
        rw [star_trivial]
        -- reduce to the effect `E = vecMulVec x' x'` with `x' = x / c`
        set N : ℝ := x ⬝ᵥ x with hN
        have hN0 : 0 ≤ N := by
          rw [hN, dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
        set c : ℝ := N + 1 with hc
        have hc0 : 0 < c := by linarith
        set x' : BlockSpace κ b s → ℝ := c⁻¹ • x with hx'
        set E : Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ := Matrix.vecMulVec x' x' with hE
        have hEpsd : E.PosSemidef := by
          have := Matrix.posSemidef_vecMulVec_self_star x'
          rwa [star_trivial] at this
        have hx'x' : x' ⬝ᵥ x' ≤ 1 := by
          rw [hx', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hN, ← mul_assoc,
            ← sq, inv_pow]
          rw [inv_mul_le_iff₀ (by positivity)]
          nlinarith
        have h1E : (1 - E).PosSemidef := by
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
          · exact Matrix.isHermitian_one.sub hEpsd.1
          · intro y
            rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, hE, Matrix.vecMulVec_mulVec,
              dotProduct_sub, dotProduct_smul, op_smul_eq_mul]
            have hcs : (x' ⬝ᵥ y) ^ 2 ≤ (x' ⬝ᵥ x') * (y ⬝ᵥ y) := by
              simp only [dotProduct]
              have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x' y
              simpa [sq] using this
            have hyy : 0 ≤ y ⬝ᵥ y := by
              rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
            have : (y ⬝ᵥ x') * (x' ⬝ᵥ y) = (x' ⬝ᵥ y) ^ 2 := by rw [dotProduct_comm y x', sq]
            rw [this]
            nlinarith
        -- the two-outcome POVM `{E, 1 - E}` on block `s`, trivial on the others
        let G : ∀ t, Unit → Bool → Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℝ :=
          fun t _ cb => if cb then Function.update (fun t => (1 : Matrix (BlockSpace κ b t)
              (BlockSpace κ b t) ℝ)) s E t
            else Function.update (fun t => (0 : Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℝ))
              s (1 - E) t
        have hG : ∀ t u, IsPOVM (G t u) := by
          intro t u
          by_cases ht : t = s
          · subst ht
            refine ⟨fun cb => ?_, ?_⟩
            · cases cb
              · simpa [G] using h1E
              · simpa [G] using hEpsd
            · simp [G]
          · refine ⟨fun cb => ?_, ?_⟩
            · cases cb
              · simp only [G, Function.update_of_ne ht]; exact Matrix.PosSemidef.zero
              · simp only [G, Function.update_of_ne ht]; exact Matrix.PosSemidef.one
            · simp [G, Function.update_of_ne ht]
        obtain ⟨q, hq0, _, hqa⟩ := hind (fun _ => Unit) (fun _ => Bool) G hG
        have hEnn : 0 ≤ (ρ * emb b s E).trace := by
          have := hqa (fun _ => ()) (fun _ => true)
          simp only [RCLike.re_to_real, G, if_true] at this
          rw [emb, this]
          exact Finset.prod_nonneg fun t _ => hq0 t () true
        -- conclude
        have hxx : x ⬝ᵥ (ρs s *ᵥ x) = (ρs s * Matrix.vecMulVec x x).trace := by
          simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
            Matrix.vecMulVec_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        have hvv : Matrix.vecMulVec x x = (c ^ 2) • E := by
          rw [hE, hx']
          ext i j
          simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
          field_simp
        rw [hxx, hdual, hvv, hsmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        exact mul_nonneg (by positivity) hEnn
    · -- trace one
      have := hdual s 1
      rw [Matrix.mul_one, hembone, Matrix.mul_one, hρ.2] at this
      exact this
  · -- local indistinguishability
    intro α _ F hF a
    obtain ⟨q, hq0, hq1, hqa⟩ := hind (fun _ => Unit) α (fun s _ => F s) (fun s _ => hF s)
    have hqa' : ∀ a : ∀ s, α s,
        (ρ * blockKron b (fun s => F s (a s))).trace = ∏ s, q s () (a s) := by
      intro a
      have := hqa (fun _ => ()) a
      simpa using this
    -- the marginal statistics are `q`
    have hmarg : ∀ s0 (a0 : α s0), q s0 () a0 = (ρ * emb b s0 (F s0 a0)).trace := by
      intro s0 a0
      let Gf : ∀ s, α s → Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ :=
        Function.update (fun s => F s) s0 (fun x => if x = a0 then F s0 x else 0)
      let qf : ∀ s, α s → ℝ :=
        Function.update (fun s x => q s () x) s0 (fun x => if x = a0 then q s0 () x else 0)
      have hstep : ∀ a : ∀ s, α s,
          (ρ * blockKron b (fun s => Gf s (a s))).trace = ∏ s, qf s (a s) := by
        intro a
        by_cases ha : a s0 = a0
        · have h1 : (fun s => Gf s (a s)) = fun s => F s (a s) := by
            funext s
            by_cases hs : s = s0
            · subst hs; simp [Gf, ha]
            · simp [Gf, Function.update_of_ne hs]
          have h2 : ∀ s, qf s (a s) = q s () (a s) := by
            intro s
            by_cases hs : s = s0
            · subst hs; simp [qf, ha]
            · simp [qf, Function.update_of_ne hs]
          rw [h1, hqa' a]
          exact Finset.prod_congr rfl fun s _ => (h2 s).symm
        · have h1 : blockKron b (fun s => Gf s (a s)) = 0 := by
            ext u v
            simp only [blockKron, Matrix.of_apply, Matrix.zero_apply]
            refine Finset.prod_eq_zero (Finset.mem_univ s0) ?_
            simp [Gf, ha]
          have h2 : qf s0 (a s0) = 0 := by simp [qf, ha]
          rw [h1, Matrix.mul_zero, Matrix.trace_zero]
          exact (Finset.prod_eq_zero (Finset.mem_univ s0) h2).symm
      have hsumG : (fun s => ∑ x, Gf s x) =
          Function.update (fun t => (1 : Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℝ))
            s0 (F s0 a0) := by
        funext s
        by_cases hs : s = s0
        · subst hs; simp [Gf]
        · simp [Gf, Function.update_of_ne hs, (hF s).2]
      have hsumq : (fun s => ∑ x, qf s x) = Function.update (fun _ => (1 : ℝ)) s0 (q s0 () a0) := by
        funext s
        by_cases hs : s = s0
        · subst hs; simp [qf]
        · simp [qf, Function.update_of_ne hs, hq1 s ()]
      calc q s0 () a0
          = ∏ s, Function.update (fun _ => (1 : ℝ)) s0 (q s0 () a0) s := by
            rw [Finset.prod_update_of_mem (Finset.mem_univ s0)]; simp
        _ = ∏ s, ∑ x, qf s x := by rw [← hsumq]
        _ = ∑ a : ∀ s, α s, ∏ s, qf s (a s) := prod_sum_univ' qf
        _ = ∑ a : ∀ s, α s, (ρ * blockKron b (fun s => Gf s (a s))).trace :=
            Finset.sum_congr rfl fun a _ => (hstep a).symm
        _ = (ρ * ∑ a : ∀ s, α s, blockKron b (fun s => Gf s (a s))).trace := by
            rw [Matrix.mul_sum, Matrix.trace_sum]
        _ = (ρ * emb b s0 (F s0 a0)).trace := by
            rw [blockKron_sum, hsumG]; rfl
    rw [hqa' a, blockKron_mul, trace_blockKron]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hdual, hmarg]
