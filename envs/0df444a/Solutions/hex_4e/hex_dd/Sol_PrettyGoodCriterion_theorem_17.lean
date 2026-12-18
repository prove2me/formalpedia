-- Prove2me | solution 1 for PrettyGoodCriterion.theorem_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:50:14.120882+00:00
-- url     : https://prove2.me/submissions/ebddcac9-d490-4902-8915-668a5bb17f36

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_77.hex_eb.Def_PrettyGoodCriterion_pgmError
import Definitions.hex_79.hex_57.Def_PrettyGoodCriterion_OutputSymmetric
import Definitions.hex_9d.hex_06.Def_PrettyGoodCriterion_codePGM
import Theorems.hex_c0.hex_e6.Thm_PrettyGoodCriterion_lemma_9
import Theorems.hex_89.hex_3e.Thm_PrettyGoodCriterion_lemma_10
import Theorems.hex_57.hex_19.Thm_PrettyGoodCriterion_lemma_11

open scoped ComplexOrder

open PrettyGoodCriterion

namespace T17

open Matrix

/-- Insert a value at coordinate `i`. -/
def join {ι : Type} {n : ℕ} (i : Fin n) (a : ι) (z : {j // j ≠ i} → ι) : Fin n → ι :=
  (Equiv.funSplitAt i ι).symm (a, z)

lemma join_self {ι : Type} {n : ℕ} (i : Fin n) (a : ι) (z : {j // j ≠ i} → ι) : join i a z i = a := by
  simp [join, Equiv.funSplitAt, Equiv.piSplitAt]

lemma join_ne {ι : Type} {n : ℕ} (i : Fin n) (a : ι) (z : {j // j ≠ i} → ι) (j : {j // j ≠ i}) :
    join i a z j = z j := by
  simp [join, Equiv.funSplitAt, Equiv.piSplitAt, j.2]

/-- The partial trace keeping coordinate `i`. -/
noncomputable def ptr {ι : Type} [Fintype ι] {n : ℕ} (i : Fin n) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := Matrix.of fun a b => ∑ z : ({j // j ≠ i} → ι), X (join i a z) (join i b z)
  map_add' X Y := by
    ext a b; simp [Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b; simp [Finset.mul_sum]

lemma ptr_apply {ι : Type} [Fintype ι] {n : ℕ} (i : Fin n) (X : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (a b : ι) : ptr i X a b = ∑ z : ({j // j ≠ i} → ι), X (join i a z) (join i b z) := rfl

lemma ptr_channel {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (i : Fin n) :
    WildeQIT.EntBreaking.IsQuantumChannel (ptr (ι := ι) i) := by
  classical
  refine ⟨?_, ?_⟩
  · intro r X hX
    set K : ({j // j ≠ i} → ι) → Matrix (Fin r × ι) (Fin r × (Fin n → ι)) ℂ :=
      fun z p q => if p.1 = q.1 ∧ q.2 = join i p.2 z then 1 else 0 with hK
    have hEq : QAlgorithms.idTensorSuperop (ptr (ι := ι) i) X =
        ∑ z, K z * X * (K z).conjTranspose := by
      ext p q
      rw [Matrix.sum_apply]
      simp only [QAlgorithms.idTensorSuperop, Matrix.of_apply, ptr_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : ∀ v, (K z * X) p v = X (p.1, join i p.2 z) v := by
        intro v
        rw [Matrix.mul_apply, Finset.sum_eq_single (p.1, join i p.2 z)]
        · simp [hK]
        · intro u _ hu
          simp only [hK]
          rw [if_neg, zero_mul]
          rintro ⟨e1, e2⟩
          exact hu (Prod.ext e1.symm e2)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Matrix.mul_apply, Finset.sum_eq_single (q.1, join i q.2 z)]
      · rw [h1, Matrix.conjTranspose_apply]
        simp [hK]
      · intro v _ hv
        rw [Matrix.conjTranspose_apply]
        simp only [hK]
        rw [if_neg, star_zero, mul_zero]
        rintro ⟨e1, e2⟩
        exact hv (Prod.ext e1.symm e2)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hEq]
    exact Matrix.posSemidef_sum _ (fun z _ => hX.mul_mul_conjTranspose_same (K z))
  · intro X
    unfold Matrix.trace
    simp only [Matrix.diag, ptr_apply]
    rw [← Fintype.sum_prod_type']
    exact (Equiv.funSplitAt i ι).symm.sum_comp (fun w => X w w)

lemma ptr_wordState {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (i : Fin n)
    (σ : Fin 2 → Matrix ι ι ℂ) (hσ : ∀ b, (σ b).trace = 1) (c : Fin n → Fin 2) :
    ptr i (HolevoCQ.wordState σ n c) = σ (c i) := by
  ext a b
  rw [ptr_apply]
  simp only [HolevoCQ.wordState, Matrix.of_apply]
  have hsplit : ∀ z : {j // j ≠ i} → ι, ∀ a b : ι,
      ∏ l, σ (c l) (join i a z l) (join i b z l) =
        σ (c i) a b * ∏ j : {j // j ≠ i}, σ (c j) (z j) (z j) := by
    intro z a b
    rw [Fintype.prod_eq_mul_prod_compl i, join_self, join_self,
      Finset.prod_subtype ({i}ᶜ : Finset (Fin n)) (p := fun j => j ≠ i) (fun x => by simp)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [join_ne, join_ne]
  simp only [hsplit]
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (j : {j // j ≠ i}) (d : ι) => σ (c j) d d)]
  have : ∀ j : {j // j ≠ i}, ∑ d : ι, σ (c j) d d = 1 := fun j => hσ (c j)
  simp only [this, Finset.prod_const_one, mul_one]

lemma wordState_psd {A D : Type} [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ)
    (hS : ∀ a, (S a).PosSemidef) : ∀ (n : ℕ) (u : Fin n → A), (HolevoCQ.wordState S n u).PosSemidef := by
  intro n
  induction n with
  | zero =>
    intro u
    have h : HolevoCQ.wordState S 0 u = 1 := by
      ext i j
      have : i = j := Subsingleton.elim _ _
      subst this
      simp [HolevoCQ.wordState]
    rw [h]; exact PosSemidef.one
  | succ n ih =>
    intro u
    have h : HolevoCQ.wordState S (n + 1) u =
        (Matrix.kroneckerMap (· * ·) (HolevoCQ.wordState S n (fun l => u (Fin.castSucc l)))
          (S (u (Fin.last n)))).submatrix
          (fun a : Fin (n + 1) → D => ((fun l => a (Fin.castSucc l)), a (Fin.last n)))
          (fun a : Fin (n + 1) → D => ((fun l => a (Fin.castSucc l)), a (Fin.last n))) := by
      ext a b
      simp [HolevoCQ.wordState, Matrix.kroneckerMap_apply, Fin.prod_univ_castSucc]
    rw [h]
    exact ((ih _).kronecker (hS _)).submatrix _

lemma wordState_trace {A D : Type} [Fintype D] (S : A → Matrix D D ℂ)
    (hS : ∀ a, (S a).trace = 1) (n : ℕ) (u : Fin n → A) : (HolevoCQ.wordState S n u).trace = 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag, HolevoCQ.wordState, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun l d => S (u l) d d)]
  apply Finset.prod_eq_one
  intro l _
  exact hS (u l)

lemma trace_mul_psd_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have hspec := hB.1.spectral_theorem
  set U := hB.1.eigenvectorUnitary with hU
  set lam := hB.1.eigenvalues with hlam
  have e0 : (A * B).trace = (star (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ) *
      diagonal (RCLike.ofReal ∘ lam)).trace := by
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply]
    rw [show A * ((U : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ lam) * star (U : Matrix ι ι ℂ)) =
      (A * ((U : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ lam))) * star (U : Matrix ι ι ℂ) by
        simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e1 : (A * B).trace = ∑ k, ((lam k : ℝ) : ℂ) *
      (star (fun i => (U : Matrix ι ι ℂ) i k) ⬝ᵥ (A *ᵥ (fun i => (U : Matrix ι ι ℂ) i k))) := by
    rw [e0]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.diag, Matrix.mul_diagonal, Function.comp_apply]
    simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.star_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hc : (RCLike.ofReal (lam k) : ℂ) = ((lam k : ℝ) : ℂ) := rfl
    rw [hc]
    simp only [RCLike.star_def]
    ring
  rw [e1, Complex.re_sum]
  apply Finset.sum_nonneg
  intro k _
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hB.eigenvalues_nonneg k) (hA.re_dotProduct_nonneg _)

lemma invSqrt_herm {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (invSqrt A).IsHermitian := by
  unfold invSqrt
  exact (cfc_predicate (fun t : ℝ => (Real.sqrt t)⁻¹) A : IsSelfAdjoint _)

lemma trace_sandwich {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (A * (invSqrt A * A * invSqrt A)).trace = A.trace := by
  have hH := hA.1
  have hS : invSqrt A = hH.cfc (fun t : ℝ => (Real.sqrt t)⁻¹) := by
    unfold invSqrt; exact hH.cfc_eq _
  set U := hH.eigenvectorUnitary with hU
  set lam := hH.eigenvalues with hlam
  have hspec : A = (U : Matrix ι ι ℂ) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hS' : invSqrt A = (U : Matrix ι ι ℂ) *
      diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ) := by
    rw [hS]; unfold Matrix.IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]; rfl
  have hUU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  set D1 := diagonal (fun i => ((lam i : ℝ) : ℂ)) with hD1
  set D2 := diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) with hD2
  have hprod : A * (invSqrt A * A * invSqrt A) =
      (U : Matrix ι ι ℂ) * (D1 * D2 * D1 * D2) * star (U : Matrix ι ι ℂ) := by
    rw [hS']
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ), hUU, Matrix.one_mul,
      ← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ), hUU, Matrix.one_mul,
      ← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ), hUU, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  conv_rhs => rw [hspec, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [hD1, hD2]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : 0 ≤ lam i := hA.eigenvalues_nonneg i
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; simp
  · have hs : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt h0
    have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    rw [show ((lam i : ℝ) : ℂ) * (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * ((lam i : ℝ) : ℂ) *
        (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) =
        (((lam i * (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹) : ℝ) : ℂ) by push_cast; ring]
    congr 1
    have e : lam i * (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ =
        lam i * lam i / (Real.sqrt (lam i) * Real.sqrt (lam i)) := by
      field_simp
    rw [e, hs, mul_div_assoc, div_self (ne_of_gt h), mul_one]


lemma sum_erase_fin2 (f : Fin 2 → Fin 2 → ℝ) :
    ∑ x, ∑ xh ∈ Finset.univ.erase x, f x xh = f 0 1 + f 1 0 := by
  rw [Fin.sum_univ_two]
  rw [show (Finset.univ.erase (0 : Fin 2)) = {1} from by decide,
    show (Finset.univ.erase (1 : Fin 2)) = {0} from by decide]
  simp

lemma pgm_psd {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (σ : X → Matrix ι ι ℂ) (hσ : ∀ x, (σ x).PosSemidef) (xh : X) : (pgm p σ xh).PosSemidef := by
  unfold pgm
  apply Matrix.PosSemidef.smul _ (Complex.zero_le_real.mpr (hp xh))
  have := (hσ xh).mul_mul_conjTranspose_same (invSqrt (HolevoCQ.avgState σ p))
  rw [(invSqrt_herm _).eq] at this
  exact this

lemma pgmError_nonneg {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (σ : X → Matrix ι ι ℂ) (hσ : ∀ x, (σ x).PosSemidef) :
    0 ≤ pgmError p σ := by
  unfold pgmError
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro xh _
  exact mul_nonneg (hp x) (trace_mul_psd_nonneg (hσ x) (pgm_psd p hp σ hσ xh))

end T17

/-- **Theorem 17 (PGM expected Hamming distance)**, Alrabiah–Guruswami, arXiv:2608.09347 (held
version), p.22 (PDF 24).

For a binary-input output-symmetric cq channel with density outputs `σ₀, σ₁`, a code
`𝒞 ⊆ {0,1}ⁿ` with `|𝒞| ⩾ 2` (standing assumption, p.14), a uniform codeword `c` and the outcome
`ĉ` of the PGM of `𝒞` applied to `σ_c = σ_{c₁} ⊗ ⋯ ⊗ σ_{cₙ}`:
`E[d(ĉ, c)] ⩽ n p_e(σ₀, σ₁)`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Fin 2 → Matrix ι ι ℂ)
    (hσ : ∀ b, QAlgorithms.IsDensityMatrix (σ b)) (hsym : OutputSymmetric σ) {n : ℕ}
    (C : Finset (Fin n → Fin 2)) (hC : 2 ≤ C.card) :
    pgmExpectedDistance σ C ≤ n * pgmBitErrorUniform σ := by
  classical
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
  set q : ℝ := ((C.card : ℝ))⁻¹ with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  set E : Fin n → ℝ := fun i => ∑ c : C, ∑ ch ∈ Finset.univ.filter (fun ch : C => ch.1 i ≠ c.1 i),
      codePrior C c * (codeStates σ C c * codePGM σ C ch).trace.re with hEdef
  have hdist : pgmExpectedDistance σ C = ∑ i, E i := by
    unfold pgmExpectedDistance
    rw [hEdef]
    simp only [Finset.sum_filter]
    have e1 : ∀ c ch : C, ((C.card : ℝ))⁻¹ * (HolevoCQ.wordState σ n c.1 * codePGM σ C ch).trace.re *
        (hammingDist ch.1 c.1 : ℝ) = ∑ i : Fin n, if ch.1 i ≠ c.1 i then
          codePrior C c * (codeStates σ C c * codePGM σ C ch).trace.re else 0 := by
      intro c ch
      simp only [hammingDist]
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · simp [codePrior, codeStates]
      · simp
    simp only [e1]
    rw [Finset.sum_congr rfl (fun c _ => Finset.sum_comm)]
    exact Finset.sum_comm
  have hpe0 : 0 ≤ pgmBitErrorUniform σ := by
    unfold pgmBitErrorUniform pgmBitError
    apply T17.pgmError_nonneg
    · intro b; fin_cases b <;> simp [binPrior] <;> norm_num
    · exact fun b => (hσ b).1
  have hE : ∀ i, E i ≤ pgmBitErrorUniform σ := by
    intro i
    have h9 := (lemma_9 σ hσ C hC i).2.2
    rw [hEdef]; simp only []
    rw [h9]
    set π := pushPrior (codePrior C) (fun c : C => c.1 i) with hπ
    set ω := pushState (codePrior C) (codeStates σ C) (fun c : C => c.1 i) with hω
    have hπ0 : ∀ b, 0 ≤ π b := by
      intro b; rw [hπ]; unfold pushPrior
      exact Finset.sum_nonneg (fun c _ => by unfold codePrior; positivity)
    have hπsum : ∑ b, π b = 1 := by
      rw [hπ]; unfold pushPrior
      rw [Finset.sum_fiberwise (Finset.univ) (fun c : C => c.1 i) (codePrior C)]
      unfold codePrior
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp
    by_cases hpos : 0 < π 0 ∧ 0 < π 1
    · have hπpos : ∀ b, 0 < π b := by
        intro b; fin_cases b
        · exact hpos.1
        · exact hpos.2
      have hωdef : ∀ b, ω b = ((π b : ℂ))⁻¹ • ∑ c ∈ Finset.univ.filter (fun c : C => c.1 i = b),
          ((codePrior C c : ℝ) : ℂ) • HolevoCQ.wordState σ n c.1 := fun b => rfl
      have hωdens : ∀ b, QAlgorithms.IsDensityMatrix (ω b) := by
        intro b
        refine ⟨?_, ?_⟩
        · rw [hωdef]
          have hinv : (0 : ℂ) ≤ ((π b : ℂ))⁻¹ := by
            rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr (hπ0 b))
          apply Matrix.PosSemidef.smul _ hinv
          exact Matrix.posSemidef_sum _ (fun c _ => (T17.wordState_psd σ (fun b => (hσ b).1) n c.1).smul
            (Complex.zero_le_real.mpr (by unfold codePrior; positivity)))
        · rw [hωdef, Matrix.trace_smul, Matrix.trace_sum]
          simp only [Matrix.trace_smul, T17.wordState_trace σ (fun b => (hσ b).2), smul_eq_mul, mul_one]
          have : ∑ c ∈ Finset.univ.filter (fun c : C => c.1 i = b), ((codePrior C c : ℝ) : ℂ) =
              ((π b : ℝ) : ℂ) := by
            rw [hπ]; unfold pushPrior; push_cast; rfl
          rw [this]
          exact inv_mul_cancel₀ (by exact_mod_cast (hπpos b).ne')
      have hNω : ∀ b, T17.ptr i (ω b) = σ b := by
        intro b
        rw [hωdef, map_smul, map_sum]
        have hterm : ∀ c ∈ Finset.univ.filter (fun c : C => c.1 i = b),
            T17.ptr i (((codePrior C c : ℝ) : ℂ) • HolevoCQ.wordState σ n c.1) =
              ((codePrior C c : ℝ) : ℂ) • σ b := by
          intro c hc
          rw [map_smul, T17.ptr_wordState i σ (fun b => (hσ b).2), (Finset.mem_filter.mp hc).2]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, smul_smul]
        have : ∑ c ∈ Finset.univ.filter (fun c : C => c.1 i = b), ((codePrior C c : ℝ) : ℂ) =
            ((π b : ℝ) : ℂ) := by
          rw [hπ]; unfold pushPrior; push_cast; rfl
        rw [this, inv_mul_cancel₀ (by exact_mod_cast (hπpos b).ne'), one_smul]
      have h10 := lemma_10 π ω hπ0 hπsum hωdens (T17.ptr i) (T17.ptr_channel i)
      have hfun : (fun b => T17.ptr i (ω b)) = σ := funext hNω
      rw [hfun] at h10
      have hbin : π = binPrior (π 1) := by
        funext b; fin_cases b
        · simp only [binPrior]
          have := hπsum; rw [Fin.sum_univ_two] at this
          show π 0 = ![1 - π 1, π 1] 0
          simp; linarith
        · simp [binPrior]
      have hγ : π 1 ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨hπ0 1, ?_⟩
        have := hπsum; rw [Fin.sum_univ_two] at this
        linarith [hπ0 0]
      have h11 := lemma_11 σ hσ hsym
      calc pgmError π ω ≤ pgmError π σ := h10
        _ = pgmBitError (π 1) σ := by rw [hbin]; rfl
        _ ≤ pgmBitError (1 / 2) σ := h11.1 _ hγ
        _ = pgmBitErrorUniform σ := h11.2
    · have hzero : pgmError π ω = 0 := by
        unfold pgmError
        rw [T17.sum_erase_fin2 (fun x xh => π x * (ω x * pgm π ω xh).trace.re)]
        have hcase : π 0 = 0 ∨ π 1 = 0 := by
          by_contra h
          push Not at h
          exact hpos ⟨lt_of_le_of_ne (hπ0 0) (Ne.symm h.1), lt_of_le_of_ne (hπ0 1) (Ne.symm h.2)⟩
        rcases hcase with h0 | h0
        · have hp0 : pgm π ω 0 = 0 := by unfold pgm; rw [h0]; simp
          simp [h0, hp0]
        · have hp1 : pgm π ω 1 = 0 := by unfold pgm; rw [h0]; simp
          simp [h0, hp1]
      rw [hzero]; exact hpe0
  rw [hdist]
  calc ∑ i, E i ≤ ∑ _i : Fin n, pgmBitErrorUniform σ := Finset.sum_le_sum (fun i _ => hE i)
    _ = n * pgmBitErrorUniform σ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
