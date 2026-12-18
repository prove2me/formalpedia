-- Prove2me | solution 1 for QAdviceGoodCodes.claim_7_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:04:19.561723+00:00
-- url     : https://prove2.me/submissions/f5b2c04b-a7d8-4596-a4c3-ff5efbecdce4

import Mathlib
import Definitions.hex_03.hex_78.Def_QAdviceGoodCodes_QueryModel

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix

section seq

variable {X : Type} [Fintype X] [DecidableEq X]

/-- the prefix set `{T j : j < i}` -/
def pre {m : ℕ} (T : Fin m → X) (i : Fin m) : Finset X :=
  (Finset.univ.filter fun j : Fin m => j < i).image T

lemma mem_pre {m : ℕ} (T : Fin m → X) (i : Fin m) (x : X) :
    x ∈ pre T i ↔ ∃ j, j < i ∧ T j = x := by
  simp [pre]

lemma pre_snoc_castSucc {m : ℕ} (T' : Fin m → X) (y : X) (i : Fin m) :
    pre (Fin.snoc T' y : Fin (m + 1) → X) (Fin.castSucc i) = pre T' i := by
  ext x
  rw [mem_pre, mem_pre]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hj)
    refine ⟨j', ?_, ?_⟩
    · exact Fin.castSucc_lt_castSucc_iff.1 hj
    · rw [Fin.snoc_castSucc]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Fin.castSucc j, ?_, Fin.snoc_castSucc (α := fun _ => X) _ _ _⟩
    rw [Fin.lt_def] at hj ⊢; simpa using hj

lemma pre_snoc_last {m : ℕ} (T' : Fin m → X) (y : X) :
    pre (Fin.snoc T' y : Fin (m + 1) → X) (Fin.last m) = Finset.univ.image T' := by
  ext x
  rw [mem_pre]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hj)
    exact ⟨j', by rw [Fin.snoc_castSucc]⟩
  · rintro ⟨j, rfl⟩
    refine ⟨Fin.castSucc j, Fin.castSucc_lt_last j, Fin.snoc_castSucc (α := fun _ => X) _ _ _⟩

lemma sum_snoc {m : ℕ} (F : (Fin (m + 1) → X) → ℝ) :
    ∑ T : Fin (m + 1) → X, F T = ∑ T' : Fin m → X, ∑ y : X, F (Fin.snoc T' y) := by
  rw [← (Fin.snocEquiv (fun _ => X)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma prod_snoc {m : ℕ} (r : Finset X → X → ℝ) (T' : Fin m → X) (y : X) :
    ∏ i : Fin (m + 1), r (pre (Fin.snoc T' y : Fin (m + 1) → X) i) ((Fin.snoc T' y : Fin (m + 1) → X) i) =
      (∏ i : Fin m, r (pre T' i) (T' i)) * r (Finset.univ.image T') y := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [pre_snoc_castSucc, Fin.snoc_castSucc]
  · rw [pre_snoc_last, Fin.snoc_last]

lemma seq_upper (r : Finset X → X → ℝ) (hr0 : ∀ Δ x, 0 ≤ r Δ x) (hr1 : ∀ Δ, ∑ x, r Δ x ≤ 1) :
    ∀ m : ℕ, ∑ T : Fin m → X, ∏ i, r (pre T i) (T i) ≤ 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_snoc]
    simp_rw [prod_snoc]
    calc ∑ T' : Fin m → X, ∑ y, (∏ i : Fin m, r (pre T' i) (T' i)) * r (Finset.univ.image T') y
        = ∑ T' : Fin m → X, (∏ i : Fin m, r (pre T' i) (T' i)) * ∑ y, r (Finset.univ.image T') y := by
          apply Finset.sum_congr rfl; intro T' _; rw [Finset.mul_sum]
      _ ≤ ∑ T' : Fin m → X, (∏ i : Fin m, r (pre T' i) (T' i)) * 1 := by
          apply Finset.sum_le_sum; intro T' _
          apply mul_le_mul_of_nonneg_left (hr1 _)
          exact Finset.prod_nonneg (fun i _ => hr0 _ _)
      _ ≤ 1 := by simpa using ih

/-- the "good" event: every entry is a new point of `R` -/
def goodT {m : ℕ} (R : Finset X) (T : Fin m → X) : Prop := ∀ i, T i ∈ R ∧ T i ∉ pre T i

instance {m : ℕ} (R : Finset X) (T : Fin m → X) : Decidable (goodT R T) := by
  unfold goodT; infer_instance

lemma goodT_snoc {m : ℕ} (R : Finset X) (T' : Fin m → X) (y : X) :
    goodT R (Fin.snoc T' y : Fin (m + 1) → X) ↔ goodT R T' ∧ y ∈ R ∧ y ∉ Finset.univ.image T' := by
  unfold goodT
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h (Fin.castSucc i)
      rwa [pre_snoc_castSucc, Fin.snoc_castSucc] at this
    · have := h (Fin.last m)
      rwa [pre_snoc_last, Fin.snoc_last] at this
  · rintro ⟨h1, h2, h3⟩ i
    induction i using Fin.lastCases with
    | last => rw [pre_snoc_last, Fin.snoc_last]; exact ⟨h2, h3⟩
    | cast i => rw [pre_snoc_castSucc, Fin.snoc_castSucc]; exact h1 i

lemma goodT_card {m : ℕ} (R : Finset X) (T : Fin m → X) (h : goodT R T) :
    Finset.univ.image T ⊆ R ∧ (Finset.univ.image T).card ≤ m := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (h i).1
  · exact (Finset.card_image_le).trans (by simp)

lemma goodT_inj {m : ℕ} (R : Finset X) (T : Fin m → X) (h : goodT R T) : Function.Injective T := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h j).2 ((mem_pre T j (T j)).2 ⟨i, hlt, hij⟩)
  · exact (h i).2 ((mem_pre T i (T i)).2 ⟨j, hlt, hij.symm⟩)

lemma seq_lower (r : Finset X → X → ℝ) (hr0 : ∀ Δ x, 0 ≤ r Δ x) (R : Finset X) (c : ℝ)
    (hc : 0 ≤ c) (ℓ : ℕ) (hrc : ∀ Δ ⊆ R, Δ.card < ℓ → c ≤ ∑ x ∈ R \ Δ, r Δ x) :
    ∀ m : ℕ, m ≤ ℓ → c ^ m ≤ ∑ T : Fin m → X, (if goodT R T then ∏ i, r (pre T i) (T i) else 0) := by
  intro m
  induction m with
  | zero => intro _; simp [goodT]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    rw [sum_snoc]
    simp_rw [goodT_snoc, prod_snoc]
    have key : ∀ T' : Fin m → X,
        (if goodT R T' then ∏ i, r (pre T' i) (T' i) else 0) * c ≤
          ∑ y, (if goodT R T' ∧ y ∈ R ∧ y ∉ Finset.univ.image T' then
            (∏ i : Fin m, r (pre T' i) (T' i)) * r (Finset.univ.image T') y else 0) := by
      intro T'
      by_cases hg : goodT R T'
      · rw [if_pos hg]
        obtain ⟨hsub, hcard⟩ := goodT_card R T' hg
        have hc' := hrc _ hsub (by omega)
        have hP : 0 ≤ ∏ i, r (pre T' i) (T' i) := Finset.prod_nonneg (fun i _ => hr0 _ _)
        calc (∏ i, r (pre T' i) (T' i)) * c
            ≤ (∏ i, r (pre T' i) (T' i)) * ∑ x ∈ R \ Finset.univ.image T', r (Finset.univ.image T') x :=
              mul_le_mul_of_nonneg_left hc' hP
          _ = ∑ y, (if goodT R T' ∧ y ∈ R ∧ y ∉ Finset.univ.image T' then
                (∏ i : Fin m, r (pre T' i) (T' i)) * r (Finset.univ.image T') y else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_filter]
              apply Finset.sum_congr
              · ext y; simp [Finset.mem_sdiff, hg]
              · intro y _; rfl
      · rw [if_neg hg, zero_mul]
        apply Finset.sum_nonneg
        intro y _
        rw [if_neg (by tauto)]
    calc c ^ (m + 1) = c ^ m * c := pow_succ _ _
      _ ≤ (∑ T' : Fin m → X, (if goodT R T' then ∏ i, r (pre T' i) (T' i) else 0)) * c :=
          mul_le_mul_of_nonneg_right ih' hc
      _ = ∑ T' : Fin m → X, (if goodT R T' then ∏ i, r (pre T' i) (T' i) else 0) * c := by
          rw [Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum (fun T' _ => key T')

end seq

section quantum

open ClonableQMASep.Main

variable {X R W : Type} [Fintype X] [Fintype R] [Fintype W] [DecidableEq X] [DecidableEq R]
  [DecidableEq W] [AddCommGroup R]

lemma re_star_mul (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re]

lemma sum_normSq_eq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ∑ p, Complex.normSq (v p) = (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul]

lemma normSq_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ p, Complex.normSq ((U *ᵥ v) p) = ∑ p, Complex.normSq (v p) := by
  rw [sum_normSq_eq, sum_normSq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  have : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hU
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [this, Matrix.one_mulVec]

lemma normSq_oracleApply (f : X → R) (ψ : X × R × W → ℂ) :
    ∑ p, Complex.normSq (oracleApply f ψ p) = ∑ p, Complex.normSq (ψ p) := by
  let e : X × R × W ≃ X × R × W :=
    { toFun := fun p => (p.1, p.2.1 - f p.1, p.2.2)
      invFun := fun p => (p.1, p.2.1 + f p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact e.sum_comp (fun q => Complex.normSq (ψ q))

lemma stepState_norm (A : QueryAlgo X R W) (f : X → R) (ψ₀ : X × R × W → ℂ) :
    ∀ k, ∑ p, Complex.normSq (stepState A f ψ₀ k p) = ∑ p, Complex.normSq (ψ₀ p) := by
  intro k
  induction k with
  | zero =>
    simp only [stepState]
    exact normSq_unitary _ (A.unitary 0) _
  | succ k ih =>
    simp only [stepState]
    split_ifs with h
    · rw [normSq_unitary _ (A.unitary _) _, normSq_oracleApply, ih]
    · exact ih

lemma qw_single_sum (φ : X × R × W → ℂ) :
    ∑ pt : X, queryWeight {pt} φ = ∑ p, Complex.normSq (φ p) := by
  classical
  simp only [queryWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single p.1]
  · rw [if_pos (Set.mem_singleton _)]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Set.mem_singleton_iff.1 h).symm
  · simp

lemma qw_finset (F : Finset X) (φ : X × R × W → ℂ) :
    ∑ pt ∈ F, queryWeight {pt} φ = queryWeight (↑F : Set X) φ := by
  classical
  simp only [queryWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1 ∈ F
  · rw [Finset.sum_eq_single p.1]
    · rw [if_pos (Set.mem_singleton _), if_pos (Finset.mem_coe.2 hp)]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Set.mem_singleton_iff.1 h).symm
    · intro h; exact absurd hp h
  · rw [if_neg (fun h => hp (Finset.mem_coe.1 h))]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro h
    rw [Set.mem_singleton_iff] at h
    rw [h] at hp
    exact hp hb

lemma qw_nonneg (S : Set X) (φ : X × R × W → ℂ) : 0 ≤ queryWeight S φ := by
  classical
  simp only [queryWeight]
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_rfl

end quantum

open QAdviceGoodCodes ClonableQMASep.Main

/-- **Claim 7.2 (proof of Lemma 7.1)** (arXiv:2602.09385v2, p. 24). Let `ℬ` make `Q ≥ 1` queries
with `t`-bit classical advice `z_O` (a function of the oracle), let `𝒜_1(z_O)` sample
`x ← {0,1}^λ` and run `ℬ(z_O, x)`, and let `p > 0`. There is one algorithm `Guesser` which makes
no queries such that whenever `SmallSet_H` does not occur, for all `ℓ ≤ 2^{λ/2}`, `Guesser`
outputs a list of `ℓ` distinct points from `R_{C_λ,H}` with probability at least
`2^{−t} · (1/(256p(λ)²Q(λ)²))^ℓ` (one guesser for each `ℓ`, the same for every `H`). -/
theorem solution {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (B : InputQueryAlg (Xc lam) (ZMod 2) ((Fin t → Bool) × (Fin lam → Bool)) Aux
      (Word (Fin (qOf lam)) lam (ZMod (qOf lam))))
    (z : (Xc lam → Bool) → (Fin t → Bool)) (p : ℝ) (hp : 0 < p) (hQ : 1 ≤ B.alg.T) :
    ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (2 : ℝ) ^ ((lam : ℝ) / 2) → ∃ D : (Fin ℓ → Xc lam) → ℝ, IsSubDist D ∧
      ∀ H : Hash lam, ¬ SmallSet B z p B.alg.T H →
        ((2 : ℝ) ^ t)⁻¹ * (1 / (256 * p ^ 2 * (B.alg.T : ℝ) ^ 2)) ^ ℓ ≤
          guessSuccQ (qOf lam) lam D H := by
  classical
  intro ℓ hℓ
  set T := B.alg.T with hTdef
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hL0 : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
  -- the indicator oracle of a finite list
  let indO : Finset (Xc lam) → Xc lam → ZMod 2 := fun Δ y => if y ∈ Δ then 1 else 0
  -- one Guesser round: random `x`, random query index `j`, oracle `𝟙_Δ`, measure the query
  let r : (Fin t → Bool) → Finset (Xc lam) → Xc lam → ℝ := fun w Δ pt =>
    (1 / (T : ℝ)) * ((2 : ℝ) ^ lam)⁻¹ *
      ∑ j ∈ Finset.range T, ∑ x : Fin lam → Bool, B.qmass (indO Δ) (w, x) j {pt}
  have hr0 : ∀ w Δ pt, 0 ≤ r w Δ pt := by
    intro w Δ pt
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro j _
    apply Finset.sum_nonneg; intro x _
    exact qw_nonneg _ _
  have hswap : ∀ w Δ (F : Finset (Xc lam)), ∑ pt ∈ F, r w Δ pt =
      (1 / (T : ℝ)) * ((2 : ℝ) ^ lam)⁻¹ *
        ∑ j ∈ Finset.range T, ∑ x : Fin lam → Bool, B.qmass (indO Δ) (w, x) j (↑F : Set (Xc lam)) := by
    intro w Δ F
    simp only [r]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact qw_finset F _
  have hr1 : ∀ w Δ, ∑ pt, r w Δ pt ≤ 1 := by
    intro w Δ
    have h1 : ∀ j x, ∑ pt, B.qmass (indO Δ) (w, x) j {pt} = 1 := by
      intro j x
      simp only [InputQueryAlg.qmass]
      rw [qw_single_sum, stepState_norm]
      simp only [InputQueryAlg.init]
      rw [Finset.sum_eq_single (B.x₀, 0, ((w, x), B.a₀))]
      · rw [if_pos rfl, Complex.normSq_one]
      · intro b _ hb; rw [if_neg hb, Complex.normSq_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have e : ∑ pt, r w Δ pt = 1 := by
      simp only [r]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ j ∈ Finset.range T, ∑ pt, ∑ x : Fin lam → Bool, B.qmass (indO Δ) (w, x) j {pt} =
          (2 : ℝ) ^ lam := by
        intro j _
        rw [Finset.sum_comm]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    linarith
  -- the Guesser's output distribution (advice guessed uniformly)
  let D : (Fin ℓ → Xc lam) → ℝ := fun Tu =>
    ∑ w : Fin t → Bool, ((2 : ℝ) ^ t)⁻¹ * ∏ i, r w (pre Tu i) (Tu i)
  have hD0 : ∀ Tu, 0 ≤ D Tu := fun Tu =>
    Finset.sum_nonneg (fun w _ => mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun i _ => hr0 _ _ _)))
  refine ⟨D, ⟨hD0, ?_⟩, ?_⟩
  · -- sub-distribution
    have hcard : (Fintype.card (Fin t → Bool) : ℝ) = (2 : ℝ) ^ t := by
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc ∑ Tu, D Tu = ∑ w : Fin t → Bool, ((2 : ℝ) ^ t)⁻¹ * ∑ Tu : Fin ℓ → Xc lam,
          ∏ i, r w (pre Tu i) (Tu i) := by
          simp only [D]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _; rw [Finset.mul_sum]
      _ ≤ ∑ w : Fin t → Bool, ((2 : ℝ) ^ t)⁻¹ * 1 := by
          apply Finset.sum_le_sum; intro w _
          exact mul_le_mul_of_nonneg_left (seq_upper (r w) (hr0 w) (hr1 w) ℓ) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
          field_simp
  · intro H hH
    set w₀ := z (cissOracle lam H Set.univ) with hw₀
    let Rf : Finset (Xc lam) := Finset.univ.filter
      (fun y : Xc lam => (pad y.1, y.2) ∈ codeRel (codeFam lam) H)
    set c : ℝ := 1 / (256 * p ^ 2 * (T : ℝ) ^ 2) with hc
    have hc0 : 0 ≤ c := by positivity
    -- oracle identities for a list of valid points
    have horc : ∀ Δ ⊆ Rf, toZ2 (cissOracle lam H (↑Δ : Set (Xc lam))) = indO Δ := by
      intro Δ hΔ
      funext y
      simp only [toZ2, cissOracle, cissOracleQ, indO]
      by_cases hy : y ∈ Δ
      · have hv := hΔ hy
        simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp [hy, hv]
      · simp [hy]
    have hdiff : ∀ Δ ⊆ Rf, diffSet lam H (↑Δ : Set (Xc lam)) = (↑(Rf \ Δ) : Set (Xc lam)) := by
      intro Δ hΔ
      ext y
      simp only [diffSet, cissOracle, cissOracleQ, Set.mem_setOf_eq, Finset.coe_sdiff,
        Set.mem_diff, Finset.mem_coe, Rf, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_univ, and_true]
      by_cases hv : (pad y.1, y.2) ∈ codeRel (codeFam lam) H <;> by_cases hy : y ∈ Δ <;> simp [hv, hy]
    -- each round finds a new valid point with probability at least `c`
    have hrc : ∀ Δ ⊆ Rf, Δ.card < ℓ → c ≤ ∑ x ∈ Rf \ Δ, r w₀ Δ x := by
      intro Δ hΔ hcard
      have hmass : 1 / (256 * p ^ 2 * (T : ℝ)) < massA1 B z H (↑Δ : Set (Xc lam)) := by
        by_contra hcon
        push Not at hcon
        apply hH
        refine ⟨Δ, ?_, hcon⟩
        have : (Δ.card : ℝ) < ℓ := by exact_mod_cast hcard
        linarith
      rw [hswap]
      have hm : massA1 B z H (↑Δ : Set (Xc lam)) = ((2 : ℝ) ^ lam)⁻¹ *
          ∑ j ∈ Finset.range T, ∑ x : Fin lam → Bool,
            B.qmass (indO Δ) (w₀, x) j (↑(Rf \ Δ) : Set (Xc lam)) := by
        simp only [massA1, InputQueryAlg.totalMass]
        rw [horc Δ hΔ, hdiff Δ hΔ, Finset.sum_comm]
      rw [mul_assoc, ← hm]
      rw [hc]
      have : 1 / (256 * p ^ 2 * (T : ℝ) ^ 2) = (1 / (T : ℝ)) * (1 / (256 * p ^ 2 * (T : ℝ))) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hmass.le (by positivity)
    have hlow := seq_lower (r w₀) (hr0 w₀) Rf c hc0 ℓ hrc ℓ le_rfl
    calc ((2 : ℝ) ^ t)⁻¹ * c ^ ℓ
        ≤ ((2 : ℝ) ^ t)⁻¹ * ∑ Tu : Fin ℓ → Xc lam,
            (if goodT Rf Tu then ∏ i, r w₀ (pre Tu i) (Tu i) else 0) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = ∑ Tu : Fin ℓ → Xc lam,
            (if goodT Rf Tu then ((2 : ℝ) ^ t)⁻¹ * ∏ i, r w₀ (pre Tu i) (Tu i) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro Tu _
          split_ifs <;> simp
      _ ≤ guessSuccQ (qOf lam) lam D H := by
          unfold guessSuccQ
          apply Finset.sum_le_sum
          intro Tu _
          by_cases hg : goodT Rf Tu
          · have hval : ValidTupleQ (qOf lam) lam H Tu := by
              refine ⟨goodT_inj Rf Tu hg, fun i => ?_⟩
              have := (hg i).1
              simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            rw [if_pos hg, if_pos hval]
            exact Finset.single_le_sum (f := fun w => ((2 : ℝ) ^ t)⁻¹ * ∏ i, r w (pre Tu i) (Tu i))
              (fun w _ => mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hr0 _ _ _)))
              (Finset.mem_univ w₀)
          · rw [if_neg hg]
            split_ifs
            · exact hD0 Tu
            · exact le_rfl
