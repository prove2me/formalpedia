-- Prove2me | solution 1 for ChoiAlmostIID.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:27:59.755042+00:00
-- url     : https://prove2.me/submissions/d9d0510f-95c8-4515-b184-096784823dfe

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal InnerProductSpace

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace L2

variable {a c : Type} [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c]

noncomputable def phiM (X : Matrix c a ℂ) : EuclideanSpace ℂ (c × a) :=
  WithLp.toLp 2 (fun p => ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * X p.1 p.2)

noncomputable def psiM (e : EuclideanSpace ℂ (c × a)) : Matrix c a ℂ :=
  Matrix.of fun y x => ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) * e.ofLp (y, x)

lemma sqrt_card_ne_zero' [Nonempty a] : ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt (Fintype.card a) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact_mod_cast this.ne'

lemma psiM_phiM [Nonempty a] (X : Matrix c a ℂ) : psiM (phiM X) = X := by
  ext y x
  simp only [psiM, phiM, Matrix.of_apply, WithLp.ofLp_toLp]
  rw [← mul_assoc, mul_inv_cancel₀ sqrt_card_ne_zero', one_mul]

lemma phiM_psiM [Nonempty a] (e : EuclideanSpace ℂ (c × a)) : phiM (psiM e) = e := by
  ext p
  simp only [psiM, phiM, Matrix.of_apply, WithLp.ofLp_toLp]
  rw [← mul_assoc, inv_mul_cancel₀ sqrt_card_ne_zero', one_mul]

lemma inner_phiM [Nonempty a] (X Y : Matrix c a ℂ) : ⟪phiM X, phiM Y⟫_ℂ = nHS X Y := by
  rw [phiM, phiM, EuclideanSpace.inner_toLp_toLp]
  simp only [nHS, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Pi.star_apply, star_mul', Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hs : ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹) = ((Fintype.card a : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  rw [← hs]
  ring

lemma psiM_sum {ι : Type} [Fintype ι] (k : ι → ℂ) (e : ι → EuclideanSpace ℂ (c × a)) :
    psiM (∑ i, k i • e i) = ∑ i, k i • psiM (e i) := by
  ext y x
  simp only [psiM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A single-site `nHS`-orthonormal basis containing the isometry `V`. -/
lemma single_basis [Nonempty a] [Nonempty c] (V : Matrix c a ℂ) (hV : IsIsometry V)
    (i0 : c × a) :
    ∃ B : c × a → Matrix c a ℂ, B i0 = V ∧ (∀ i j, nHS (B i) (B j) = if i = j then 1 else 0) ∧
      ∀ X, X = ∑ i, nHS (B i) X • B i := by
  classical
  have hVV : nHS V V = 1 := by
    simp only [nHS]
    rw [hV, Matrix.trace_one]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  have hon : Orthonormal ℂ (({i0} : Set (c × a)).domRestrict (fun _ => phiM V)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    rw [if_pos hij]
    show ⟪phiM V, phiM V⟫_ℂ = 1
    rw [inner_phiM, hVV]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (c × a)) (ι := c × a) (by rw [finrank_euclideanSpace]) hon
  refine ⟨fun i => psiM (b i), ?_, ?_, ?_⟩
  · show psiM (b i0) = V
    rw [hb i0 (Set.mem_singleton i0)]
    exact psiM_phiM V
  · intro i j
    rw [← inner_phiM, phiM_psiM, phiM_psiM]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · intro X
    have h1 := b.sum_repr' (phiM X)
    have h2 : ∀ i, ⟪b i, phiM X⟫_ℂ = nHS (psiM (b i)) X := by
      intro i
      rw [← inner_phiM, phiM_psiM]
    conv_lhs => rw [← psiM_phiM X, ← h1]
    rw [psiM_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h2 i]

/-- The normalized Hilbert-Schmidt product of tensor products factorizes. -/
lemma nHS_piTensor {n : ℕ} (M M' : Fin n → Matrix c a ℂ) :
    nHS (piTensor M) (piTensor M') = ∏ i, nHS (M i) (M' i) := by
  simp only [nHS, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    piTensor, Matrix.of_apply, star_prod]
  simp only [← Finset.prod_mul_distrib]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e1 : ∀ x : Fin n → a, ∑ y : Fin n → c, ∏ i, star (M i (y i) (x i)) * M' i (y i) (x i) =
      ∏ i, ∑ y : c, star (M i y (x i)) * M' i y (x i) := fun x =>
    (Fintype.prod_sum (fun i y => star (M i y (x i)) * M' i y (x i))).symm
  simp only [e1]
  rw [← Fintype.prod_sum (fun i x => ∑ y : c, star (M i y x) * M' i y x)]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]

lemma prod_ite_eq_fun {n : ℕ} {α : Type} [DecidableEq α] (f g : Fin n → α) :
    ∏ i, (if f i = g i then (1 : ℂ) else 0) = if f = g then 1 else 0 := by
  by_cases h : f = g
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Counting subsets by size. -/
lemma sum_card_le {n r : ℕ} (g : ℕ → ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ r), g S.card =
      ∑ j ∈ Finset.range (r + 1), n.choose j * g j := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S.card ≤ r)) (t := Finset.range (r + 1)) (g := fun S => S.card)
    (fun S hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ r := by have := Finset.mem_range.mp hj; omega
  rw [Finset.sum_congr rfl (fun S hS => by
      rw [(Finset.mem_filter.mp hS).2] : ∀ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => S.card ≤ r)).filter (fun S => S.card = j), g S.card = g j)]
  rw [Finset.sum_const, smul_eq_mul]
  congr 1
  have : ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ r)).filter
      (fun S => S.card = j) = Finset.powersetCard j Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma count_le (n r D : ℕ) (hr : r ≤ n) (hD : 1 ≤ D) :
    ∑ j ∈ Finset.range (r + 1), n.choose j * (D - 1) ^ j ≤ n.choose r * D ^ r := by
  have hD' : D = (D - 1) + 1 := by omega
  conv_rhs => rw [hD', add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ r := by have := Finset.mem_range.mp hj; omega
  rw [one_pow, mul_one]
  have h1 : n.choose r * r.choose j = n.choose j * (n - j).choose (r - j) :=
    Nat.choose_mul (n := n) hj'
  have h2 : 1 ≤ (n - j).choose (r - j) := Nat.choose_pos (by omega)
  calc n.choose j * (D - 1) ^ j ≤ n.choose j * (n - j).choose (r - j) * (D - 1) ^ j := by
        apply Nat.mul_le_mul_right
        exact Nat.le_mul_of_pos_right _ h2
    _ = n.choose r * ((D - 1) ^ j * r.choose j) := by rw [← h1]; ring


lemma piTensor_sum' {n : ℕ} {ι : Type} [Fintype ι] (G : Fin n → ι → Matrix c a ℂ) :
    ∑ L : Fin n → ι, piTensor (fun i => G i (L i)) = piTensor (fun i => ∑ l, G i l) := by
  ext y x
  simp only [Matrix.sum_apply, piTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma piTensor_smul {n : ℕ} (k : Fin n → ℂ) (A : Fin n → Matrix c a ℂ) :
    piTensor (fun i => k i • A i) = (∏ i, k i) • piTensor A := by
  ext y x
  simp only [piTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma piTensor_single_rect {n : ℕ} (u : Fin n → c) (v : Fin n → a) :
    piTensor (fun i => (Matrix.single (u i) (v i) (1 : ℂ) : Matrix c a ℂ)) =
      Matrix.single u v 1 := by
  ext y x
  simp only [piTensor, Matrix.of_apply, Matrix.single_apply]
  by_cases h : u = y ∧ v = x
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    have : ∃ i, ¬ (u i = y i ∧ v i = x i) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Products of a single-site basis span all operators on `k` sites. -/
lemma prod_expand (B : c × a → Matrix c a ℂ) (hB : ∀ X, X = ∑ i, nHS (B i) X • B i) (k : ℕ)
    (L : Matrix (Fin k → c) (Fin k → a) ℂ) :
    L ∈ Submodule.span ℂ (Set.range (fun σ : Fin k → c × a => piTensor (fun l => B (σ l)))) := by
  have hL : L = ∑ y, ∑ x, L y x • (Matrix.single y x (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single L]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hL]
  refine Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  rw [← piTensor_single_rect y x]
  have h1 : (fun l => (Matrix.single (y l) (x l) (1 : ℂ) : Matrix c a ℂ)) =
      fun l => ∑ i, nHS (B i) (Matrix.single (y l) (x l) (1 : ℂ)) • B i :=
    funext fun l => hB _
  rw [h1, ← piTensor_sum']
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [piTensor_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

/-- Positions of the two blocks of the site splitting. -/
def idx1 {n m k : ℕ} (h : n = m + k) (j : Fin m) : Fin n := (finCongr h).symm (Fin.castAdd k j)

def idx2 {n m k : ℕ} (h : n = m + k) (l : Fin k) : Fin n := (finCongr h).symm (Fin.natAdd m l)

lemma idx1_injective {n m k : ℕ} (h : n = m + k) : Function.Injective (idx1 h) := by
  intro j j' hj
  have := (finCongr h).symm.injective hj
  exact Fin.castAdd_injective _ _ this

lemma prod_splitAt {n m r : ℕ} (h : n = m + r) (F : Fin n → ℂ) :
    ∏ i, F i = (∏ j, F (idx1 h j)) * ∏ k, F (idx2 h k) := by
  subst h
  rw [Fin.prod_univ_add]
  rfl

lemma permConj_rect_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → c) (Fin n → a) ℂ)
    (y : Fin n → c) (x : Fin n → a) :
    (permMat (c := c) π * X * (permMat (c := a) π)ᴴ) y x = X (y ∘ π) (x ∘ π) := by
  simp [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_mul, mul_ite,
    Finset.sum_ite_eq']

/-- A tensor product with `V` on the positions `π(idx1 j)` is a defect operator. -/
lemma perm_tensor_eq {n m k : ℕ} (h : n = m + k) (π : Equiv.Perm (Fin n))
    (M : Fin n → Matrix c a ℂ) (V : Matrix c a ℂ) (hV : ∀ j, M (π (idx1 h j)) = V) :
    piTensor M = permMat (c := c) π * (Matrix.of (fun y x =>
        (∏ i, V ((splitAt h c y).1 i) ((splitAt h a x).1 i)) *
          (piTensor (fun l => M (π (idx2 h l)))) (splitAt h c y).2 (splitAt h a x).2) :
        Matrix (Fin n → c) (Fin n → a) ℂ) * (permMat (c := a) π)ᴴ := by
  ext y x
  rw [permConj_rect_apply]
  simp only [Matrix.of_apply, piTensor]
  rw [← Equiv.prod_comp π (fun i => M i (y i) (x i))]
  rw [prod_splitAt h (fun i => M (π i) (y (π i)) (x (π i)))]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  show M (π (idx1 h j)) (y (π (idx1 h j))) (x (π (idx1 h j))) =
    V (y (π (idx1 h j))) (x (π (idx1 h j)))
  rw [hV j]

lemma exists_perm_avoid {n m k : ℕ} (h : n = m + k) (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∃ π : Equiv.Perm (Fin n), ∀ j, π (idx1 h j) ∉ S := by
  classical
  let P : Finset (Fin n) := Finset.univ.image (idx1 h)
  have hPcard : P.card = m := by
    rw [Finset.card_image_of_injective _ (idx1_injective h)]
    simp
  have hSc : m ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨Q, hQS, hQcard⟩ := Finset.exists_subset_card_eq hSc
  have hcard : Fintype.card {x // x ∈ P} = Fintype.card {x // x ∈ Q} := by
    simp [hPcard, hQcard]
  let e : {x // x ∈ P} ≃ {x // x ∈ Q} := Fintype.equivOfCardEq hcard
  refine ⟨e.extendSubtype, fun j => ?_⟩
  have hj : idx1 h j ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [Equiv.extendSubtype_apply_of_mem e _ hj]
  have := (e ⟨idx1 h j, hj⟩).2
  exact Finset.mem_compl.mp (hQS this)


lemma idx_cases {n m k : ℕ} (h : n = m + k) (x : Fin n) :
    (∃ j, idx1 h j = x) ∨ (∃ l, idx2 h l = x) := by
  subst h
  refine Fin.addCases (fun j => Or.inl ⟨j, ?_⟩) (fun l => Or.inr ⟨l, ?_⟩) x
  · rfl
  · rfl

end L2

open L2 in
/-- Lemma 2, Eq. (17), p. 8 (orthonormal basis of the defect subspace): for an isometry
`V ∈ ℒ(A, C)`, `n ≥ 1` and `0 ≤ r ≤ n`, there is a `⟨·,·⟩_nHS`-orthonormal basis `{K_t}_{t ∈ 𝒯}` of
`span 𝒦(A^n → C^n, V^{⊗(n−r)})` with every `K_t ∈ 𝒦(A^n → C^n, V^{⊗(n−r)})` and
`|𝒯| = Σ_{j=0}^r C(n, j)(d_A d_C − 1)^j ≤ C(n, r)(d_A d_C)^r`. -/
theorem solution {a c : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype c] [DecidableEq c]
    [Nonempty c] (V : Matrix c a ℂ) (hV : IsIsometry V) (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (K : T → Matrix (Fin n → c) (Fin n → a) ℂ),
      IsNHSOrthonormalBasis K (Submodule.span ℂ (opDefectSet n (n - r) V)) ∧
      (∀ t, K t ∈ opDefectSet n (n - r) V) ∧
      Fintype.card T = ∑ j ∈ Finset.range (r + 1),
        n.choose j * (Fintype.card a * Fintype.card c - 1) ^ j ∧
      ∑ j ∈ Finset.range (r + 1), n.choose j * (Fintype.card a * Fintype.card c - 1) ^ j ≤
        n.choose r * (Fintype.card a * Fintype.card c) ^ r := by
  classical
  obtain i0 : c × a := Classical.arbitrary _
  obtain ⟨B, hB0, hBon, hBexp⟩ := single_basis V hV i0
  let T0 := {i : c × a // i ≠ i0}
  let T := Σ S : {S : Finset (Fin n) // S.card ≤ r}, ({i // i ∈ S.1} → T0)
  let lab : T → Fin n → c × a := fun t i => if hi : i ∈ t.1.1 then (t.2 ⟨i, hi⟩).1 else i0
  let K : T → Matrix (Fin n → c) (Fin n → a) ℂ := fun t => piTensor (fun i => B (lab t i))
  have hmem : ∀ (t : T) i, i ∈ t.1.1 ↔ lab t i ≠ i0 := by
    intro t i
    constructor
    · intro hi
      simp only [lab, dif_pos hi]
      exact (t.2 ⟨i, hi⟩).2
    · intro hl
      by_contra hi
      simp only [lab, dif_neg hi] at hl
      exact hl rfl
  have hlab_inj : Function.Injective lab := by
    rintro ⟨⟨S, hS⟩, f⟩ ⟨⟨S', hS'⟩, f'⟩ heq
    have hSS : S = S' := by
      ext i
      have h1 := hmem ⟨⟨S, hS⟩, f⟩ i
      have h2 := hmem ⟨⟨S', hS'⟩, f'⟩ i
      simp only at h1 h2
      rw [h1, h2, heq]
    subst hSS
    have hff : f = f' := by
      funext ⟨i, hi⟩
      apply Subtype.ext
      have := congrFun heq i
      simp only [lab, dif_pos hi] at this
      exact this
    subst hff
    rfl
  have hmemK : ∀ t, K t ∈ opDefectSet n (n - r) V := by
    intro t
    have h : n = n - r + r := (Nat.sub_add_cancel hr).symm
    obtain ⟨π, hπ⟩ := exists_perm_avoid h t.1.1 t.1.2
    refine ⟨r, h, π, piTensor (fun l => B (lab t (π (idx2 h l)))), ?_⟩
    refine perm_tensor_eq h π (fun i => B (lab t i)) V (fun j => ?_)
    show B (lab t (π (idx1 h j))) = V
    simp only [lab, dif_neg (hπ j)]
    exact hB0
  refine ⟨T, inferInstance, inferInstance, K, ⟨?_, ?_⟩, hmemK, ?_, ?_⟩
  · intro t t'
    simp only [K]
    rw [nHS_piTensor]
    simp only [hBon]
    rw [prod_ite_eq_fun (lab t) (lab t')]
    by_cases htt : t = t'
    · subst htt; simp
    · rw [if_neg (fun h => htt (hlab_inj h)), if_neg htt]
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact Submodule.subset_span (hmemK t)
    · rw [Submodule.span_le]
      rintro K' ⟨k, h, π, L, rfl⟩
      have hk : k = r := by omega
      let F : Matrix (Fin k → c) (Fin k → a) ℂ → Matrix (Fin n → c) (Fin n → a) ℂ := fun L =>
        permMat (c := c) π * (Matrix.of (fun y x =>
          (∏ i, V ((splitAt h c y).1 i) ((splitAt h a x).1 i)) *
            L (splitAt h c y).2 (splitAt h a x).2) :
          Matrix (Fin n → c) (Fin n → a) ℂ) * (permMat (c := a) π)ᴴ
      have hFadd : ∀ L1 L2, F (L1 + L2) = F L1 + F L2 := by
        intro L1 L2
        simp only [F]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2
        ext y x
        simp [mul_add]
      have hFsmul : ∀ (s : ℂ) L1, F (s • L1) = s • F L1 := by
        intro s L1
        simp only [F]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext y x
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hF0 : F 0 = 0 := by
        have := hFsmul 0 0
        simpa using this
      have hgen : ∀ σ : Fin k → c × a,
          F (piTensor (fun l => B (σ l))) ∈ Submodule.span ℂ (Set.range K) := by
        intro σ
        let label : Fin n → c × a := fun i =>
          (splitAt h (c × a)).symm (fun _ => i0, σ) (π.symm i)
        have hl1 : ∀ j, label (π (idx1 h j)) = i0 := by
          intro j
          simp only [label, Equiv.symm_apply_apply]
          exact congrArg (fun p => p.1 j) ((splitAt h (c × a)).apply_symm_apply (fun _ => i0, σ))
        have hl2 : ∀ l, label (π (idx2 h l)) = σ l := by
          intro l
          simp only [label, Equiv.symm_apply_apply]
          exact congrArg (fun p => p.2 l) ((splitAt h (c × a)).apply_symm_apply (fun _ => i0, σ))
        have hFeq : F (piTensor (fun l => B (σ l))) = piTensor (fun i => B (label i)) := by
          rw [perm_tensor_eq h π (fun i => B (label i)) V (fun j => by simp only [hl1 j, hB0])]
          simp only [F, hl2]
        rw [hFeq]
        let S : Finset (Fin n) := Finset.univ.filter (fun i => label i ≠ i0)
        have hScard : S.card ≤ r := by
          have hsub : S ⊆ Finset.univ.image (fun l => π (idx2 h l)) := by
            intro i hi
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rcases idx_cases h (π.symm i) with ⟨j, hj⟩ | ⟨l, hl⟩
            · exfalso
              apply hi
              have := hl1 j
              rw [hj, Equiv.apply_symm_apply] at this
              exact this
            · refine Finset.mem_image.mpr ⟨l, Finset.mem_univ _, ?_⟩
              rw [hl, Equiv.apply_symm_apply]
          calc S.card ≤ (Finset.univ.image (fun l => π (idx2 h l))).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
            _ = r := by simp [hk]
        let t : T := ⟨⟨S, hScard⟩, fun i => ⟨label i.1, (Finset.mem_filter.mp i.2).2⟩⟩
        have hlabt : lab t = label := by
          funext i
          simp only [lab, t]
          by_cases hi : i ∈ S
          · rw [dif_pos hi]
          · rw [dif_neg hi]
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            exact hi.symm
        exact Submodule.subset_span ⟨t, by simp only [K, hlabt]⟩
      have hL := prod_expand B hBexp k L
      show F L ∈ _
      induction hL using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨σ, rfl⟩ := hx
        exact hgen σ
      | zero => rw [hF0]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [hFadd]; exact Submodule.add_mem _ hx hy
      | smul s x _ hx => rw [hFsmul]; exact Submodule.smul_mem _ _ hx
  · show Fintype.card T = _
    rw [Fintype.card_sigma]
    have hT0 : Fintype.card T0 = Fintype.card a * Fintype.card c - 1 := by
      show Fintype.card {i : c × a // ¬ i = i0} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, mul_comm]
    simp only [Fintype.card_fun, Fintype.card_coe, hT0]
    rw [← sum_card_le (n := n) (r := r) (fun j => (Fintype.card a * Fintype.card c - 1) ^ j)]
    rw [Finset.sum_subtype (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ r))
      (p := fun S => S.card ≤ r) (by simp)]
  · exact count_le n r _ hr (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero))
