-- Prove2me | solution 1 for GaussMixGated.ExactReal.sketch_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-11T10:43:18.291922+00:00
-- url     : https://prove2.me/submissions/84434ef9-441d-4d33-bb8e-b2d9a45be586

import Mathlib
import Definitions.hex_d2.hex_07.Def_GaussMixGated_ExactReal_Jet

/-!
# `E ‖W(x)‖² = J_F(x)` for one sketch (16)

Tonelli splits the expectation over the sketch noise into the vector part `g` (outside) and the
scalar part `γ` (inside).

* **Scalar part.** For fixed `g`, `W_j(x) = ∑_h α_{j,h}(g) Γ_h(γ)` with `Γ_h(γ) = ∏_{ℓ ≥ h} γ_ℓ`.
  The `Γ_h` are orthonormal: `E[Γ_h Γ_{h'}] = ∏_ℓ E[γ_ℓ^{[h ≤ ℓ] + [h' ≤ ℓ]}]`, and an exponent `1`
  occurs exactly when `h ≠ h'`. So `E_γ ‖W(x)‖² = ∑_{j,h} α_{j,h}(g)²` (`gamma_expansion`).
* **Vector part.** By multilinearity,
  `D^h F_j(x)[g_1, …, g_h] = ∑_i (∏_ℓ g_ℓ(i_ℓ)) D^h F_j(x)[e_i]`, and the monomials
  `∏_ℓ g_ℓ(i_ℓ)` are orthonormal because the coordinates of independent standard Gaussian
  vectors are. So `E_g (D^h F_j(x)[g])² = ∑_i D^h F_j(x)[e_i]²` (`integral_derivApply_sq`), and
  summing gives `J_F(x)`.

Every Gaussian integral reduces to `∫ (t or 1)(t or 1) dN(0,1) ∈ {0, 1}` (`integral_pair`) and
`integral_fintype_prod_eq_prod`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GaussMixGated.ExactReal.SecondMomentProof

open GaussMixGated.ExactReal

instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

/-! ### Continuity of the sketch -/

open scoped ContDiff in
/-- Polynomial evaluation is smooth. -/
lemma contDiff_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun z : Fin n → ℝ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℝ i)

open scoped ContDiff in
/-- `D^h F_j(x)[y]` is jointly continuous in `(x, y)`. -/
lemma continuous_derivApply {n r : ℕ} (F : PolyMap n r) (h : ℕ) (j : Fin r) :
    Continuous (fun p : (Fin n → ℝ) × (Fin h → Fin n → ℝ) => derivApply F h p.1 j p.2) := by
  have hc : Continuous (iteratedFDeriv ℝ h (fun z : Fin n → ℝ => MvPolynomial.eval z (F j))) :=
    (contDiff_eval (F j)).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  exact (hc.comp continuous_fst).eval continuous_snd

/-- The sketch (16) is jointly continuous in its noise and its input. -/
lemma continuous_sketch {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) :
    Continuous (fun p : SketchNoise n q × (Fin n → ℝ) => sketch F q v p.1.1 p.1.2 p.2) := by
  refine continuous_pi fun j => ?_
  simp only [sketch]
  refine continuous_finsetSum _ fun h _ => ?_
  refine (continuous_const.mul ?_).mul ?_
  · exact (continuous_derivApply F h j).comp
      (continuous_snd.prodMk (continuous_pi fun l => (continuous_apply _).comp
        (continuous_fst.comp continuous_fst)))
  · exact continuous_finsetProd _ fun l _ => (continuous_apply l).comp
      (continuous_snd.comp continuous_fst)

lemma continuous_sqNorm {r : ℕ} : Continuous (fun y : Fin r → ℝ => sqNorm y) := by
  unfold sqNorm; fun_prop

lemma continuous_sqNorm_eval {n r : ℕ} (F : PolyMap n r) :
    Continuous (fun x : Fin n → ℝ => sqNorm (F.eval x)) := by
  unfold sqNorm PolyMap.eval
  exact continuous_finsetSum _ fun j _ => (MvPolynomial.continuous_eval (p := F j)).pow 2

lemma sqNorm_nonneg {r : ℕ} (y : Fin r → ℝ) : 0 ≤ sqNorm y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### One standard Gaussian -/

lemma integral_id_std : ∫ t, t ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal

lemma integral_sq_std : ∫ t, t * t ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_std] at h
  simpa [sq] using h

lemma integrable_id_std : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable (by norm_num)

lemma integrable_sq_std : Integrable (fun t : ℝ => t * t) (gaussianReal 0 1) := by
  simpa [sq] using (memLp_id_gaussianReal 2).integrable_sq

lemma integrable_pair (P Q : Prop) [Decidable P] [Decidable Q] :
    Integrable (fun t : ℝ => (if P then t else 1) * (if Q then t else 1)) (gaussianReal 0 1) := by
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp [hP, hQ, integrable_id_std, integrable_sq_std]

lemma integral_pair (P Q : Prop) [Decidable P] [Decidable Q] :
    ∫ t, (if P then t else 1) * (if Q then t else 1) ∂gaussianReal 0 1 =
      if (P ↔ Q) then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, integral_sq_std]

/-! ### Products over independent standard Gaussian coordinates -/

lemma integrable_prod_pair {ι : Type*} [Fintype ι] (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] :
    Integrable (fun t : ι → ℝ => ∏ k, (if P k then t k else 1) * (if Q k then t k else 1))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  Integrable.fintype_prod (f := fun k (s : ℝ) => (if P k then s else 1) * (if Q k then s else 1))
    fun k => integrable_pair (P k) (Q k)

lemma integral_prod_pair {ι : Type*} [Fintype ι] (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] :
    ∫ t : ι → ℝ, ∏ k, (if P k then t k else 1) * (if Q k then t k else 1)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = if ∀ k, (P k ↔ Q k) then 1 else 0 := by
  rw [integral_fintype_prod_eq_prod
    (f := fun k (s : ℝ) => (if P k then s else 1) * (if Q k then s else 1))]
  simp_rw [integral_pair]
  exact Fintype.prod_boole

/-! ### Coordinates of a standard Gaussian vector are orthonormal -/

lemma coord_mul_eq {n : ℕ} (a b : Fin n) (y : Fin n → ℝ) :
    y a * y b = ∏ k, (if k = a then y k else 1) * (if k = b then y k else 1) := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

lemma integrable_coord_mul {n : ℕ} (a b : Fin n) :
    Integrable (fun y : Fin n → ℝ => y a * y b) (gaussVec n) := by
  have hf : (fun y : Fin n → ℝ => y a * y b) =
      fun y => ∏ k, (if k = a then y k else 1) * (if k = b then y k else 1) :=
    funext fun y => coord_mul_eq a b y
  rw [hf]
  exact integrable_prod_pair (fun k => k = a) (fun k => k = b)

lemma integral_coord_mul {n : ℕ} (a b : Fin n) :
    ∫ y, y a * y b ∂gaussVec n = if a = b then 1 else 0 := by
  have hf : (fun y : Fin n → ℝ => y a * y b) =
      fun y => ∏ k, (if k = a then y k else 1) * (if k = b then y k else 1) :=
    funext fun y => coord_mul_eq a b y
  rw [hf, gaussVec, integral_prod_pair]
  have hiff : (∀ k, (k = a ↔ k = b)) ↔ a = b :=
    ⟨fun h => (h a).1 rfl, fun h k => by rw [h]⟩
  simp only [hiff]

/-! ### The scalar factors `Γ_h(γ) = ∏_{ℓ ≥ h} γ_ℓ` are orthonormal -/

/-- `Γ_h(γ) = ∏_{ℓ ≥ h} γ_ℓ` (0-based indices). -/
def gammaProd (q h : ℕ) (γ : Fin q → ℝ) : ℝ :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin q => h ≤ (l : ℕ)), γ l

lemma gammaProd_mul_eq (q h h' : ℕ) (γ : Fin q → ℝ) :
    gammaProd q h γ * gammaProd q h' γ =
      ∏ l : Fin q, (if h ≤ (l : ℕ) then γ l else 1) * (if h' ≤ (l : ℕ) then γ l else 1) := by
  rw [gammaProd, gammaProd, Finset.prod_filter, Finset.prod_filter, Finset.prod_mul_distrib]

lemma integrable_gammaProd_mul (q h h' : ℕ) :
    Integrable (fun γ : Fin q → ℝ => gammaProd q h γ * gammaProd q h' γ)
      (Measure.pi fun _ : Fin q => gaussianReal 0 1) := by
  have hf : (fun γ : Fin q → ℝ => gammaProd q h γ * gammaProd q h' γ) = fun γ =>
      ∏ l : Fin q, (if h ≤ (l : ℕ) then γ l else 1) * (if h' ≤ (l : ℕ) then γ l else 1) :=
    funext fun γ => gammaProd_mul_eq q h h' γ
  rw [hf]
  exact integrable_prod_pair (fun l : Fin q => h ≤ (l : ℕ)) (fun l : Fin q => h' ≤ (l : ℕ))

lemma integral_gammaProd_mul {q h h' : ℕ} (hh : h ≤ q) (hh' : h' ≤ q) :
    ∫ γ, gammaProd q h γ * gammaProd q h' γ ∂(Measure.pi fun _ : Fin q => gaussianReal 0 1) =
      if h = h' then 1 else 0 := by
  have hf : (fun γ : Fin q → ℝ => gammaProd q h γ * gammaProd q h' γ) = fun γ =>
      ∏ l : Fin q, (if h ≤ (l : ℕ) then γ l else 1) * (if h' ≤ (l : ℕ) then γ l else 1) :=
    funext fun γ => gammaProd_mul_eq q h h' γ
  rw [hf, integral_prod_pair]
  have hiff : (∀ l : Fin q, (h ≤ (l : ℕ) ↔ h' ≤ (l : ℕ))) ↔ h = h' := by
    constructor
    · intro H
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd ((H ⟨h, lt_of_lt_of_le hlt hh'⟩).1 le_rfl) (not_le.2 hlt)
      · exact absurd ((H ⟨h', lt_of_lt_of_le hlt hh⟩).2 le_rfl) (not_le.2 hlt)
    · rintro rfl l
      exact Iff.rfl
  simp only [hiff]

lemma sq_sum_eq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 = ∑ i ∈ s, ∑ i' ∈ s, a i * a i' := by
  rw [sq, Finset.sum_mul_sum]

/-- Orthonormal expansion in the scalar noise: `E_γ (∑_h α_h Γ_h)² = ∑_h α_h²`. -/
lemma gamma_expansion (q : ℕ) (α : Fin (q + 1) → ℝ) :
    Integrable (fun γ : Fin q → ℝ => (∑ h : Fin (q + 1), α h * gammaProd q h γ) ^ 2)
        (Measure.pi fun _ : Fin q => gaussianReal 0 1) ∧
      ∫ γ, (∑ h : Fin (q + 1), α h * gammaProd q h γ) ^ 2
        ∂(Measure.pi fun _ : Fin q => gaussianReal 0 1) = ∑ h, α h ^ 2 := by
  have hexp : (fun γ : Fin q → ℝ => (∑ h : Fin (q + 1), α h * gammaProd q h γ) ^ 2) =
      fun γ => ∑ h : Fin (q + 1), ∑ h' : Fin (q + 1),
        α h * α h' * (gammaProd q h γ * gammaProd q h' γ) := by
    funext γ
    rw [sq_sum_eq]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => by ring
  have hint : ∀ h h' : Fin (q + 1), Integrable
      (fun γ : Fin q → ℝ => α h * α h' * (gammaProd q h γ * gammaProd q h' γ))
      (Measure.pi fun _ : Fin q => gaussianReal 0 1) :=
    fun h h' => (integrable_gammaProd_mul q h h').const_mul _
  refine ⟨?_, ?_⟩
  · rw [hexp]
    exact integrable_finsetSum _ fun h _ => integrable_finsetSum _ fun h' _ => hint h h'
  · rw [hexp, integral_finsetSum _ fun h _ => integrable_finsetSum _ fun h' _ => hint h h']
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [integral_finsetSum _ fun h' _ => hint h h']
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single h]
    · rw [integral_gammaProd_mul (Nat.lt_succ_iff.mp h.isLt) (Nat.lt_succ_iff.mp h.isLt),
        if_pos rfl]
      ring
    · intro h' _ hne
      rw [integral_gammaProd_mul (Nat.lt_succ_iff.mp h.isLt) (Nat.lt_succ_iff.mp h'.isLt),
        if_neg (fun e => hne (Fin.ext e).symm)]
      ring
    · intro hh
      exact absurd (Finset.mem_univ h) hh

/-! ### The vector part: monomials in independent standard Gaussian vectors are orthonormal -/

lemma prod_fin_eq_prod_dite {h q : ℕ} (hh : h ≤ q) (f : Fin h → ℝ) :
    ∏ l : Fin h, f l = ∏ l : Fin q, (if hl : (l : ℕ) < h then f ⟨l, hl⟩ else 1) := by
  let f' : ℕ → ℝ := fun m => if hm : m < h then f ⟨m, hm⟩ else 1
  have h1 : ∏ l : Fin h, f l = ∏ l : Fin h, f' l :=
    Finset.prod_congr rfl fun l _ => by simp [f', l.isLt]
  have h2 : ∏ l : Fin q, (if hl : (l : ℕ) < h then f ⟨l, hl⟩ else 1) = ∏ l : Fin q, f' l := rfl
  rw [h1, h2, Fin.prod_univ_eq_prod_range f' h, Fin.prod_univ_eq_prod_range f' q]
  refine Finset.prod_subset (Finset.range_mono hh) fun m _ hmh => ?_
  have : ¬ m < h := fun hlt => hmh (Finset.mem_range.2 hlt)
  simp [f', this]

/-- The factor of a monomial pair that depends on the block `m`. -/
def blockPair {n h : ℕ} (q : ℕ) (i i' : Fin h → Fin n) (m : Fin q) (y : Fin n → ℝ) : ℝ :=
  if hl : (m : ℕ) < h then y (i ⟨m, hl⟩) * y (i' ⟨m, hl⟩) else 1

lemma monoPair_eq {n q h : ℕ} (hh : h ≤ q) (i i' : Fin h → Fin n) (g : Fin q → Fin n → ℝ) :
    (∏ l : Fin h, g (Fin.castLE hh l) (i l)) * (∏ l : Fin h, g (Fin.castLE hh l) (i' l)) =
      ∏ l : Fin q, blockPair q i i' l (g l) := by
  rw [← Finset.prod_mul_distrib, prod_fin_eq_prod_dite hh]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : (l : ℕ) < h
  · have hc : Fin.castLE hh ⟨l, hl⟩ = l := Fin.ext rfl
    simp only [blockPair, dif_pos hl, hc]
  · simp only [blockPair, dif_neg hl]

lemma integrable_blockPair {n h : ℕ} (q : ℕ) (i i' : Fin h → Fin n) (m : Fin q) :
    Integrable (blockPair q i i' m) (gaussVec n) := by
  by_cases hl : (m : ℕ) < h
  · have hf : blockPair q i i' m = fun y => y (i ⟨m, hl⟩) * y (i' ⟨m, hl⟩) :=
      funext fun y => dif_pos hl
    rw [hf]
    exact integrable_coord_mul _ _
  · have hf : blockPair q i i' m = fun _ => 1 := funext fun y => dif_neg hl
    rw [hf]
    exact integrable_const _

lemma integral_blockPair {n h : ℕ} (q : ℕ) (i i' : Fin h → Fin n) (m : Fin q) :
    ∫ y, blockPair q i i' m y ∂gaussVec n =
      if hl : (m : ℕ) < h then (if i ⟨m, hl⟩ = i' ⟨m, hl⟩ then 1 else 0) else 1 := by
  by_cases hl : (m : ℕ) < h
  · have hf : blockPair q i i' m = fun y => y (i ⟨m, hl⟩) * y (i' ⟨m, hl⟩) :=
      funext fun y => dif_pos hl
    rw [hf, integral_coord_mul, dif_pos hl]
  · have hf : blockPair q i i' m = fun _ => 1 := funext fun y => dif_neg hl
    rw [hf, dif_neg hl]
    simp

lemma integrable_monoPair {n q h : ℕ} (hh : h ≤ q) (i i' : Fin h → Fin n) :
    Integrable (fun g : Fin q → Fin n → ℝ =>
        (∏ l : Fin h, g (Fin.castLE hh l) (i l)) * (∏ l : Fin h, g (Fin.castLE hh l) (i' l)))
      (Measure.pi fun _ : Fin q => gaussVec n) := by
  have hf := funext fun g : Fin q → Fin n → ℝ => monoPair_eq hh i i' g
  rw [hf]
  exact Integrable.fintype_prod (f := fun m => blockPair q i i' m)
    fun m => integrable_blockPair q i i' m

lemma integral_monoPair {n q h : ℕ} (hh : h ≤ q) (i i' : Fin h → Fin n) :
    ∫ g : Fin q → Fin n → ℝ,
        (∏ l : Fin h, g (Fin.castLE hh l) (i l)) * (∏ l : Fin h, g (Fin.castLE hh l) (i' l))
      ∂(Measure.pi fun _ : Fin q => gaussVec n) = if i = i' then 1 else 0 := by
  have hf := funext fun g : Fin q → Fin n → ℝ => monoPair_eq hh i i' g
  rw [hf, integral_fintype_prod_eq_prod (f := fun m => blockPair q i i' m)]
  simp_rw [integral_blockPair]
  rw [← prod_fin_eq_prod_dite hh (fun l => if i l = i' l then (1 : ℝ) else 0)]
  rw [Fintype.prod_boole]
  simp only [← funext_iff]

/-! ### The Frobenius identity `E_g (D^h F_j(x)[g])² = ‖D^h F_j(x)‖_F²` -/

lemma derivApply_expand {n r : ℕ} (F : PolyMap n r) (h : ℕ) (x : Fin n → ℝ) (j : Fin r)
    (y : Fin h → Fin n → ℝ) :
    derivApply F h x j y =
      ∑ i : Fin h → Fin n, (∏ l, y l (i l)) * derivApply F h x j (fun l => Pi.single (i l) 1) := by
  unfold derivApply
  set M := iteratedFDeriv ℝ h (fun z => MvPolynomial.eval z (F j)) x
  have hy : y = fun l => ∑ k, y l k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
    funext l m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [M.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.map_smul_univ, smul_eq_mul]

lemma derivApply_sq_expand {n r q h : ℕ} (F : PolyMap n r) (hh : h ≤ q) (x : Fin n → ℝ)
    (j : Fin r) :
    (fun g : Fin q → Fin n → ℝ => derivApply F h x j (fun l => g (Fin.castLE hh l)) ^ 2) =
      fun g => ∑ i : Fin h → Fin n, ∑ i' : Fin h → Fin n,
        (derivApply F h x j (fun l => Pi.single (i l) 1) *
          derivApply F h x j (fun l => Pi.single (i' l) 1)) *
        ((∏ l : Fin h, g (Fin.castLE hh l) (i l)) * (∏ l : Fin h, g (Fin.castLE hh l) (i' l))) := by
  funext g
  rw [derivApply_expand, sq_sum_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

lemma integrable_derivApply_sq {n r q h : ℕ} (F : PolyMap n r) (hh : h ≤ q) (x : Fin n → ℝ)
    (j : Fin r) :
    Integrable (fun g : Fin q → Fin n → ℝ => derivApply F h x j (fun l => g (Fin.castLE hh l)) ^ 2)
      (Measure.pi fun _ : Fin q => gaussVec n) := by
  rw [derivApply_sq_expand F hh x j]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
    (integrable_monoPair hh i i').const_mul _

lemma integral_derivApply_sq {n r q h : ℕ} (F : PolyMap n r) (hh : h ≤ q) (x : Fin n → ℝ)
    (j : Fin r) :
    ∫ g : Fin q → Fin n → ℝ, derivApply F h x j (fun l => g (Fin.castLE hh l)) ^ 2
      ∂(Measure.pi fun _ : Fin q => gaussVec n) =
      ∑ i : Fin h → Fin n, derivApply F h x j (fun l => Pi.single (i l) 1) ^ 2 := by
  rw [derivApply_sq_expand F hh x j, integral_finsetSum _ fun i _ => integrable_finsetSum _
    fun i' _ => (integrable_monoPair hh i i').const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun i' _ => (integrable_monoPair hh i i').const_mul _]
  simp_rw [integral_const_mul, integral_monoPair hh]
  simp [sq]

/-! ### Assembly -/

/-- The coefficient of `Γ_h` in `W_j(x)`. -/
noncomputable def coef {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (x : Fin n → ℝ)
    (g : Fin q → Fin n → ℝ) (j : Fin r) (h : Fin (q + 1)) : ℝ :=
  Real.sqrt v ^ (h : ℕ) / Real.sqrt ((h : ℕ).factorial : ℝ) *
    derivApply F h x j (fun l => g (Fin.castLE (Nat.lt_succ_iff.mp h.isLt) l))

lemma sketch_eq {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (x : Fin n → ℝ)
    (g : Fin q → Fin n → ℝ) (γ : Fin q → ℝ) (j : Fin r) :
    sketch F q v g γ x j = ∑ h : Fin (q + 1), coef F q v x g j h * gammaProd q h γ := rfl

lemma coef_sq {n r : ℕ} (F : PolyMap n r) (q : ℕ) {v : ℝ} (hv : 0 < v) (x : Fin n → ℝ)
    (g : Fin q → Fin n → ℝ) (j : Fin r) (h : Fin (q + 1)) :
    coef F q v x g j h ^ 2 = v ^ (h : ℕ) / ((h : ℕ).factorial : ℝ) *
      derivApply F h x j (fun l => g (Fin.castLE (Nat.lt_succ_iff.mp h.isLt) l)) ^ 2 := by
  have e1 : (Real.sqrt v ^ (h : ℕ)) ^ 2 = v ^ (h : ℕ) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hv.le]
  have e2 : Real.sqrt ((h : ℕ).factorial : ℝ) ^ 2 = ((h : ℕ).factorial : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  rw [coef, mul_pow, div_pow, e1, e2]

/-- For fixed vector noise `g`, `E_γ ‖W(x)‖² = ∑_{j,h} coef²`. -/
lemma inner_lintegral {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (x : Fin n → ℝ)
    (g : Fin q → Fin n → ℝ) :
    ∫⁻ γ, ENNReal.ofReal (sqNorm (sketch F q v g γ x))
        ∂(Measure.pi fun _ : Fin q => gaussianReal 0 1) =
      ENNReal.ofReal (∑ j, ∑ h, coef F q v x g j h ^ 2) := by
  have hsq : (fun γ => sqNorm (sketch F q v g γ x)) =
      fun γ => ∑ j, (∑ h : Fin (q + 1), coef F q v x g j h * gammaProd q h γ) ^ 2 := by
    funext γ
    simp only [sqNorm, sketch_eq]
  have hint : ∀ j, Integrable (fun γ : Fin q → ℝ =>
      (∑ h : Fin (q + 1), coef F q v x g j h * gammaProd q h γ) ^ 2)
      (Measure.pi fun _ : Fin q => gaussianReal 0 1) :=
    fun j => (gamma_expansion q (coef F q v x g j)).1
  have hint' : Integrable (fun γ => sqNorm (sketch F q v g γ x))
      (Measure.pi fun _ : Fin q => gaussianReal 0 1) := by
    rw [hsq]
    exact integrable_finsetSum _ fun j _ => hint j
  rw [← ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ fun γ => sqNorm_nonneg _), hsq,
    integral_finsetSum _ fun j _ => hint j]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (gamma_expansion q (coef F q v x g j)).2

theorem second_moment {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (hv : 0 < v)
    (x : Fin n → ℝ) :
    ∫⁻ ρ, ENNReal.ofReal (sqNorm (sketch F q v ρ.1 ρ.2 x)) ∂sketchNoise n q =
      ENNReal.ofReal (jet F q v x) := by
  have hmeas : Measurable fun ρ : SketchNoise n q =>
      ENNReal.ofReal (sqNorm (sketch F q v ρ.1 ρ.2 x)) :=
    (continuous_sqNorm.comp ((continuous_sketch F q v).comp
      (continuous_id.prodMk continuous_const))).measurable.ennreal_ofReal
  rw [sketchNoise, lintegral_prod _ hmeas.aemeasurable]
  refine (lintegral_congr fun g => inner_lintegral F q v x g).trans ?_
  have hint : ∀ (j : Fin r) (h : Fin (q + 1)), Integrable
      (fun g : Fin q → Fin n → ℝ => coef F q v x g j h ^ 2)
      (Measure.pi fun _ : Fin q => gaussVec n) := by
    intro j h
    simp_rw [coef_sq F q hv x _ j h]
    exact (integrable_derivApply_sq F (Nat.lt_succ_iff.mp h.isLt) x j).const_mul _
  have hint' : Integrable (fun g : Fin q → Fin n → ℝ => ∑ j, ∑ h, coef F q v x g j h ^ 2)
      (Measure.pi fun _ : Fin q => gaussVec n) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun h _ => hint j h
  rw [← ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ fun g =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun h _ => sq_nonneg _)]
  congr 1
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun h _ => hint j h]
  have hterm : ∀ (j : Fin r) (h : Fin (q + 1)),
      ∫ g : Fin q → Fin n → ℝ, coef F q v x g j h ^ 2 ∂(Measure.pi fun _ : Fin q => gaussVec n) =
        v ^ (h : ℕ) / ((h : ℕ).factorial : ℝ) *
          ∑ i : Fin h → Fin n, derivApply F h x j (fun l => Pi.single (i l) 1) ^ 2 := by
    intro j h
    simp_rw [coef_sq F q hv x _ j h]
    rw [integral_const_mul, integral_derivApply_sq F (Nat.lt_succ_iff.mp h.isLt) x j]
  simp_rw [integral_finsetSum _ fun h _ => hint _ h, hterm]
  rw [Finset.sum_comm, jet]
  rw [← Fin.sum_univ_eq_sum_range (fun m => v ^ m / (m.factorial : ℝ) * frobSq F m x) (q + 1)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [frobSq, Finset.mul_sum]

end GaussMixGated.ExactReal.SecondMomentProof

open GaussMixGated.ExactReal GaussMixGated.ExactReal.SecondMomentProof

theorem solution {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (hv : 0 < v)
    (x : Fin n → ℝ) :
    ∫⁻ ρ, ENNReal.ofReal (sqNorm (sketch F q v ρ.1 ρ.2 x)) ∂sketchNoise n q =
      ENNReal.ofReal (jet F q v x) :=
  second_moment F q v hv x
