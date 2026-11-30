-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.quantum_boundary_energy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:02:10.214214+00:00
-- url     : https://prove2.me/submissions/0b5ea9cd-cb11-4cb2-ab23-e7e424ac76b5

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

-- ===== ENERGY_gen =====
section
open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ENERGYG
open Matrix Kronecker

theorem quad_le {a : Type} [Fintype a] [DecidableEq a] (A : Matrix a a ℂ) (x : a → ℂ) :
    ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ‖A‖ * ∑ k, ‖x k‖ ^ 2 := by
  have h1 : star x ⬝ᵥ (A *ᵥ x) = inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 (A *ᵥ x)) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h1]
  refine (norm_inner_le_norm _ _).trans ?_
  have h2 : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ a)‖ ≤ ‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖ := by
    rw [← Matrix.toEuclideanCLM_toLp, Matrix.cstar_norm_def]
    exact ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  calc _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖ * (‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖ ^ 2 := by ring
    _ = _ := by rw [h3]

theorem tr_mul_psd_le {a : Type} [Fintype a] [DecidableEq a] (A ρ : Matrix a a ℂ)
    (hρ : ρ.PosSemidef) : ‖(A * ρ).trace‖ ≤ ‖A‖ * ρ.trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [star_eq_conjTranspose]
  have e1 : (A * (Bᴴ * B)).trace = ∑ i, star (fun k => star (B i k)) ⬝ᵥ (A *ᵥ fun k => star (B i k)) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, Pi.star_apply, star_star,
      conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have e2 : (Bᴴ * B).trace.re = ∑ i, ∑ k, ‖star (B i k)‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [norm_star, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [e1, e2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => quad_le A _)


theorem tr_ptrace {r b : Type} [Fintype r] [DecidableEq r] [Fintype b] (K : Matrix b b ℂ)
    (X : Matrix (r × b) (r × b) ℂ) :
    (K * Matrix.of (fun k l => ∑ i, X (i, k) (i, l))).trace = (((1 : Matrix r r ℂ) ⊗ₖ K) * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.mul_sum]
  have h1 : ∀ x x1, (∑ x2 : r, ∑ x3 : b, if x = x2 then K x1 x3 * X (x2, x3) (x, x1) else 0) =
      ∑ x3, K x1 x3 * X (x, x3) (x, x1) := by
    intro x x1; rw [Finset.sum_comm]; simp
  simp only [h1]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

theorem ptrace_psd {r b : Type} [Fintype r] [Fintype b] (X : Matrix (r × b) (r × b) ℂ)
    (hX : X.PosSemidef) : (Matrix.of (fun k l => ∑ i, X (i, k) (i, l)) : Matrix b b ℂ).PosSemidef := by
  have : (Matrix.of (fun k l => ∑ i, X (i, k) (i, l)) : Matrix b b ℂ) =
      ∑ i, X.submatrix (fun k => (i, k)) (fun k => (i, k)) := by
    ext k l; simp [Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun i _ => hX.submatrix _

theorem ptrace_trace {r b : Type} [Fintype r] [Fintype b] (X : Matrix (r × b) (r × b) ℂ) :
    (Matrix.of (fun k l => ∑ i, X (i, k) (i, l)) : Matrix b b ℂ).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem norm_one_le {a : Type} [Fintype a] [DecidableEq a] : ‖(1 : Matrix a a ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem norm_le_of_mulVec {a : Type} [Fintype a] [DecidableEq a] (M : Matrix a a ℂ)
    (h : ∀ x : a → ℂ, ∑ u, ‖(M *ᵥ x) u‖ ^ 2 ≤ ∑ u, ‖x u‖ ^ 2) : ‖M‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have h1 := h (WithLp.ofLp x)
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have : (Matrix.toEuclideanCLM (𝕜 := ℂ) M) x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := by
    rw [← Matrix.toEuclideanCLM_toLp]
  rw [this]
  exact h1

theorem partial_perm_norm {a : Type} [Fintype a] [DecidableEq a] (P : a → Prop) [DecidablePred P]
    (g : a → a) (hg : ∀ u v, P u → P v → g u = g v → u = v) :
    ‖(Matrix.of fun u v => if P u ∧ v = g u then (1:ℂ) else 0 : Matrix a a ℂ)‖ ≤ 1 := by
  refine norm_le_of_mulVec _ fun x => ?_
  have e : ∀ u, (Matrix.of (fun u v => if P u ∧ v = g u then (1:ℂ) else 0) *ᵥ x) u =
      if P u then x (g u) else 0 := by
    intro u
    by_cases hu : P u <;> simp [hu, mulVec, dotProduct]
  simp only [e]
  have e2 : ∑ u, ‖(if P u then x (g u) else 0)‖ ^ 2 = ∑ u ∈ Finset.univ.filter P, ‖x (g u)‖ ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> simp
  rw [e2, ← Finset.sum_image (f := fun v => ‖x v‖ ^ 2) (fun u hu v hv huv => hg u v
    (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

theorem norm_submatrix_le {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : Matrix a a ℂ) (f : b → a) (hf : Function.Injective f) : ‖A.submatrix f f‖ ≤ ‖A‖ := by
  let P : Matrix a b ℂ := Matrix.of fun x y => if x = f y then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext y y'
    simp only [P, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, one_apply]
    by_cases h : y = y'
    · subst h; simp
    · simp [h]
      intro x; exact h (hf x).symm
  have hsub : A.submatrix f f = Pᴴ * A * P := by
    ext y y'
    simp [P, Matrix.mul_apply, conjTranspose_apply]
  have hPn : ‖P‖ ≤ 1 := by
    have h1 : ‖P‖ * ‖P‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hP]; exact norm_one_le
    nlinarith [norm_nonneg P]
  rw [hsub]
  calc ‖Pᴴ * A * P‖ ≤ ‖Pᴴ * A‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Pᴴ‖ * ‖A‖) * ‖P‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖A‖) * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = ‖A‖ := by ring

end ENERGYG
end


-- ===== ENERGY_rep =====
section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace ENERGYG
open Matrix ScalablePassiveQRAM.Device

section Rep
variable {r p Q : Type} [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p] [Fintype Q] [DecidableEq Q]
  [Fintype (Q → Bool)] [DecidableEq (Q → Bool)]

abbrev EE (r p Q : Type) := r × (p × (Q → Bool))

def upd (R : Finset Q) (u : Q → Bool) (w : {s // s ∈ R} → Bool) : Q → Bool :=
  fun s => if h : s ∈ R then w ⟨s, h⟩ else u s

def krausM (R : Finset Q) (c : Q → Bool) (w : {s // s ∈ R} → Bool) :
    Matrix (r × (p × (Q → Bool))) (r × (p × (Q → Bool))) ℂ :=
  Matrix.of fun i a => if (∀ s ∈ R, i.2.2 s = c s) ∧ a = (i.1, (i.2.1, upd R i.2.2 w)) then 1 else 0

theorem kraus_term (R : Finset Q) (c : Q → Bool) (w : {s // s ∈ R} → Bool)
    (X : Matrix (r × (p × (Q → Bool))) (r × (p × (Q → Bool))) ℂ) (i j : r × (p × (Q → Bool))) :
    (krausM R c w * X * (krausM R c w)ᴴ : Matrix (EE r p Q) (EE r p Q) ℂ) i j =
      if (∀ s ∈ R, i.2.2 s = c s) ∧ (∀ s ∈ R, j.2.2 s = c s) then
        X (i.1, (i.2.1, upd R i.2.2 w)) (j.1, (j.2.1, upd R j.2.2 w)) else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, krausM, Matrix.of_apply]
  by_cases hi : ∀ s ∈ R, i.2.2 s = c s <;> by_cases hj : ∀ s ∈ R, j.2.2 s = c s
  · have hi' : (∀ s ∈ R, i.2.2 s = c s) = True := eq_true hi
    have hj' : (∀ s ∈ R, j.2.2 s = c s) = True := eq_true hj
    simp only [hi', hj', true_and, and_self, if_true]
    simp
  all_goals simp [hi, hj]

theorem rep_eq_kraus (R : Finset Q) (c : Q → Bool) (X : Matrix (EE r p Q) (EE r p Q) ℂ) (i j : EE r p Q) :
    replace R c (fun a b => X (i.1,(i.2.1,a)) (j.1,(j.2.1,b))) i.2.2 j.2.2 =
    (∑ w, (krausM R c w * X * (krausM R c w)ᴴ : Matrix (EE r p Q) (EE r p Q) ℂ)) i j := by
  rw [Matrix.sum_apply]
  simp only [kraus_term]
  simp only [replace]
  by_cases hi : ∀ s ∈ R, i.2.2 s = c s
  · by_cases hj : ∀ s ∈ R, j.2.2 s = c s
    · rw [if_pos (fun s hs => ⟨hi s hs, hj s hs⟩)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [if_pos ⟨hi, hj⟩]; rfl
    · rw [if_neg (fun h => hj fun s hs => (h s hs).2)]
      simp [hj]
  · rw [if_neg (fun h => hi fun s hs => (h s hs).1)]
    simp [hi]

theorem upd_key (R : Finset Q) (c : Q → Bool) (w : {s // s ∈ R} → Bool) (u a : r × (p × (Q → Bool))) :
    ((∀ s ∈ R, u.2.2 s = c s) ∧ a = (u.1, (u.2.1, upd R u.2.2 w))) ↔
      (u = (a.1, (a.2.1, upd R a.2.2 (fun s => c s))) ∧ (fun s : {s // s ∈ R} => a.2.2 s) = w) := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨a1, a2, a3⟩ := a
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hu, rfl, rfl, rfl⟩
    refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
    · funext s; by_cases hs : s ∈ R <;> simp [upd, hs, hu]
    · funext s; simp [upd, s.2]
  · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    refine ⟨fun s hs => by simp [upd, hs], rfl, rfl, ?_⟩
    funext s; by_cases hs : s ∈ R <;> simp [upd, hs]

theorem kraus_inv (R : Finset Q) (c : Q → Bool) (L : Matrix (r × (p × (Q → Bool))) (r × (p × (Q → Bool))) ℂ)
    (h0 : ∀ i j, (∃ s ∈ R, i.2.2 s ≠ j.2.2 s) → L i j = 0)
    (h1 : ∀ i j, (∀ s ∈ R, i.2.2 s = j.2.2 s) →
      L (i.1, (i.2.1, upd R i.2.2 (fun s => c s))) (j.1, (j.2.1, upd R j.2.2 (fun s => c s))) = L i j) :
    ∑ w, ((krausM R c w)ᴴ * L * krausM R c w : Matrix (EE r p Q) (EE r p Q) ℂ) = L := by
  ext a b
  have hM : ∀ w u x, (krausM (r := r) (p := p) R c w) u x =
      if u = (x.1, (x.2.1, upd R x.2.2 (fun s => c s))) ∧ (fun s : {s // s ∈ R} => x.2.2 s) = w then 1 else 0 := by
    intro w u x
    simp only [krausM, Matrix.of_apply]
    exact if_congr (upd_key R c w u x) rfl rfl
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, hM]
  have e : ∀ w, (∑ v, (∑ u, star (if u = (a.1, (a.2.1, upd R a.2.2 (fun s => c s))) ∧
      (fun s : {s // s ∈ R} => a.2.2 s) = w then (1:ℂ) else 0) * L u v) *
      (if v = (b.1, (b.2.1, upd R b.2.2 (fun s => c s))) ∧ (fun s : {s // s ∈ R} => b.2.2 s) = w then 1 else 0)) =
      if (fun s : {s // s ∈ R} => a.2.2 s) = w ∧ (fun s : {s // s ∈ R} => b.2.2 s) = w then
        L (a.1, (a.2.1, upd R a.2.2 (fun s => c s))) (b.1, (b.2.1, upd R b.2.2 (fun s => c s))) else 0 := by
    intro w
    by_cases ha : (fun s : {s // s ∈ R} => a.2.2 s) = w <;> by_cases hb : (fun s : {s // s ∈ R} => b.2.2 s) = w <;>
      simp [ha, hb]
  simp only [e]
  by_cases hab : (fun s : {s // s ∈ R} => a.2.2 s) = (fun s : {s // s ∈ R} => b.2.2 s)
  · rw [Finset.sum_eq_single (fun s : {s // s ∈ R} => a.2.2 s)]
    · rw [if_pos ⟨rfl, hab.symm⟩]
      exact h1 a b fun s hs => congrFun hab ⟨s, hs⟩
    · intro w _ hw; rw [if_neg (fun h => hw h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero (fun w _ => if_neg (fun h => hab (h.1.trans h.2.symm)))]
    symm; apply h0
    by_contra hne
    push Not at hne
    exact hab (funext fun s => hne s s.2)


theorem kraus_inv_lift (R : Finset Q) (c : Q → Bool) (Ka : Matrix (p × (Q → Bool)) (p × (Q → Bool)) ℂ)
    (S0 : ∀ a b : p × (Q → Bool), (∃ s ∈ R, a.2 s ≠ b.2 s) → Ka a b = 0)
    (S1 : ∀ a b a' b' : p × (Q → Bool), (∀ s ∈ R, a.2 s = b.2 s) → (∀ s ∈ R, a'.2 s = b'.2 s) →
      (∀ s, s ∉ R → a'.2 s = a.2 s ∧ b'.2 s = b.2 s) → a'.1 = a.1 → b'.1 = b.1 → Ka a' b' = Ka a b) :
    ∑ w, ((krausM R c w)ᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Ka) * krausM R c w : Matrix (EE r p Q) (EE r p Q) ℂ) =
      (1 : Matrix r r ℂ) ⊗ₖ Ka := by
  apply kraus_inv
  · intro i j h
    simp only [kroneckerMap_apply]
    rw [S0 i.2 j.2 h, mul_zero]
  · intro i j h
    simp only [kroneckerMap_apply]
    congr 1
    apply S1 i.2 j.2 _ _ h
    · intro s hs; simp [upd, hs]
    · intro s hs; simp [upd, hs]
    · rfl
    · rfl

theorem kraus_one (R : Finset Q) (c : Q → Bool) :
    ∑ w, ((krausM R c w)ᴴ * 1 * krausM R c w : Matrix (EE r p Q) (EE r p Q) ℂ) = 1 := by
  apply kraus_inv
  · intro i j h
    rw [one_apply_ne]
    rintro rfl; obtain ⟨s, _, hs⟩ := h; exact hs rfl
  · intro i j h
    by_cases hij : i = j
    · subst hij; simp
    · rw [one_apply_ne hij, one_apply_ne]
      intro e
      apply hij
      obtain ⟨i1, i2, i3⟩ := i
      obtain ⟨j1, j2, j3⟩ := j
      simp only [Prod.mk.injEq] at e ⊢
      refine ⟨e.1, e.2.1, funext fun s => ?_⟩
      by_cases hs : s ∈ R
      · exact h s hs
      · have := congrFun e.2.2 s
        simpa [upd, hs] using this

theorem kraus_psd (R : Finset Q) (c : Q → Bool) (X : Matrix (EE r p Q) (EE r p Q) ℂ) (hX : X.PosSemidef) :
    (∑ w, (krausM R c w * X * (krausM R c w)ᴴ : Matrix (EE r p Q) (EE r p Q) ℂ)).PosSemidef :=
  Matrix.posSemidef_sum _ fun w _ => hX.mul_mul_conjTranspose_same _

theorem kraus_trace (R : Finset Q) (c : Q → Bool) (L X : Matrix (EE r p Q) (EE r p Q) ℂ) :
    (L * ∑ w, (krausM R c w * X * (krausM R c w)ᴴ : Matrix (EE r p Q) (EE r p Q) ℂ)).trace =
      ((∑ w, ((krausM R c w)ᴴ * L * krausM R c w : Matrix (EE r p Q) (EE r p Q) ℂ)) * X).trace := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

end Rep

section Swap
variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]

theorem swap_inv (Z : P → Prop) (sw : (P → Bool) × ((P → Bool) × A) → (P → Bool) × ((P → Bool) × A))
    (hsw1 : ∀ i q, Z q → (sw i).1 q = i.2.1 q ∧ (sw i).2.1 q = i.1 q)
    (hsw2 : ∀ i q, ¬ Z q → (sw i).1 q = i.1 q ∧ (sw i).2.1 q = i.2.1 q)
    (hsw3 : ∀ i, (sw i).2.2 = i.2.2)
    (Ka : Matrix ((P → Bool) × A) ((P → Bool) × A) ℂ)
    (P0 : ∀ a b : (P → Bool) × A, (∃ q, Z q ∧ a.1 q ≠ b.1 q) → Ka a b = 0)
    (P1 : ∀ a b a' b' : (P → Bool) × A, (∀ q, Z q → a.1 q = b.1 q) → (∀ q, Z q → a'.1 q = b'.1 q) →
      (∀ q, ¬ Z q → a'.1 q = a.1 q ∧ b'.1 q = b.1 q) → a'.2 = a.2 → b'.2 = b.2 → Ka a' b' = Ka a b)
    (i j : (P → Bool) × ((P → Bool) × A)) :
    ((1 : Matrix (P → Bool) (P → Bool) ℂ) ⊗ₖ Ka) (sw i) (sw j) = ((1 : Matrix (P → Bool) (P → Bool) ℂ) ⊗ₖ Ka) i j := by
  simp only [kroneckerMap_apply]
  by_cases hA : ∃ q, Z q ∧ i.2.1 q ≠ j.2.1 q
  · obtain ⟨q, hq, hne⟩ := hA
    rw [P0 i.2 j.2 ⟨q, hq, hne⟩, one_apply_ne, zero_mul, mul_zero]
    intro e; apply hne
    have := congrFun e q
    rwa [(hsw1 i q hq).1, (hsw1 j q hq).1] at this
  · push Not at hA
    by_cases hB : i.1 = j.1
    · have e : (sw i).1 = (sw j).1 := by
        funext q
        by_cases hq : Z q
        · rw [(hsw1 i q hq).1, (hsw1 j q hq).1, hA q hq]
        · rw [(hsw2 i q hq).1, (hsw2 j q hq).1, hB]
      rw [e, hB, one_apply_eq, one_apply_eq, one_mul, one_mul]
      apply P1 i.2 j.2 _ _ hA
      · intro q hq; rw [(hsw1 i q hq).2, (hsw1 j q hq).2, hB]
      · intro q hq; exact ⟨(hsw2 i q hq).2, (hsw2 j q hq).2⟩
      · exact hsw3 i
      · exact hsw3 j
    · rw [one_apply_ne hB, zero_mul]
      by_cases e : (sw i).1 = (sw j).1
      · have : ∃ q, Z q ∧ i.1 q ≠ j.1 q := by
          by_contra hc
          push Not at hc
          apply hB; funext q
          by_cases hq : Z q
          · exact hc q hq
          · have := congrFun e q
            rwa [(hsw2 i q hq).1, (hsw2 j q hq).1] at this
        obtain ⟨q, hq, hne⟩ := this
        rw [P0 _ _ ⟨q, hq, by rw [(hsw1 i q hq).2, (hsw1 j q hq).2]; exact hne⟩, mul_zero]
      · rw [one_apply_ne e, zero_mul]

end Swap

theorem trace_submatrix_inv {E : Type} [Fintype E] (sw : E → E) (hinv : Function.Involutive sw)
    (L X : Matrix E E ℂ) (hL : ∀ i j, L (sw i) (sw j) = L i j) :
    (L * X.submatrix sw sw).trace = (L * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [hL, hinv i, hinv j]

theorem trace_submatrix_inv' {E : Type} [Fintype E] (sw : E → E) (hinv : Function.Involutive sw)
    (X : Matrix E E ℂ) : (X.submatrix sw sw).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp hinv.toPerm (fun i => X i i)

end ENERGYG
end


-- ===== ENERGY_triv =====
section
open scoped BigOperators Matrix

namespace ENERGYG
open Matrix ScalablePassiveQRAM.Device

section Triv
variable {V : Type}

def flipB (z u : V → Bool) : V → Bool := fun q => xor (u q) (z q)

theorem flipB_flipB (z u : V → Bool) : flipB z (flipB z u) = u := by
  funext q; simp [flipB]

def Triv (T : Finset V) (A : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  (∀ u v, (∃ q ∈ T, u q ≠ v q) → A u v = 0) ∧
  (∀ z : V → Bool, (∀ q, q ∉ T → z q = false) → ∀ u v, A (flipB z u) (flipB z v) = A u v)

variable {T : Finset V}

theorem Triv.zero : Triv T (0 : Matrix (V → Bool) (V → Bool) ℂ) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Triv.add {A B : Matrix (V → Bool) (V → Bool) ℂ} (hA : Triv T A) (hB : Triv T B) : Triv T (A + B) :=
  ⟨fun u v h => by simp [hA.1 u v h, hB.1 u v h], fun z hz u v => by simp [hA.2 z hz u v, hB.2 z hz u v]⟩

theorem Triv.smul {A : Matrix (V → Bool) (V → Bool) ℂ} (c : ℂ) (hA : Triv T A) : Triv T (c • A) :=
  ⟨fun u v h => by simp [hA.1 u v h], fun z hz u v => by simp [hA.2 z hz u v]⟩

theorem Triv.conjTranspose {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : Triv T A) : Triv T Aᴴ :=
  ⟨fun u v h => by
    obtain ⟨q, hq, h⟩ := h
    simp [hA.1 v u ⟨q, hq, Ne.symm h⟩], fun z hz u v => by simp [hA.2 z hz v u]⟩

theorem Triv.one [DecidableEq (V → Bool)] : Triv T (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  refine ⟨fun u v h => ?_, fun z hz u v => ?_⟩
  · obtain ⟨q, _, h⟩ := h
    rw [one_apply_ne]; intro e; exact h (congrFun e q)
  · by_cases h : u = v
    · subst h; simp
    · rw [one_apply_ne h, one_apply_ne]
      intro e; apply h
      have := congrArg (flipB z) e
      rwa [flipB_flipB, flipB_flipB] at this

theorem Triv.mul [Fintype (V → Bool)] {A B : Matrix (V → Bool) (V → Bool) ℂ} (hA : Triv T A) (hB : Triv T B) :
    Triv T (A * B) := by
  refine ⟨fun u v h => ?_, fun z hz u v => ?_⟩
  · obtain ⟨q, hq, h⟩ := h
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x q = u q
    · rw [hB.1 x v ⟨q, hq, by rw [hx]; exact h⟩, mul_zero]
    · rw [hA.1 u x ⟨q, hq, Ne.symm hx⟩, zero_mul]
  · simp only [Matrix.mul_apply]
    let e : (V → Bool) ≃ (V → Bool) := ⟨flipB z, flipB z, flipB_flipB z, flipB_flipB z⟩
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    show A (flipB z u) (flipB z x) * B (flipB z x) (flipB z v) = _
    rw [hA.2 z hz, hB.2 z hz]

theorem Triv.list_sum {l : List (Matrix (V → Bool) (V → Bool) ℂ)} (h : ∀ A ∈ l, Triv T A) : Triv T l.sum := by
  induction l with
  | nil => exact Triv.zero
  | cons A l ih =>
    rw [List.sum_cons]
    exact (h A (by simp)).add (ih fun B hB => h B (by simp [hB]))

theorem Triv.list_prod [Fintype (V → Bool)] [DecidableEq (V → Bool)] {l : List (Matrix (V → Bool) (V → Bool) ℂ)}
    (h : ∀ A ∈ l, Triv T A) : Triv T l.prod := by
  induction l with
  | nil => exact Triv.one
  | cons A l ih =>
    rw [List.prod_cons]
    exact (h A (by simp)).mul (ih fun B hB => h B (by simp [hB]))

theorem Triv.finset_sum {ι : Type} (s : Finset ι) {f : ι → Matrix (V → Bool) (V → Bool) ℂ}
    (h : ∀ i ∈ s, Triv T (f i)) : Triv T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Triv.zero : Triv T (0 : Matrix (V → Bool) (V → Bool) ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- relational form -/
theorem Triv.rel {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : Triv T A) (u v u' v' : V → Bool)
    (h1 : ∀ q ∈ T, u q = v q) (h2 : ∀ q ∈ T, u' q = v' q) (h3 : ∀ q, q ∉ T → u' q = u q ∧ v' q = v q) :
    A u' v' = A u v := by
  have hz : ∀ q, q ∉ T → (fun q => xor (u q) (u' q)) q = false := by
    intro q hq; simp [(h3 q hq).1]
  have e1 : flipB (fun q => xor (u q) (u' q)) u = u' := by
    funext q; simp [flipB]
  have e2 : flipB (fun q => xor (u q) (u' q)) v = v' := by
    funext q
    by_cases hq : q ∈ T
    · simp [flipB, h1 q hq, h2 q hq]
    · simp [flipB, (h3 q hq).1, (h3 q hq).2]
  rw [← e1, ← e2, hA.2 _ hz]

end Triv

section Dev
variable {n : ℕ}

theorem triv_onQubit (T : Finset (Qubit n)) (q : Qubit n) (hq : q ∉ T) (B : Op Bool) :
    Triv T (onQubit q B) := by
  refine ⟨fun u v h => ?_, fun z hz u v => ?_⟩
  · obtain ⟨s, hs, h⟩ := h
    simp only [onQubit]
    rw [if_neg]
    intro hall
    exact h (hall s (fun e => hq (e ▸ hs)))
  · simp only [onQubit, flipB]
    have hzq : z q = false := hz q hq
    simp only [hzq, Bool.xor_false]
    congr 1
    apply propext
    refine forall_congr' fun r => imp_congr_right fun _ => ?_
    cases z r <;> simp

theorem triv_raising (T : Finset (Qubit n)) (q : Qubit n) (hq : q ∉ T) : Triv T (raising q) :=
  triv_onQubit T q hq _

theorem triv_lowering (T : Finset (Qubit n)) (q : Qubit n) (hq : q ∉ T) : Triv T (lowering q) :=
  (triv_raising T q hq).conjTranspose

theorem triv_number (T : Finset (Qubit n)) (q : Qubit n) (hq : q ∉ T) : Triv T (number q) :=
  triv_onQubit T q hq _

end Dev
end ENERGYG
end


-- ===== ENERGY_dev =====
section
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section

namespace ENERGYD
open Matrix ScalablePassiveQRAM.Device ENERGYG
variable {n : ℕ}

theorem raising_eq (q : Qubit n) :
    raising q = Matrix.of fun u v => if u q = true ∧ v = Function.update u q false then (1:ℂ) else 0 := by
  ext u v
  have key : (u q = true ∧ v = Function.update u q false) ↔
      ((∀ r, r ≠ q → u r = v r) ∧ (u q = true ∧ v q = false)) := by
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨fun r hr => by simp [hr], h1, by simp⟩
    · rintro ⟨h2, h1, hv⟩
      refine ⟨h1, funext fun r => ?_⟩
      by_cases hr : r = q
      · subst hr; simp [hv]
      · simp [hr, h2 r hr]
  simp only [raising, onQubit, outer, ket, Matrix.of_apply, key]
  by_cases h2 : ∀ r, r ≠ q → u r = v r <;> by_cases hu : u q = true <;> by_cases hv : v q = false <;>
    simp [h2, hu, hv]

theorem number_eq (q : Qubit n) :
    number q = Matrix.of fun u v => if u q = true ∧ v = u then (1:ℂ) else 0 := by
  ext u v
  have key : (u q = true ∧ v = u) ↔ ((∀ r, r ≠ q → u r = v r) ∧ (u q = true ∧ v q = true)) := by
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨fun r hr => rfl, h1, h1⟩
    · rintro ⟨h2, h1, hv⟩
      refine ⟨h1, funext fun r => ?_⟩
      by_cases hr : r = q
      · subst hr; simp [hv, h1]
      · exact (h2 r hr).symm
  simp only [number, onQubit, outer, ket, Matrix.of_apply, key]
  by_cases h2 : ∀ r, r ≠ q → u r = v r <;> by_cases hu : u q = true <;> by_cases hv : v q = true <;>
    simp [h2, hu, hv]

theorem norm_raising (q : Qubit n) : ‖raising q‖ ≤ 1 := by
  rw [raising_eq]
  refine partial_perm_norm (fun u : Basis n => u q = true) (fun u => Function.update u q false) ?_
  intro u v hu hv huv
  funext r
  by_cases hr : r = q
  · subst hr; rw [hu, hv]
  · have := congrFun huv r; simpa [hr] using this

theorem norm_lowering (q : Qubit n) : ‖lowering q‖ ≤ 1 := by
  unfold lowering; rw [l2_opNorm_conjTranspose]; exact norm_raising q

theorem norm_number (q : Qubit n) : ‖number q‖ ≤ 1 := by
  rw [number_eq]
  exact partial_perm_norm (fun u : Basis n => u q = true) id (fun u v _ _ h => h)

theorem number_herm (q : Qubit n) : (number q).IsHermitian := by
  rw [number_eq]
  ext u v
  simp only [conjTranspose_apply, Matrix.of_apply]
  by_cases h : v = u
  · subst h; split_ifs <;> simp
  · rw [if_neg (fun h' => h h'.2.symm), if_neg (fun h' => h h'.2)]; simp

theorem monomial_op (qs : List (Qubit n × Bool)) :
    (monomial qs).operator = (qs.map fun x => if x.2 then raising x.1 else lowering x.1).prod := rfl

theorem mem_monomial_support (qs : List (Qubit n × Bool)) (q : Qubit n) :
    q ∈ (monomial qs).support ↔ ∃ b, (q, b) ∈ qs := by
  unfold monomial; simp

theorem norm_monomial (qs : List (Qubit n × Bool)) : ‖(monomial qs).operator‖ ≤ 1 := by
  rw [monomial_op]
  induction qs with
  | nil => exact norm_one_le
  | cons x qs ih =>
    rw [List.map_cons, List.prod_cons]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have hx : ‖(if x.2 then raising x.1 else lowering x.1)‖ ≤ 1 := by
      split_ifs
      · exact norm_raising _
      · exact norm_lowering _
    calc _ ≤ 1 * 1 := mul_le_mul hx ih (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem triv_monomial (qs : List (Qubit n × Bool)) (T : Finset (Qubit n))
    (h : Disjoint (monomial qs).support T) : Triv T (monomial qs).operator := by
  rw [monomial_op]
  apply Triv.list_prod
  intro A hA
  rw [List.mem_map] at hA
  obtain ⟨x, hx, rfl⟩ := hA
  have hxT : x.1 ∉ T := by
    exact Finset.disjoint_left.mp h ((mem_monomial_support qs x.1).mpr ⟨x.2, hx⟩)
  split_ifs
  · exact triv_raising T x.1 hxT
  · exact triv_lowering T x.1 hxT


def PortOK (n j : ℕ) (q : Qubit n) : Prop :=
  ∃ k b into d, q = portQ n k b ∧ ((schedule n)[j]? = some (.exchange (.address k) into d) ∨
     (k = n ∧ (schedule n)[j]? = some (.exchange .bus into d)))

def SuppOK (n j : ℕ) (q : Qubit n) : Prop :=
  (∃ p s, q = carrierQ n j p s) ∨ (∃ p s, q = carrierQ n (j+1) p s) ∨
  (∃ x, q = Sum.inr (Sum.inl (Sum.inr x))) ∨ (∃ x, q = Sum.inr (Sum.inr x)) ∨ PortOK n j q

def IsExch (n j : ℕ) : Prop := ∃ r i d, (schedule n)[j]? = some (.exchange r i d)

def Good (n j : ℕ) (t : Transition n) : Prop :=
  (∀ T, Disjoint t.support T → Triv T t.operator) ∧ (∀ q ∈ t.support, SuppOK n j q) ∧
  (IsExch n j → ‖t.operator‖ ≤ 1)

theorem good_monomial (j : ℕ) (qs : List (Qubit n × Bool)) (h : ∀ x ∈ qs, SuppOK n j x.1) :
    Good n j (monomial qs) :=
  ⟨fun T hT => triv_monomial qs T hT, fun q hq => by
    obtain ⟨b, hb⟩ := (mem_monomial_support qs q).mp hq
    exact h _ hb, fun _ => norm_monomial qs⟩

theorem switch_ok {d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n} (h : switchQ n d r p c = some q) :
    ∃ x, q = Sum.inr (Sum.inl (Sum.inr x)) := by
  unfold switchQ at h
  split_ifs at h
  exact ⟨_, (Option.some.inj h).symm⟩

theorem good_of_mem {j : ℕ} {t : Transition n} (ht : t ∈ transitions n j) : Good n j t := by
  unfold transitions at ht
  split at ht
  · simp at ht
  · rename_i r into d hsch
    simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    obtain ⟨v, _, c, _, q, hq, rfl⟩ := ht
    have hqok : SuppOK n j q := by
      cases r with
      | address k =>
        simp only [exchangeQ, Option.some.injEq] at hq; subst hq
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, c, into, d, rfl, Or.inl hsch⟩)))
      | bus =>
        simp only [exchangeQ, Option.some.injEq] at hq; subst hq
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, c, into, d, rfl, Or.inr ⟨rfl, hsch⟩⟩)))
      | switch dd rr =>
        simp only [exchangeQ] at hq
        exact Or.inr (Or.inr (Or.inl (switch_ok hq)))
    split_ifs
    · apply good_monomial
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inl ⟨_, _, rfl⟩
      · exact hqok
    · apply good_monomial
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inl ⟨_, _, rfl⟩
      · exact hqok
  · rename_i d down bit hsch
    simp only [List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨v, _, c, _, s, _, h⟩ := ht
    split at h
    · rename_i old new hold hnew
      obtain rfl := Option.some.inj h
      apply good_monomial
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr (Or.inr (Or.inl (switch_ok hold)))
      · exact Or.inr (Or.inr (Or.inl (switch_ok hnew)))
    · simp at h
  · rename_i hsch
    simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x, _, c, _, rfl⟩ := ht
    refine ⟨fun T hT => ?_, fun q hq => ?_, fun hex => ?_⟩
    · have hm := fun q (hq : q ∈ _) => Finset.disjoint_left.mp hT hq
      have h1 := hm (carrierQ n j (bits n x) (bitFlavor c)) (by simp)
      have h2 := hm (carrierQ n (j+1) (bits n x) (bitFlavor c)) (by cases c <;> simp [bitFlavor])
      have h3 := hm (carrierQ n (j+1) (bits n x) (bitFlavor !c)) (by cases c <;> simp [bitFlavor])
      have h4 := hm (memoryQ n x) (by simp)
      exact (((triv_raising T _ h2).mul (triv_lowering T _ h1)).mul (triv_onQubit T _ h4 _)).add
        (((triv_raising T _ h3).mul (triv_lowering T _ h1)).mul (triv_onQubit T _ h4 _))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))
    · obtain ⟨r, i, d, h⟩ := hex
      rw [hsch] at h
      simp at h


theorem list_sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem range_sum_single (L j0 : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ j < L, f j ≤ if j = j0 then c else 0) :
    ((List.range L).map f).sum ≤ c := by
  have : ∀ M, M ≤ L → ((List.range M).map f).sum ≤ if j0 < M then c else 0 := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      rw [List.range_succ, List.map_append, List.sum_append]
      have h1 := ih (by omega)
      have h2 := h M (by omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hj : j0 < M
      · rw [if_pos hj] at h1; rw [if_neg (by omega)] at h2; rw [if_pos (by omega)]; omega
      · rw [if_neg hj] at h1
        by_cases hjM : M = j0
        · rw [if_pos hjM] at h2; rw [if_pos (by omega)]; omega
        · rw [if_neg hjM] at h2; rw [if_neg (by omega)]; omega
  refine (this L le_rfl).trans ?_
  split_ifs <;> omega

theorem nodes_length (d : ℕ) : (nodes d).length = 2 ^ d := by
  simp [nodes]

theorem trans_length_exch {j : ℕ} {r : ExchangePort} {i : Bool} {d : ℕ}
    (h : (schedule n)[j]? = some (.exchange r i d)) : (transitions n j).length ≤ 2 * 2 ^ d := by
  unfold transitions
  simp only [h]
  rw [List.length_flatMap]
  have hb : ∀ x ∈ (nodes d).map (fun v => ([false, true].filterMap fun c =>
      (exchangeQ n (bits d v) r c).map fun q =>
        if i = true then monomial [(carrierQ n (j+1) (bits d v) (bitFlavor c),true),
          (carrierQ n j (bits d v) 0,false), (q,false)]
        else monomial [(carrierQ n (j+1) (bits d v) 0,true),
          (carrierQ n j (bits d v) (bitFlavor c),false), (q,true)]).length), x ≤ 2 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact (List.length_filterMap_le _ _).trans (by simp)
  refine (List.sum_le_card_nsmul _ _ hb).trans ?_
  rw [List.length_map, nodes_length, smul_eq_mul, mul_comm]

theorem sched_zero (hn : 1 ≤ n) : (schedule n)[0]? = some (.exchange (.address 0) true 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [schedule, List.range_succ_eq_map, load]

theorem sched_last (hn : 1 ≤ n) : ∃ Y, schedule n = Y ++ [.exchange (.address 0) false 0] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨(List.range (m+1)).flatMap load ++ query (m+1) ++
    ((List.range m).map Nat.succ).reverse.flatMap (unload (m+1)) ++
    [.exchange (.switch 0 (visits (m+1) 0)) true 0], ?_⟩
  simp [schedule, List.range_succ_eq_map (n := m), unload, List.flatMap_append]

theorem length_pos (hn : 1 ≤ n) : 1 ≤ length n := by
  obtain ⟨Y, hY⟩ := sched_last hn
  unfold length; rw [hY]; simp

theorem sched_last' (hn : 1 ≤ n) : (schedule n)[length n - 1]? = some (.exchange (.address 0) false 0) := by
  obtain ⟨Y, hY⟩ := sched_last hn
  unfold length; rw [hY]; simp

def gk (n k : ℕ) : Option Operation → ℕ
  | some (.exchange (.address k') _ d) => if k' % (n+1) = k % (n+1) then 2 * 2 ^ d else 0
  | some (.exchange .bus _ d) => if n % (n+1) = k % (n+1) then 2 * 2 ^ d else 0
  | _ => 0

theorem range_getElem_sum {α : Type} (l : List α) (f : Option α → ℕ) :
    ((List.range l.length).map fun j => f l[j]?).sum = (l.map fun a => f (some a)).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map] at h2
    simp [List.getElem?_eq_getElem h2]

theorem flatMap_map_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem gk_sum (k : ℕ) (hk : k ≤ n) : ((schedule n).map fun o => gk n k (some o)).sum ≤ 4 := by
  have hk' : k % (n+1) = k := Nat.mod_eq_of_lt (by omega)
  have hn' : n % (n+1) = n := Nat.mod_eq_of_lt (by omega)
  have hload : ∀ m, ((load m).map fun o => gk n k (some o)).sum = if m % (n+1) = k % (n+1) then 2 else 0 := by
    intro m; simp [load, gk, Function.comp_def]
  have hunload : ∀ m, ((unload n m).map fun o => gk n k (some o)).sum =
      if m % (n+1) = k % (n+1) then 2 else 0 := by
    intro m; simp [unload, gk, Function.comp_def]
  have hquery : ((query n).map fun o => gk n k (some o)).sum = if n % (n+1) = k % (n+1) then 4 else 0 := by
    simp [query, gk, Function.comp_def]; split_ifs <;> rfl
  simp only [schedule, List.map_append, List.sum_append, flatMap_map_sum, hload, hunload, hquery]
  rw [List.map_reverse, List.sum_reverse, hk', hn']
  rcases Nat.lt_or_ge k n with hkn | hkn
  · have hr : ((List.range n).map fun a => if a % (n + 1) = k then 2 else 0).sum ≤ 2 := by
      apply range_sum_single n k _ 2
      intro j hj
      rw [Nat.mod_eq_of_lt (by omega : j < n + 1)]
    rw [if_neg (by omega)]
    omega
  · have hr : ((List.range n).map fun a => if a % (n + 1) = k then 2 else 0).sum ≤ 0 := by
      apply range_sum_single n k _ 0
      intro j hj
      rw [Nat.mod_eq_of_lt (by omega : j < n + 1), if_neg (by omega)]; simp
    split_ifs <;> omega


theorem portQ_inj {k k' : ℕ} {b b' : Bool} (h : portQ n k b = portQ n k' b') : k % (n+1) = k' % (n+1) := by
  simp only [portQ, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h; exact h.1

theorem port_touch_le (k j : ℕ) (S : Finset (Qubit n)) (hS : ∀ q ∈ S, ∃ b, q = portQ n k b)
    (p : Transition n → Bool) (hp : ∀ t, p t = true → ¬ Disjoint t.support S) :
    ((transitions n j).filter p).length ≤ gk n k (schedule n)[j]? := by
  by_cases hex : ∃ k' into d, ((schedule n)[j]? = some (.exchange (.address k') into d) ∧ k' % (n+1) = k % (n+1)) ∨
      ((schedule n)[j]? = some (.exchange .bus into d) ∧ n % (n+1) = k % (n+1))
  · obtain ⟨k', into, d, h⟩ := hex
    rcases h with ⟨h, hk⟩ | ⟨h, hk⟩
    · rw [h]; simp only [gk, if_pos hk]
      exact (List.length_filter_le _ _).trans (trans_length_exch h)
    · rw [h]; simp only [gk, if_pos hk]
      exact (List.length_filter_le _ _).trans (trans_length_exch h)
  · have : (transitions n j).filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht hpt
      obtain ⟨q, hq1, hq2⟩ := Finset.not_disjoint_iff.mp (hp t hpt)
      obtain ⟨b, rfl⟩ := hS q hq2
      rcases (good_of_mem ht).2.1 _ hq1 with ⟨p', s, h⟩ | ⟨p', s, h⟩ | ⟨x, h⟩ | ⟨x, h⟩ | ⟨k', b', into, d, h, hs⟩
      · simp [portQ, carrierQ] at h
      · simp [portQ, carrierQ] at h
      · simp [portQ] at h
      · simp [portQ] at h
      · have hk := portQ_inj h
        rcases hs with hs | ⟨hkn, hs⟩
        · exact hex ⟨k', into, d, Or.inl ⟨hs, hk.symm⟩⟩
        · exact hex ⟨k', into, d, Or.inr ⟨hs, by rw [hk, hkn]⟩⟩
    rw [this]; simp

theorem port_count (k : ℕ) (hk : k ≤ n) (S : Finset (Qubit n)) (hS : ∀ q ∈ S, ∃ b, q = portQ n k b)
    (p : Transition n → Bool) (hp : ∀ t, p t = true → ¬ Disjoint t.support S) :
    ((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum ≤ 4 := by
  refine (list_sum_map_le _ _ (fun j => gk n k (schedule n)[j]?) fun j _ => port_touch_le k j S hS p hp).trans ?_
  unfold length
  rw [range_getElem_sum]
  exact gk_sum k hk

theorem mem_rootCarrier {l : ℕ} {c : Auxiliary n} (h : c ∈ rootCarrier n l) :
    ∃ k v s, c = Sum.inl ⟨k, v, s⟩ ∧ k.val = l := by
  unfold rootCarrier at h
  simp only [Finset.mem_filter] at h
  rcases c with ⟨k, v, s⟩ | x
  · exact ⟨k, v, s, rfl, h.2.1⟩
  · simp at h

theorem root_touch (l j : ℕ) (hj : j < length n) (S : Finset (Qubit n))
    (hS : ∀ q ∈ S, ∃ c ∈ rootCarrier n l, q = Sum.inr (Sum.inl c)) (t : Transition n)
    (ht : t ∈ transitions n j) (h : ¬ Disjoint t.support S) : j = l ∨ j + 1 = l := by
  obtain ⟨q, hq1, hq2⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨c, hc, rfl⟩ := hS q hq2
  obtain ⟨k, v, s, rfl, hk⟩ := mem_rootCarrier hc
  rcases (good_of_mem ht).2.1 _ hq1 with ⟨p', s', h⟩ | ⟨p', s', h⟩ | ⟨x, h⟩ | ⟨x, h⟩ | ⟨k', b', into, d, h, hs⟩
  · left
    simp only [carrierQ, Sum.inr.injEq, Sum.inl.injEq] at h
    have := congrArg (fun z : Carrier n => z.1.val) h
    simp only at this
    rw [← hk, this, Nat.mod_eq_of_lt (by omega)]
  · right
    simp only [carrierQ, Sum.inr.injEq, Sum.inl.injEq] at h
    have := congrArg (fun z : Carrier n => z.1.val) h
    simp only at this
    rw [← hk, this, Nat.mod_eq_of_lt (by omega)]
  · simp at h
  · simp at h
  · simp [portQ] at h

theorem root_count0 (hn : 1 ≤ n) (S : Finset (Qubit n))
    (hS : ∀ q ∈ S, ∃ c ∈ rootCarrier n 0, q = Sum.inr (Sum.inl c))
    (p : Transition n → Bool) (hp : ∀ t, p t = true → ¬ Disjoint t.support S) :
    ((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum ≤ 2 := by
  apply range_sum_single _ 0 _ 2
  intro j hj
  split_ifs with h0
  · subst h0
    exact (List.length_filter_le _ _).trans (trans_length_exch (sched_zero hn))
  · rw [Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t ht hpt
    rcases root_touch 0 j hj S hS t ht (hp t hpt) with h | h <;> omega

theorem root_countL (hn : 1 ≤ n) (S : Finset (Qubit n))
    (hS : ∀ q ∈ S, ∃ c ∈ rootCarrier n (length n), q = Sum.inr (Sum.inl c))
    (p : Transition n → Bool) (hp : ∀ t, p t = true → ¬ Disjoint t.support S) :
    ((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum ≤ 2 := by
  apply range_sum_single _ (length n - 1) _ 2
  intro j hj
  split_ifs with h0
  · subst h0
    exact (List.length_filter_le _ _).trans (trans_length_exch (sched_last' hn))
  · rw [Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t ht hpt
    rcases root_touch (length n) j hj S hS t ht (hp t hpt) with h | h <;> omega

end ENERGYD
end


-- ===== ENERGY_dev2 =====
section
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section

namespace ENERGYD
open Matrix ScalablePassiveQRAM.Device ENERGYG
variable {n : ℕ}

theorem list_norm_sum_le {E : Type} [SeminormedAddCommGroup E] (l : List E) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (by linarith)

theorem foldl_max_ge (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨(le_max_left a y).trans h1, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact (le_max_right a x).trans h1
    · exact h2 x hx

theorem jStar_nonneg (Ω : ℝ) : 0 ≤ jStar n Ω := (foldl_max_ge _ 0).1

theorem coupling_le_jStar (Ω : ℝ) {j : ℕ} (hj : j < length n) : coupling n Ω j ≤ jStar n Ω :=
  (foldl_max_ge _ 0).2 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

theorem coupling_nonneg {Ω : ℝ} (hΩ : 0 ≤ Ω) (j : ℕ) : 0 ≤ coupling n Ω j := by
  unfold coupling; positivity

theorem norm_interaction {Ω : ℝ} (hΩ : 0 ≤ Ω) {j : ℕ} (hj : j < length n) {t : Transition n}
    (ht : ‖t.operator‖ ≤ 1) : ‖interaction n Ω j t‖ ≤ 2 * jStar n Ω := by
  unfold interaction
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (coupling_nonneg hΩ j)]
  have h2 : ‖t.operator + t.operatorᴴ‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]; linarith
  have := coupling_le_jStar (n := n) Ω hj
  have h0 := coupling_nonneg (n := n) hΩ j
  nlinarith

theorem assemble_inj (D : Database n) {a b : Sector n} (h : assemble n a.1 a.2 D = assemble n b.1 b.2 D) :
    a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have e1 : a1 = b1 := funext fun q => congrFun h (Sum.inl q)
  have e2 : a2 = b2 := funext fun q => congrFun h (Sum.inr (Sum.inl q))
  rw [e1, e2]

theorem norm_sector [DecidableEq (Sector n)] (D : Database n) (A : Op (Basis n)) :
    ‖sectorMatrix n D A‖ ≤ ‖A‖ := by
  have : sectorMatrix n D A = A.submatrix (fun i : Sector n => assemble n i.1 i.2 D)
      (fun i : Sector n => assemble n i.1 i.2 D) := rfl
  rw [this]
  exact norm_submatrix_le A _ (fun a b h => assemble_inj D h)

theorem touch_eq (Ω Δ : ℝ) (D : Database n) (S : Finset (Qubit n)) :
    ∃ p : Transition n → Bool, (∀ t, p t = true ↔ ¬ Disjoint t.support S) ∧
      touchHamiltonian n Ω Δ D S = sectorMatrix n D (
        ((List.range (length n)).map fun j => (((transitions n j).filter p).map (interaction n Ω j)).sum).sum +
        ∑ q ∈ S, (Δ * pinningWeight q : ℂ) • number q) :=
  ⟨_, fun t => by simp, rfl⟩

theorem pinningWeight_le (q : Qubit n) : 0 ≤ pinningWeight q ∧ pinningWeight q ≤ 2 := by
  rcases q with q | (⟨j, v, s⟩ | q) | q <;> simp only [pinningWeight] <;> norm_num
  split_ifs <;> norm_num

theorem touch_norm [DecidableEq (Sector n)] {Ω Δ : ℝ} (hΩ : 0 ≤ Ω) (hΔ : 0 ≤ Δ) (D : Database n)
    (S : Finset (Qubit n)) (N : ℕ)
    (hex : ∀ j < length n, ∀ t ∈ transitions n j, ¬ Disjoint t.support S → IsExch n j)
    (hN : ∀ p : Transition n → Bool, (∀ t, p t = true → ¬ Disjoint t.support S) →
      ((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum ≤ N) :
    ‖touchHamiltonian n Ω Δ D S‖ ≤ 2 * jStar n Ω * N + 2 * Δ * S.card := by
  obtain ⟨p, hp, heq⟩ := touch_eq Ω Δ D S
  rw [heq]
  refine (norm_sector D _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · refine (list_norm_sum_le _).trans ?_
    rw [List.map_map]
    have hj : ∀ j ∈ List.range (length n),
        ((norm ∘ fun j => (((transitions n j).filter p).map (interaction n Ω j)).sum) j) ≤
          (((transitions n j).filter p).length : ℝ) * (2 * jStar n Ω) := by
      intro j hjr
      have hjL := List.mem_range.mp hjr
      simp only [Function.comp]
      refine (list_norm_sum_le _).trans ?_
      have hb : ∀ x ∈ (((transitions n j).filter p).map (interaction n Ω j)).map norm, x ≤ 2 * jStar n Ω := by
        intro x hx
        simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp] at hx
        obtain ⟨t, ⟨ht, hpt⟩, rfl⟩ := hx
        exact norm_interaction hΩ hjL ((good_of_mem ht).2.2 (hex j hjL t ht ((hp t).mp hpt)))
      refine (List.sum_le_card_nsmul _ _ hb).trans ?_
      simp [nsmul_eq_mul]
    refine (List.sum_le_sum hj).trans ?_
    rw [List.sum_map_mul_right]
    have hNp := hN p (fun t ht => (hp t).mp ht)
    have hcast : ((List.range (length n)).map fun j => (((transitions n j).filter p).length : ℝ)).sum =
        (((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [hcast]
    have := jStar_nonneg (n := n) Ω
    have hN' : (((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum : ℝ) ≤ N := by
      exact_mod_cast hNp
    nlinarith
  · refine (norm_sum_le _ _).trans ?_
    have : ∀ q ∈ S, ‖(Δ * pinningWeight q : ℂ) • number q‖ ≤ 2 * Δ := by
      intro q _
      rw [norm_smul]
      have hw := pinningWeight_le q
      have h1 : ‖(Δ * pinningWeight q : ℂ)‖ = Δ * pinningWeight q := by
        rw [show (Δ * pinningWeight q : ℂ) = ((Δ * pinningWeight q : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hΔ hw.1)]
      rw [h1]
      have := norm_number q
      have h3 : Δ * pinningWeight q ≤ 2 * Δ := by nlinarith
      calc Δ * pinningWeight q * ‖number q‖ ≤ Δ * pinningWeight q * 1 :=
            mul_le_mul_of_nonneg_left this (mul_nonneg hΔ hw.1)
        _ ≤ 2 * Δ := by linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; linarith


theorem filter_split {α β : Type} [AddCommMonoid β] (l : List α) (p : α → Bool) (f : α → β) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp [List.filter_cons, h, ih, add_assoc]
    · simp [List.filter_cons, h, ih]; abel

theorem triv_interaction (Ω : ℝ) {j : ℕ} {t : Transition n} (ht : t ∈ transitions n j) (S : Finset (Qubit n))
    (hd : Disjoint t.support S) : Triv S (interaction n Ω j t) := by
  have hT := (good_of_mem ht).1 S hd
  exact (hT.add hT.conjTranspose).smul _

theorem decomp (Ω Δ : ℝ) (D : Database n) (S : Finset (Qubit n)) :
    ∃ B, sectorHamiltonian n Ω Δ D = touchHamiltonian n Ω Δ D S + sectorMatrix n D B ∧ Triv S B := by
  classical
  obtain ⟨p, hp, heq⟩ := touch_eq Ω Δ D S
  refine ⟨((List.range (length n)).map fun j =>
      (((transitions n j).filter (fun t => !p t)).map (interaction n Ω j)).sum).sum +
      ∑ q ∈ Sᶜ, (Δ * pinningWeight q : ℂ) • number q, ?_, ?_⟩
  · rw [heq]
    have hadd : ∀ A B, sectorMatrix n D (A + B) = sectorMatrix n D A + sectorMatrix n D B := fun A B => rfl
    rw [← hadd]
    unfold sectorHamiltonian
    congr 1
    unfold physicalHamiltonian hamiltonian pinning
    rw [← Finset.sum_add_sum_compl S]
    have : ((List.range (length n)).map fun j => ((transitions n j).map (interaction n Ω j)).sum).sum =
        ((List.range (length n)).map fun j => (((transitions n j).filter p).map (interaction n Ω j)).sum).sum +
        ((List.range (length n)).map fun j =>
          (((transitions n j).filter (fun t => !p t)).map (interaction n Ω j)).sum).sum := by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      exact filter_split _ p _
    rw [this]; abel
  · refine Triv.add (Triv.list_sum ?_) (Triv.finset_sum _ ?_)
    · intro A hA
      rw [List.mem_map] at hA
      obtain ⟨j, _, rfl⟩ := hA
      refine Triv.list_sum fun B hB => ?_
      rw [List.mem_map] at hB
      obtain ⟨t, ht, rfl⟩ := hB
      rw [List.mem_filter] at ht
      refine triv_interaction Ω ht.1 S ?_
      by_contra hc
      have := (hp t).mpr hc
      simp [this] at ht
    · intro q hq
      exact (triv_number S q (Finset.mem_compl.mp hq)).smul _

theorem herm_list_sum {a : Type} (l : List (Matrix a a ℂ)) (h : ∀ A ∈ l, A.IsHermitian) : l.sum.IsHermitian := by
  induction l with
  | nil => exact isHermitian_zero
  | cons A l ih =>
    rw [List.sum_cons]
    exact (h A (by simp)).add (ih fun B hB => h B (by simp [hB]))

theorem herm_smul_real {a : Type} (r : ℝ) (A : Matrix a a ℂ) (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, hA.eq]
  congr 1
  simp [Complex.conj_ofReal]

theorem interaction_herm (Ω : ℝ) (j : ℕ) (t : Transition n) : (interaction n Ω j t).IsHermitian := by
  unfold interaction
  apply herm_smul_real
  unfold IsHermitian
  rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]

theorem K_herm (Ω Δ : ℝ) (D : Database n) : (sectorHamiltonian n Ω Δ D).IsHermitian := by
  unfold sectorHamiltonian
  have hP : (physicalHamiltonian n Ω Δ).IsHermitian := by
    unfold physicalHamiltonian hamiltonian pinning
    refine IsHermitian.add (herm_list_sum _ ?_) ?_
    · intro A hA
      rw [List.mem_map] at hA
      obtain ⟨j, _, rfl⟩ := hA
      refine herm_list_sum _ fun B hB => ?_
      rw [List.mem_map] at hB
      obtain ⟨t, _, rfl⟩ := hB
      exact interaction_herm Ω j t
    · refine Finset.sum_induction _ IsHermitian (fun _ _ h1 h2 => h1.add h2) isHermitian_zero ?_
      intro q _
      have : (Δ * pinningWeight q : ℂ) = ((Δ * pinningWeight q : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact herm_smul_real _ _ (number_herm q)
  exact hP.submatrix _

theorem port_eq {k : ℕ} (hk : k ≤ n) (q : Ports n) (hq : q.1.val = k) : (Sum.inl q : Qubit n) = portQ n k q.2 := by
  obtain ⟨⟨qv, qh⟩, qb⟩ := q
  simp only at hq
  subst hq
  simp only [portQ, Sum.inl.injEq, Prod.mk.injEq, and_true]
  exact Fin.ext (Nat.mod_eq_of_lt qh).symm

theorem sector_port (D : Database n) {k : ℕ} (hk : k ≤ n) (S : Finset (Qubit n))
    (hS : ∀ q, q ∈ S ↔ ∃ b, q = portQ n k b) (B : Op (Basis n)) (hB : Triv S B) :
    (∀ a b : Sector n, (∃ q : Ports n, q.1.val = k ∧ a.1 q ≠ b.1 q) → sectorMatrix n D B a b = 0) ∧
    (∀ a b a' b' : Sector n, (∀ q : Ports n, q.1.val = k → a.1 q = b.1 q) →
      (∀ q : Ports n, q.1.val = k → a'.1 q = b'.1 q) →
      (∀ q : Ports n, ¬ q.1.val = k → a'.1 q = a.1 q ∧ b'.1 q = b.1 q) → a'.2 = a.2 → b'.2 = b.2 →
      sectorMatrix n D B a' b' = sectorMatrix n D B a b) := by
  have hval : ∀ b : Bool, ∃ q : Ports n, portQ n k b = Sum.inl q ∧ q.1.val = k := fun b =>
    ⟨(⟨k % (n+1), Nat.mod_lt _ (by omega)⟩, b), rfl, Nat.mod_eq_of_lt (by omega)⟩
  refine ⟨fun a b h => ?_, fun a b a' b' h1 h2 h3 e1 e2 => ?_⟩
  · obtain ⟨q, hq, hne⟩ := h
    exact hB.1 _ _ ⟨Sum.inl q, (hS _).mpr ⟨q.2, port_eq hk q hq⟩, hne⟩
  · apply hB.rel
    · intro x hx
      obtain ⟨bb, rfl⟩ := (hS x).mp hx
      obtain ⟨q, hq1, hq2⟩ := hval bb
      rw [hq1]; exact h1 q hq2
    · intro x hx
      obtain ⟨bb, rfl⟩ := (hS x).mp hx
      obtain ⟨q, hq1, hq2⟩ := hval bb
      rw [hq1]; exact h2 q hq2
    · intro x hx
      rcases x with q | c | m
      · have hq : ¬ q.1.val = k := fun hq => hx ((hS _).mpr ⟨q.2, port_eq hk q hq⟩)
        exact h3 q hq
      · exact ⟨congrFun e1 c, congrFun e2 c⟩
      · exact ⟨rfl, rfl⟩

theorem sector_aux (D : Database n) (R : Finset (Auxiliary n)) (S : Finset (Qubit n))
    (hS : ∀ q, q ∈ S ↔ ∃ c ∈ R, q = Sum.inr (Sum.inl c)) (B : Op (Basis n)) (hB : Triv S B) :
    (∀ a b : Sector n, (∃ s ∈ R, a.2 s ≠ b.2 s) → sectorMatrix n D B a b = 0) ∧
    (∀ a b a' b' : Sector n, (∀ s ∈ R, a.2 s = b.2 s) → (∀ s ∈ R, a'.2 s = b'.2 s) →
      (∀ s, s ∉ R → a'.2 s = a.2 s ∧ b'.2 s = b.2 s) → a'.1 = a.1 → b'.1 = b.1 →
      sectorMatrix n D B a' b' = sectorMatrix n D B a b) := by
  refine ⟨fun a b h => ?_, fun a b a' b' h1 h2 h3 e1 e2 => ?_⟩
  · obtain ⟨s, hs, hne⟩ := h
    exact hB.1 _ _ ⟨Sum.inr (Sum.inl s), (hS _).mpr ⟨s, hs, rfl⟩, hne⟩
  · apply hB.rel
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := (hS x).mp hx
      exact h1 c hc
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := (hS x).mp hx
      exact h2 c hc
    · intro x hx
      rcases x with q | c | m
      · exact ⟨congrFun e1 q, congrFun e2 q⟩
      · have hc : c ∉ R := fun hc => hx ((hS _).mpr ⟨c, hc, rfl⟩)
        exact h3 c hc
      · exact ⟨rfl, rfl⟩

end ENERGYD
end


-- ===== ENERGY_main =====
section
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section

namespace ENERGYD
open Matrix ScalablePassiveQRAM.Device ENERGYG
variable {n : ℕ}

def Lift (A : Op (Sector n)) : Op (EnergyBasis n) := (1 : Matrix (PortBasis n) (PortBasis n) ℂ) ⊗ₖ A

theorem E_eq (Ω Δ : ℝ) (D : Database n) (X : Op (EnergyBasis n)) :
    expectedEnergy n Ω Δ D X = (Lift (sectorHamiltonian n Ω Δ D) * X).trace.re := by
  unfold expectedEnergy WildeQIT.partialTraceLeft Lift
  rw [tr_ptrace]

theorem lift_tr_le (A : Op (Sector n)) (Z : Op (EnergyBasis n))
    (hZ : WildeQIT.IsDensityOperator Z) : |(Lift A * Z).trace.re| ≤ ‖A‖ := by
  unfold Lift
  rw [← tr_ptrace]
  refine (Complex.abs_re_le_norm _).trans ((tr_mul_psd_le A _ (ptrace_psd Z hZ.1)).trans ?_)
  rw [ptrace_trace, hZ.2, Complex.one_re, mul_one]

theorem step_bound (K Kt Ka : Op (Sector n)) (hK : K = Kt + Ka)
    (X Y : Op (EnergyBasis n)) (hX : WildeQIT.IsDensityOperator X) (hY : WildeQIT.IsDensityOperator Y)
    (hinv : (Lift Ka * Y).trace = (Lift Ka * X).trace) :
    |(Lift K * Y).trace.re - (Lift K * X).trace.re| ≤ 2 * ‖Kt‖ := by
  have hL : Lift K = Lift Kt + Lift Ka := by unfold Lift; rw [hK, kronecker_add]
  rw [hL, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, hinv, Complex.add_re, Complex.add_re]
  have h1 := lift_tr_le Kt Y hY
  have h2 := lift_tr_le Kt X hX
  calc _ = |(Lift Kt * Y).trace.re - (Lift Kt * X).trace.re| := by ring_nf
    _ ≤ |(Lift Kt * Y).trace.re| + |(Lift Kt * X).trace.re| := abs_sub _ _
    _ ≤ 2 * ‖Kt‖ := by linarith


theorem swapped_invol (k : ℕ) : Function.Involutive (swapped n k) := by
  intro i
  obtain ⟨a, b, c⟩ := i
  simp only [swapped, Prod.mk.injEq, and_true]
  constructor <;> funext q <;> by_cases h : q.1.val = k <;> simp [h]

theorem swap_step (Ω Δ : ℝ) (D : Database n) {k : ℕ} (hk : k ≤ n)
    (X : Op (EnergyBasis n)) (hX : WildeQIT.IsDensityOperator X) :
    WildeQIT.IsDensityOperator (boundaryMap n (.swap k) X) ∧
    |(Lift (sectorHamiltonian n Ω Δ D) * boundaryMap n (.swap k) X).trace.re -
      (Lift (sectorHamiltonian n Ω Δ D) * X).trace.re| ≤
      2 * ‖touchHamiltonian n Ω Δ D (rootSupport n (.swap k))‖ := by
  have hb : boundaryMap n (.swap k) X = X.submatrix (swapped n k) (swapped n k) := rfl
  have hinv := swapped_invol (n := n) k
  have hd : WildeQIT.IsDensityOperator (boundaryMap n (.swap k) X) := by
    rw [hb]
    exact ⟨hX.1.submatrix _, by rw [trace_submatrix_inv' _ hinv, hX.2]⟩
  refine ⟨hd, ?_⟩
  obtain ⟨B, hK, hB⟩ := decomp Ω Δ D (rootSupport n (.swap k))
  have hS : ∀ q, q ∈ rootSupport n (.swap k) ↔ ∃ b, q = portQ n k b := by
    intro q
    simp only [rootSupport, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h) <;> exact ⟨_, h⟩
    · rintro ⟨b, rfl⟩; cases b <;> simp
  obtain ⟨P0, P1⟩ := sector_port D hk _ hS B hB
  have hL := swap_inv (fun q : Ports n => q.1.val = k) (swapped n k)
    (fun i q hq => by simp [swapped, hq]) (fun i q hq => by simp [swapped, hq]) (fun i => rfl)
    (sectorMatrix n D B) P0 P1
  refine step_bound _ _ _ hK X _ hX hd ?_
  rw [hb]
  exact trace_submatrix_inv _ hinv _ X hL

theorem rep_step (Ω Δ : ℝ) (D : Database n) (R : Finset (Auxiliary n))
    (c : Auxiliary n → Bool) (S : Finset (Qubit n)) (hS : ∀ q, q ∈ S ↔ ∃ c ∈ R, q = Sum.inr (Sum.inl c))
    (X Y : Op (EnergyBasis n)) (hX : WildeQIT.IsDensityOperator X)
    (hY : ∀ i j, Y i j = replace R c (fun a b => X (i.1,(i.2.1,a)) (j.1,(j.2.1,b))) i.2.2 j.2.2) :
    WildeQIT.IsDensityOperator Y ∧
    |(Lift (sectorHamiltonian n Ω Δ D) * Y).trace.re - (Lift (sectorHamiltonian n Ω Δ D) * X).trace.re| ≤
      2 * ‖touchHamiltonian n Ω Δ D S‖ := by
  have hYk : Y = ∑ w, (krausM R c w * X * (krausM R c w)ᴴ : Op (EnergyBasis n)) := by
    ext i j; rw [hY]; exact rep_eq_kraus R c X i j
  have hd : WildeQIT.IsDensityOperator Y := by
    refine ⟨hYk ▸ kraus_psd R c X hX.1, ?_⟩
    rw [hYk, ← Matrix.one_mul (∑ w, _), kraus_trace, kraus_one, Matrix.one_mul, hX.2]
  refine ⟨hd, ?_⟩
  obtain ⟨B, hK, hB⟩ := decomp Ω Δ D S
  obtain ⟨S0, S1⟩ := sector_aux D R S hS B hB
  refine step_bound _ _ _ hK X _ hX hd ?_
  rw [hYk]
  unfold Lift
  rw [kraus_trace, kraus_inv_lift R c _ S0 S1]


theorem e_unitary {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (t : ℝ) (hA : A.IsHermitian) :
    (evolve A t).conjTranspose * evolve A t = 1 := by
  unfold evolve
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq]
  have hs : star (-(t:ℂ) * Complex.I) = -(-(t:ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal]
  rw [hs]
  have hc : Commute ((-(-(t:ℂ) * Complex.I)) • A) ((-(t:ℂ) * Complex.I) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hc, neg_smul, neg_add_cancel, NormedSpace.exp_zero]

theorem e_comm {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (t : ℝ) :
    evolve A t * A = A * evolve A t := by
  unfold evolve
  exact (Commute.smul_left (Commute.refl A) _).exp_left

theorem lift_mul (A B : Op (Sector n)) : Lift A * Lift B = Lift (A * B) := by
  unfold Lift; rw [← mul_kronecker_mul, Matrix.one_mul]

theorem lift_ct (A : Op (Sector n)) : (Lift A)ᴴ = Lift Aᴴ := by
  unfold Lift; rw [conjTranspose_kronecker, conjTranspose_one]

theorem extend_conj_gen {r a : Type} [Fintype r] [DecidableEq r] [Fintype a] (U : Matrix a a ℂ)
    (X : Matrix (r × a) (r × a) ℂ) :
    extend (conjugate U) X = ((1 : Matrix r r ℂ) ⊗ₖ U) * X * ((1 : Matrix r r ℂ) ⊗ₖ U)ᴴ := by
  ext u v
  simp only [extend, conjugate, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single v.1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [if_true]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Matrix.mul_apply (M := U) (N := Matrix.of fun i j => X (u.1, i) (v.1, j))

theorem extend_conj_eq (U : Op (Sector n)) (X : Op (EnergyBasis n)) :
    extend (conjugate U) X = Lift U * X * (Lift U)ᴴ :=
  extend_conj_gen U X

theorem free_step (Ω Δ : ℝ) (D : Database n) (t : ℝ) (X : Op (EnergyBasis n))
    (hX : WildeQIT.IsDensityOperator X) :
    WildeQIT.IsDensityOperator (extend (conjugate (evolve (sectorHamiltonian n Ω Δ D) t)) X) ∧
    (Lift (sectorHamiltonian n Ω Δ D) * extend (conjugate (evolve (sectorHamiltonian n Ω Δ D) t)) X).trace =
      (Lift (sectorHamiltonian n Ω Δ D) * X).trace := by
  set K := sectorHamiltonian n Ω Δ D
  set U := evolve K t
  have hU : Uᴴ * U = 1 := e_unitary K t (K_herm Ω Δ D)
  have hKU : U * K = K * U := e_comm K t
  rw [extend_conj_eq]
  refine ⟨⟨hX.1.mul_mul_conjTranspose_same _, ?_⟩, ?_⟩
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, lift_ct, lift_mul, hU]
    unfold Lift; rw [one_kronecker_one, Matrix.one_mul, hX.2]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      lift_ct, lift_mul, lift_mul, Matrix.mul_assoc, ← hKU, ← Matrix.mul_assoc, hU, Matrix.one_mul]


def GoodOp (n : ℕ) (op : RootOperation) : Prop :=
  (∃ k ≤ n, op = .swap k) ∨ op = .prepare ∨ op = .reset 0 ∨ op = .reset (length n)

def GoodEv (n : ℕ) (e : QueryEvent) : Prop := e = .free ∨ ∃ op, GoodOp n op ∧ e = .boundary op

theorem events_good : ∀ e ∈ events n, GoodEv n e := by
  intro e he
  simp only [events, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with ((⟨k, hk, rfl⟩ | rfl | rfl) | ⟨k, hk, rfl⟩) | rfl | rfl
  · exact Or.inr ⟨_, Or.inl ⟨k, by omega, rfl⟩, rfl⟩
  · exact Or.inr ⟨_, Or.inr (Or.inl rfl), rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, Or.inl ⟨k, by omega, rfl⟩, rfl⟩
  · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

theorem rootOps_good : ∀ op ∈ rootOperations n, GoodOp n op := by
  intro op hop
  simp only [rootOperations, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hop
  rcases hop with ((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl | rfl
  · exact Or.inl ⟨k, by omega, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨k, by omega, rfl⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem rootSupport_prep (q : Qubit n) :
    q ∈ rootSupport n .prepare ↔ ∃ c ∈ rootCarrier n 0, q = Sum.inr (Sum.inl c) := by
  simp only [rootSupport, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩

theorem rootSupport_reset (l : ℕ) (q : Qubit n) :
    q ∈ rootSupport n (.reset l) ↔ ∃ c ∈ rootCarrier n l, q = Sum.inr (Sum.inl c) := by
  simp only [rootSupport, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩

theorem replace_inst {Q : Type} (f1 f2 : Fintype Q) (i1 i2 : DecidableEq Q) (R : Finset Q) (c : Q → Bool) :
    @replace Q f1 i1 R c = @replace Q f2 i2 R c := by
  cases Subsingleton.elim f1 f2; cases Subsingleton.elim i1 i2; rfl

theorem bm_prep1 (X : Op (EnergyBasis n)) (i j : EnergyBasis n) :
    boundaryMap n .prepare X i j =
      prepareCarrier n (fun a b => X (i.1,(i.2.1,a)) (j.1,(j.2.1,b))) i.2.2 j.2.2 := rfl

theorem prep_eq : prepareCarrier n = replace (rootCarrier n 0) (startCarrier n) := by
  unfold prepareCarrier; exact replace_inst _ _ _ _ _ _

theorem bm_prep_eq (X : Op (EnergyBasis n)) (i j : EnergyBasis n) :
    boundaryMap n .prepare X i j = replace (rootCarrier n 0) (startCarrier n)
      (fun a b => X (i.1,(i.2.1,a)) (j.1,(j.2.1,b))) i.2.2 j.2.2 := by
  rw [bm_prep1, prep_eq]

theorem op_step (Ω Δ : ℝ) (D : Database n) (op : RootOperation) (hop : GoodOp n op)
    (X : Op (EnergyBasis n)) (hX : WildeQIT.IsDensityOperator X) :
    WildeQIT.IsDensityOperator (boundaryMap n op X) ∧
    |(Lift (sectorHamiltonian n Ω Δ D) * boundaryMap n op X).trace.re -
      (Lift (sectorHamiltonian n Ω Δ D) * X).trace.re| ≤
      2 * ‖touchHamiltonian n Ω Δ D (rootSupport n op)‖ := by
  rcases hop with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · exact swap_step Ω Δ D hk X hX
  · have := rep_step Ω Δ D (rootCarrier n 0) (startCarrier n) _ (rootSupport_prep) X (boundaryMap n .prepare X) hX
      (fun i j => bm_prep_eq X i j)
    exact this
  · exact rep_step Ω Δ D (rootCarrier n 0) (fun _ => false) _ (rootSupport_reset 0) X _ hX
      (fun i j => by unfold boundaryMap; congr)
  · exact rep_step Ω Δ D (rootCarrier n (length n)) (fun _ => false) _ (rootSupport_reset (length n)) X _ hX
      (fun i j => by unfold boundaryMap; congr)

theorem ev_density (Ω Δ : ℝ) (D : Database n) (e : QueryEvent) (he : GoodEv n e)
    (X : Op (EnergyBasis n)) (hX : WildeQIT.IsDensityOperator X) :
    WildeQIT.IsDensityOperator (eventMap n Ω Δ D e X) := by
  rcases he with rfl | ⟨op, hop, rfl⟩
  · exact (free_step Ω Δ D _ X hX).1
  · exact (op_step Ω Δ D op hop X hX).1

theorem state_density (Ω Δ : ℝ) (D : Database n) (X : Op (EnergyBasis n))
    (hX : WildeQIT.IsDensityOperator X) (j : ℕ) : WildeQIT.IsDensityOperator (energyState n j Ω Δ D X) := by
  unfold energyState
  have : ∀ (l : List QueryEvent), (∀ e ∈ l, GoodEv n e) → ∀ Y, WildeQIT.IsDensityOperator Y →
      WildeQIT.IsDensityOperator (l.foldl (fun σ e => eventMap n Ω Δ D e σ) Y) := by
    intro l
    induction l with
    | nil => intro _ Y hY; exact hY
    | cons e l ih =>
      intro hl Y hY
      rw [List.foldl_cons]
      exact ih (fun e' he' => hl e' (by simp [he'])) _ (ev_density Ω Δ D e (hl e (by simp)) Y hY)
  exact this _ (fun e he => events_good e (List.mem_of_mem_take he)) X hX

theorem state_succ (Ω Δ : ℝ) (D : Database n) (X : Op (EnergyBasis n)) (j : ℕ) (hj : j < (events n).length) :
    energyState n (j+1) Ω Δ D X = eventMap n Ω Δ D (events n)[j] (energyState n j Ω Δ D X) := by
  unfold energyState
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.foldl_append]
  rfl

theorem boundary_bound (Ω Δ : ℝ) (D : Database n) (ρ : Op (EnergyBasis n)) (hρ : WildeQIT.IsDensityOperator ρ)
    (j : ℕ) (hj : j < (events n).length) (op : RootOperation) (he : (events n)[j] = .boundary op) :
    |expectedEnergy n Ω Δ D (energyState n (j+1) Ω Δ D ρ) - expectedEnergy n Ω Δ D (energyState n j Ω Δ D ρ)| ≤
      2 * ‖touchHamiltonian n Ω Δ D (rootSupport n op)‖ := by
  have hgood : GoodOp n op := by
    rcases events_good _ (List.getElem_mem hj) with h | ⟨op', hop', h⟩
    · rw [he] at h; cases h
    · rw [he] at h; cases h; exact hop'
  rw [state_succ Ω Δ D ρ j hj, he, E_eq, E_eq]
  exact (op_step Ω Δ D op hgood _ (state_density Ω Δ D ρ hρ j)).2


theorem finRange_map_getElem {α β : Type} (l : List α) (g : α → β) :
    (List.finRange l.length).map (fun j => g l[j]) = l.map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

def gEv (n : ℕ) (Ω Δ : ℝ) (D : Database n) : QueryEvent → ℝ
  | .free => 0
  | .boundary op => 2 * ‖touchHamiltonian n Ω Δ D (rootSupport n op)‖

theorem cost_le (Ω Δ : ℝ) (D : Database n) (ρ : Op (EnergyBasis n)) (hρ : WildeQIT.IsDensityOperator ρ) :
    boundaryCost n Ω Δ D ρ ≤
      ((rootOperations n).map fun op => 2 * ‖touchHamiltonian n Ω Δ D (rootSupport n op)‖).sum := by
  unfold boundaryCost
  refine (List.sum_le_sum (g := fun j : Fin (events n).length => gEv n Ω Δ D (events n)[j]) ?_).trans ?_
  · intro j _
    have key : ∀ e, (events n)[j] = e →
        (match e with
          | .free => (0:ℝ)
          | .boundary _ => |expectedEnergy n Ω Δ D (energyState n (j.val+1) Ω Δ D ρ) -
              expectedEnergy n Ω Δ D (energyState n j Ω Δ D ρ)|) ≤ gEv n Ω Δ D e := by
      intro e he
      cases e with
      | free => simp [gEv]
      | boundary op =>
        exact boundary_bound Ω Δ D ρ hρ j.val j.2 op (by simpa using he)
    exact key _ rfl
  · rw [finRange_map_getElem]
    simp [events, rootOperations, gEv, List.map_append, List.sum_append, List.map_map, Function.comp_def]


theorem port_hex (k : ℕ) (S : Finset (Qubit n)) (hS : ∀ q ∈ S, ∃ b, q = portQ n k b) :
    ∀ j < length n, ∀ t ∈ transitions n j, ¬ Disjoint t.support S → IsExch n j := by
  intro j _ t ht h
  obtain ⟨q, hq1, hq2⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨b, rfl⟩ := hS q hq2
  rcases (good_of_mem ht).2.1 _ hq1 with ⟨p', s, h⟩ | ⟨p', s, h⟩ | ⟨x, h⟩ | ⟨x, h⟩ | ⟨k', b', into, d, h, hs⟩
  · simp [portQ, carrierQ] at h
  · simp [portQ, carrierQ] at h
  · simp [portQ] at h
  · simp [portQ] at h
  · rcases hs with hs | ⟨_, hs⟩
    · exact ⟨_, _, _, hs⟩
    · exact ⟨_, _, _, hs⟩

theorem root_hex (hn : 1 ≤ n) (l : ℕ) (hl : l = 0 ∨ l = length n) (S : Finset (Qubit n))
    (hS : ∀ q ∈ S, ∃ c ∈ rootCarrier n l, q = Sum.inr (Sum.inl c)) :
    ∀ j < length n, ∀ t ∈ transitions n j, ¬ Disjoint t.support S → IsExch n j := by
  intro j hj t ht h
  rcases root_touch l j hj S hS t ht h with h1 | h1
  · rcases hl with rfl | rfl
    · subst h1; exact ⟨_, _, _, sched_zero hn⟩
    · omega
  · rcases hl with rfl | rfl
    · omega
    · have : j = length n - 1 := by omega
      subst this; exact ⟨_, _, _, sched_last' hn⟩

theorem rootCarrier_card (l : ℕ) (hl : l ≤ length n) : (rootCarrier n l).card = 3 := by
  have e : rootCarrier n l = (Finset.univ : Finset (Fin 3)).image
      (fun s => (Sum.inl ⟨⟨l, by omega⟩, (fun _ => false, s)⟩ : Auxiliary n)) := by
    ext c
    constructor
    · intro h
      unfold rootCarrier at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      rcases c with ⟨⟨kv, kh⟩, v, s⟩ | x
      · simp only at h
        obtain ⟨h1, h2⟩ := h
        subst h1; subst h2
        exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      · simp at h
    · intro h
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
      unfold rootCarrier
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [e, Finset.card_image_of_injective]
  · simp
  · intro s s' h
    simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
    exact h

theorem card_prep : (rootSupport n .prepare).card = 3 := by
  simp only [rootSupport]
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), rootCarrier_card 0 (by omega)]

theorem card_reset (l : ℕ) (hl : l ≤ length n) : (rootSupport n (.reset l)).card = 3 := by
  simp only [rootSupport]
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), rootCarrier_card l hl]

theorem card_swap (k : ℕ) : (rootSupport n (.swap k)).card = 2 := by
  unfold rootSupport
  rw [Finset.card_pair]
  simp [portQ]

theorem swap_norm {Ω Δ : ℝ} (hΩ : 0 ≤ Ω) (hΔ : 0 ≤ Δ) (D : Database n) {k : ℕ} (hk : k ≤ n) :
    ‖touchHamiltonian n Ω Δ D (rootSupport n (.swap k))‖ ≤ 2 * jStar n Ω * 4 + 2 * Δ * 2 := by
  have hS : ∀ q ∈ rootSupport n (.swap k), ∃ b, q = portQ n k b := by
    intro q hq
    simp only [rootSupport, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h <;> exact ⟨_, h⟩
  have := touch_norm hΩ hΔ D _ 4 (port_hex k _ hS) (fun p hp => port_count k hk _ hS p hp)
  rw [card_swap] at this
  exact_mod_cast this

theorem root_norm {Ω Δ : ℝ} (hΩ : 0 ≤ Ω) (hΔ : 0 ≤ Δ) (D : Database n) (hn : 1 ≤ n) (op : RootOperation)
    (hop : op = .prepare ∨ op = .reset 0 ∨ op = .reset (length n)) :
    ‖touchHamiltonian n Ω Δ D (rootSupport n op)‖ ≤ 2 * jStar n Ω * 2 + 2 * Δ * 3 := by
  rcases hop with rfl | rfl | rfl
  · have hS : ∀ q ∈ rootSupport n .prepare, ∃ c ∈ rootCarrier n 0, q = Sum.inr (Sum.inl c) :=
      fun q hq => (rootSupport_prep q).mp hq
    have := touch_norm hΩ hΔ D _ 2 (root_hex hn 0 (Or.inl rfl) _ hS) (fun p hp => root_count0 hn _ hS p hp)
    rw [card_prep] at this
    exact_mod_cast this
  · have hS : ∀ q ∈ rootSupport n (.reset 0), ∃ c ∈ rootCarrier n 0, q = Sum.inr (Sum.inl c) :=
      fun q hq => (rootSupport_reset 0 q).mp hq
    have := touch_norm hΩ hΔ D _ 2 (root_hex hn 0 (Or.inl rfl) _ hS) (fun p hp => root_count0 hn _ hS p hp)
    rw [card_reset 0 (by omega)] at this
    exact_mod_cast this
  · have hS : ∀ q ∈ rootSupport n (.reset (length n)), ∃ c ∈ rootCarrier n (length n),
        q = Sum.inr (Sum.inl c) := fun q hq => (rootSupport_reset _ q).mp hq
    have := touch_norm hΩ hΔ D _ 2 (root_hex hn _ (Or.inr rfl) _ hS) (fun p hp => root_countL hn _ hS p hp)
    rw [card_reset _ le_rfl] at this
    exact_mod_cast this

def betaOp (J Δ : ℝ) : RootOperation → ℝ
  | .swap _ => 2 * (2 * J * 4 + 2 * Δ * 2)
  | _ => 2 * (2 * J * 2 + 2 * Δ * 3)

theorem budget_le {Ω Δ : ℝ} (hΩ : 0 ≤ Ω) (hΔ : 0 ≤ Δ) (D : Database n) (hn : 1 ≤ n) :
    ((rootOperations n).map fun op => 2 * ‖touchHamiltonian n Ω Δ D (rootSupport n op)‖).sum ≤
      (4*n+13) * (4*Δ + 8*jStar n Ω) := by
  refine (List.sum_le_sum (g := betaOp (jStar n Ω) Δ) ?_).trans ?_
  · intro op hop
    rcases rootOps_good op hop with ⟨k, hk, rfl⟩ | h
    · simp only [betaOp]; linarith [swap_norm hΩ hΔ D hk]
    · have := root_norm hΩ hΔ D hn op h
      rcases h with rfl | rfl | rfl <;> simp only [betaOp] <;> linarith
  · simp [rootOperations, betaOp, List.map_append, List.sum_append, Function.comp_def]
    have := jStar_nonneg (n := n) Ω
    nlinarith

theorem card_sum (hn : 1 ≤ n) : ((rootOperations n).map fun op => (rootSupport n op).card).sum = 4*n+13 := by
  simp only [rootOperations, List.map_append, List.sum_append, List.map_map, Function.comp_def, card_swap,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, card_prep, card_reset 0 (by omega : 0 ≤ length n),
    card_reset _ (le_refl (length n))]
  simp
  ring

theorem ops_length : (rootOperations n).length = 2*n+5 := by
  simp [rootOperations]; ring

theorem spec_to_norm (i : DecidableEq (Sector n)) (A : Op (Sector n)) : @spectralNorm _ _ i A = ‖A‖ := by
  cases Subsingleton.elim i (inferInstance : DecidableEq (Sector n)); rfl

theorem evolve_to (i : DecidableEq (Sector n)) (H : Op (Sector n)) (t : ℝ) : @evolve _ _ i H t = evolve H t := by
  cases Subsingleton.elim i (inferInstance : DecidableEq (Sector n)); rfl

end ENERGYD
end


-- ===== ENERGY_final =====
open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
open ScalablePassiveQRAM.Device
local instance energyFinalDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance energyFinalDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution :
    (∀ (n : ℕ), 1 ≤ n → ∀ (Ω Δ : ℝ), 0 < Ω → 0 ≤ Δ → ∀ (D : Database n),
      ((rootOperations n).map fun op => (rootSupport n op).card).sum = 4*n+13 ∧
      (rootOperations n).length = 2*n+5 ∧
      touchBudget n Ω Δ D ≤ (4*n+13)*(4*Δ+8*jStar n Ω) ∧
      (∀ (ρ : Op (EnergyBasis n)) (j : Fin (events n).length) (op : RootOperation),
        WildeQIT.IsDensityOperator ρ → (events n)[j] = .boundary op →
        |expectedEnergy n Ω Δ D (energyState n (j.val+1) Ω Δ D ρ) -
          expectedEnergy n Ω Δ D (energyState n j Ω Δ D ρ)| ≤
            2 * spectralNorm (touchHamiltonian n Ω Δ D (rootSupport n op))) ∧
      (∀ ρ : Op (EnergyBasis n), WildeQIT.IsDensityOperator ρ →
        boundaryCost n Ω Δ D ρ ≤ touchBudget n Ω Δ D) ∧
      (∀ (ρ : Op (EnergyBasis n)) (t : ℝ), WildeQIT.IsDensityOperator ρ →
        expectedEnergy n Ω Δ D (extend (conjugate (evolve (sectorHamiltonian n Ω Δ D) t)) ρ) =
          expectedEnergy n Ω Δ D ρ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (Ω Δ : ℝ), 0 < Ω → 0 ≤ Δ →
      ∀ (D : Database n) (ρ : Op (EnergyBasis n)), WildeQIT.IsDensityOperator ρ →
        boundaryCost n Ω Δ D ρ ≤ C*n*(Δ+jStar n Ω)) := by
  have hB : ∀ (n : ℕ), 1 ≤ n → ∀ (Ω Δ : ℝ), 0 < Ω → 0 ≤ Δ → ∀ (D : Database n),
      touchBudget n Ω Δ D ≤ (4*n+13)*(4*Δ+8*jStar n Ω) := by
    intro n hn Ω Δ hΩ hΔ D
    unfold touchBudget
    simp only [ENERGYD.spec_to_norm]
    exact ENERGYD.budget_le hΩ.le hΔ D hn
  have hC : ∀ (n : ℕ), ∀ (Ω Δ : ℝ) (D : Database n) (ρ : Op (EnergyBasis n)), WildeQIT.IsDensityOperator ρ →
      boundaryCost n Ω Δ D ρ ≤ touchBudget n Ω Δ D := by
    intro n Ω Δ D ρ hρ
    unfold touchBudget
    simp only [ENERGYD.spec_to_norm]
    exact ENERGYD.cost_le Ω Δ D ρ hρ
  refine ⟨fun n hn Ω Δ hΩ hΔ D => ⟨ENERGYD.card_sum hn, ENERGYD.ops_length, hB n hn Ω Δ hΩ hΔ D, ?_,
    fun ρ hρ => hC n Ω Δ D ρ hρ, ?_⟩, ⟨136, by norm_num, ?_⟩⟩
  · intro ρ j op hρ hj
    rw [ENERGYD.spec_to_norm]
    exact ENERGYD.boundary_bound Ω Δ D ρ hρ j.val j.2 op (by simpa using hj)
  · intro ρ t hρ
    rw [ENERGYD.evolve_to, ENERGYD.E_eq, ENERGYD.E_eq]
    exact congrArg Complex.re (ENERGYD.free_step Ω Δ D t ρ hρ).2
  · intro n hn Ω Δ hΩ hΔ D ρ hρ
    have h1 := hC n Ω Δ D ρ hρ
    have h2 := hB n hn Ω Δ hΩ hΔ D
    have hJ := ENERGYD.jStar_nonneg (n := n) Ω
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (4*(n:ℝ)+13)*(4*Δ+8*jStar n Ω) ≤ 136*n*(Δ+jStar n Ω) := by
      have ha : 4*(n:ℝ)+13 ≤ 17*n := by linarith
      have hb : 4*Δ+8*jStar n Ω ≤ 8*(Δ+jStar n Ω) := by linarith
      have hc : 0 ≤ 4*Δ+8*jStar n Ω := by linarith
      calc (4*(n:ℝ)+13)*(4*Δ+8*jStar n Ω) ≤ 17*n*(4*Δ+8*jStar n Ω) := mul_le_mul_of_nonneg_right ha hc
        _ ≤ 17*n*(8*(Δ+jStar n Ω)) := mul_le_mul_of_nonneg_left hb (by linarith)
        _ = 136*n*(Δ+jStar n Ω) := by ring
    linarith
