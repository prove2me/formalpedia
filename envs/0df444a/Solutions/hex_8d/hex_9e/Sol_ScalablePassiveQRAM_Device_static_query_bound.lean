-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.static_query_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:40:16.88028+00:00
-- url     : https://prove2.me/submissions/d9d2d9f8-06f1-42fd-a797-cab46cd29490

import Theorems.hex_6f.hex_9c.Thm_ScalablePassiveQRAM_Device_algorithm_hybrid
import Theorems.hex_93.hex_5a.Thm_ScalablePassiveQRAM_Device_branch_separation
import Theorems.hex_f5.hex_a0.Thm_ScalablePassiveQRAM_Device_deterministic_transfer
import Theorems.hex_dc.hex_b2.Thm_ScalablePassiveQRAM_Device_final_history
import Theorems.hex_e4.hex_91.Thm_ScalablePassiveQRAM_Device_matrix_exp_toolkit
import Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit
import Mathlib

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
local instance statHermDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance statHermDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

def Gx {n : ℕ} (E : StaticErrors n) (x : Address n) : Finset (Fin E.count) :=
  Finset.univ.filter fun α => Disjoint (E.support α) (extendedFootprint n x)

def Kx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : Op (Recorded n) :=
  recordedHamiltonian n Ω Δ + ∑ α ∈ Gx E x, E.term α

def Khat {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : Op (Recorded n) :=
  fun i j => if i.1 = j.1 then Kx E Ω Δ i.1 i j else 0

def compress {n : ℕ} (K : Op (Recorded n)) : Op (Retained n) :=
  fun u v => K ((fun _ => false), ((fun _ => false), u)) ((fun _ => false), ((fun _ => false), v))

def rootSet (n : ℕ) : Finset (Auxiliary n) := rootCarrier n 0 ∪ rootCarrier n (length n)

def rootVac (n : ℕ) : Op (Retained n) :=
  Matrix.diagonal fun u => if ∀ q ∈ rootSet n, u.1 q = false then 1 else 0

def Kid {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : Op (Retained n) :=
  rootVac n * compress (realizedHamiltonian E Ω Δ) * rootVac n

def Kidx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : Op (Retained n) :=
  rootVac n * compress (Kx E Ω Δ x) * rootVac n

def cleanVec {n : ℕ} (D : Database n) : Retained n → ℂ := ket ((fun _ => false), D)

def Xi {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (D : Database n) (k : ℕ) : Retained n → ℂ :=
  evolve (Kid E Ω Δ) (k * (Real.pi / Ω)) *ᵥ cleanVec D

def setOp {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (c : q → Bool) : Op (q → Bool) :=
  fun u u' => if (∀ s ∈ S, u s = c s) ∧ u' = (fun s => if s ∈ S then false else u s) then 1 else 0

def endCarrier (n : ℕ) : AuxBasis n := fun q => match q with
  | .inl ⟨j,v,s⟩ => decide (j.val = length n ∧ v = (fun _ => false) ∧ s = 0)
  | _ => false

def auxLift {n : ℕ} (A : Op (AuxBasis n)) : Op (Logical n × Retained n) :=
  fun i j => if i.1 = j.1 ∧ i.2.2 = j.2.2 then A i.2.1 j.2.1 else 0

def P0 (n : ℕ) : Op (Logical n × Retained n) := auxLift (setOp (rootCarrier n 0) (startCarrier n))
def FL (n : ℕ) : Op (Logical n × Retained n) := auxLift (setOp (rootSet n) (endCarrier n))

def Mop {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : Matrix (Recorded n) (Logical n × Retained n) ℂ :=
  evolve (realizedHamiltonian E Ω Δ) (Real.pi / Ω) * recordEncoding n * P0 n

def Gop (n : ℕ) : Matrix (Recorded n) (Logical n × Retained n) ℂ := recordEncoding n * FL n

def Ch (n : ℕ) : Map (Recorded n) (Logical n × Retained n) :=
  fun X => extend (resetRetained n) (recordedDecode n X)

def lift {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (φ : R × a → ℂ) : R × b → ℂ :=
  fun i => ∑ j, M i.2 j * φ (i.1, j)

def sigmaD {n : ℕ} (D : Database n) (l : Logical n) : Logical n := (l.1, xor l.2 (D l.1))

def gphase {n : ℕ} (Ω Δ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((phase (length n) - Real.pi / Ω * ((n+2 : ℕ) : ℝ) * Δ : ℝ) : ℂ))

lemma herm_list_sum {a : Type} (l : List (Op a)) (h : ∀ M ∈ l, M.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil => simp [Matrix.IsHermitian]
  | cons M t ih =>
    rw [List.sum_cons]
    exact (h M (by simp)).add (ih (fun N hN => h N (by simp [hN])))

lemma herm_interaction {n : ℕ} (Ω : ℝ) (j : ℕ) (t : Transition n) :
    (interaction n Ω j t).IsHermitian := by
  unfold interaction Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, add_comm]

lemma herm_hamiltonian (n : ℕ) (Ω : ℝ) : (hamiltonian n Ω).IsHermitian := by
  unfold hamiltonian
  apply herm_list_sum
  intro M hM
  simp only [List.mem_map] at hM
  obtain ⟨j, -, rfl⟩ := hM
  apply herm_list_sum
  intro N hN
  simp only [List.mem_map] at hN
  obtain ⟨t, -, rfl⟩ := hN
  exact herm_interaction Ω j t

lemma herm_number {n : ℕ} (q : Qubit n) : (number q).IsHermitian := by
  ext u v
  simp only [number, onQubit, Matrix.conjTranspose_apply]
  by_cases h1 : ∀ r, r ≠ q → u r = v r
  · have h2 : ∀ r, r ≠ q → v r = u r := fun r hr => (h1 r hr).symm
    rw [if_pos h2, if_pos h1]
    simp only [outer, ket]
    split_ifs <;> simp
  · have h2 : ¬ ∀ r, r ≠ q → v r = u r := fun h => h1 (fun r hr => (h r hr).symm)
    rw [if_neg h2, if_neg h1]; simp

lemma herm_pinning (n : ℕ) (Δ : ℝ) : (pinning n Δ).IsHermitian := by
  classical
  unfold pinning Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  convert rfl using 1
  apply Finset.sum_congr rfl; intro q _
  rw [Matrix.conjTranspose_smul, (herm_number q).eq]
  congr 1
  rw [Complex.star_def]; simp [Complex.conj_ofReal]

lemma herm_physH (n : ℕ) (Ω Δ : ℝ) : (physicalHamiltonian n Ω Δ).IsHermitian :=
  (herm_hamiltonian n Ω).add (herm_pinning n Δ)

lemma herm_recH (n : ℕ) (Ω Δ : ℝ) : (recordedHamiltonian n Ω Δ).IsHermitian := by
  ext i j
  simp only [recordedHamiltonian, Matrix.conjTranspose_apply, fullMatrix]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    exact congrFun (congrFun (herm_physH n Ω Δ) _) _
  · have h' : ¬ j.1 = i.1 := fun e => h e.symm
    simp [h, h']

lemma herm_sum_terms {n : ℕ} (E : StaticErrors n) (s : Finset (Fin E.count)) :
    (∑ α ∈ s, E.term α).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun α _ => E.hermitian α)

lemma herm_realized {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) :
    (realizedHamiltonian E Ω Δ).IsHermitian :=
  (herm_recH n Ω Δ).add (by simpa using herm_sum_terms E Finset.univ)

lemma herm_Kx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : (Kx E Ω Δ x).IsHermitian :=
  (herm_recH n Ω Δ).add (herm_sum_terms E _)

lemma herm_Khat {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : (Khat E Ω Δ).IsHermitian := by
  ext i j
  simp only [Khat, Matrix.conjTranspose_apply]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    rw [← h]
    exact congrFun (congrFun (herm_Kx E Ω Δ i.1) i) j
  · have h' : ¬ j.1 = i.1 := fun e => h e.symm
    simp [h, h']

lemma herm_compress {n : ℕ} (K : Op (Recorded n)) (hK : K.IsHermitian) : (compress K).IsHermitian := by
  ext u v
  simp only [compress, Matrix.conjTranspose_apply]
  exact congrFun (congrFun hK _) _

lemma herm_rootVac (n : ℕ) : (rootVac n).IsHermitian := by
  unfold rootVac
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; funext u
  by_cases h : ∀ q ∈ rootSet n, u.1 q = false
  · simp only [Pi.star_apply]; rw [if_pos h]; simp
  · simp only [Pi.star_apply]; rw [if_neg h]; simp

lemma rootVac_idem (n : ℕ) : rootVac n * rootVac n = rootVac n := by
  unfold rootVac
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext u
  by_cases h : ∀ q ∈ rootSet n, u.1 q = false
  · rw [if_pos h]; simp
  · rw [if_neg h]; simp

lemma herm_sandwich {a : Type} [Fintype a] (P K : Op a) (hP : P.IsHermitian) (hK : K.IsHermitian) :
    (P * K * P).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hK.eq, Matrix.mul_assoc]

lemma herm_Kid {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : (Kid E Ω Δ).IsHermitian :=
  herm_sandwich _ _ (herm_rootVac n) (herm_compress _ (herm_realized E Ω Δ))

lemma herm_Kidx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : (Kidx E Ω Δ x).IsHermitian :=
  herm_sandwich _ _ (herm_rootVac n) (herm_compress _ (herm_Kx E Ω Δ x))

def vnorm {a : Type} [Fintype a] (v : a → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖^2)

lemma vsq_eq {a : Type} [Fintype a] (w : a → ℂ) : ((∑ i, ‖w i‖^2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
  push_cast
  unfold dotProduct
  apply Finset.sum_congr rfl; intro i _
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

lemma vnorm_unitary {a : Type} [Fintype a] [DecidableEq a] (U : Op a) (hU : U.conjTranspose * U = 1)
    (v : a → ℂ) : vnorm (U *ᵥ v) = vnorm v := by
  unfold vnorm; congr 1
  have h : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [← vsq_eq, ← vsq_eq] at h
  exact_mod_cast h

lemma evolve_unitary {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (hA : A.IsHermitian) (t : ℝ) :
    (evolve A t).conjTranspose * evolve A t = 1 :=
  (matrix_exp_toolkit.2.1 A t hA).1

lemma Xi_props {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (D : Database n) (k : ℕ) :
    vnorm (Xi E Ω Δ D k) = 1 ∧ ∀ u, Xi E Ω Δ D k u ≠ 0 → ∀ q ∈ rootSet n, u.1 q = false := by
  constructor
  · unfold Xi
    rw [vnorm_unitary _ (evolve_unitary _ (herm_Kid E Ω Δ) _)]
    unfold vnorm cleanVec ket
    rw [Finset.sum_eq_single ((fun _ => false), D)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · have hc : Kid E Ω Δ * rootVac n = rootVac n * Kid E Ω Δ := by
      unfold Kid
      simp only [Matrix.mul_assoc, rootVac_idem]
      rw [← Matrix.mul_assoc (rootVac n) (rootVac n), rootVac_idem]
    have hcomm := matrix_exp_toolkit.2.2.2.1 (Kid E Ω Δ) (rootVac n) (k * (Real.pi / Ω)) hc
    have hvac : rootVac n *ᵥ cleanVec D = cleanVec D := by
      funext u
      simp only [rootVac, Matrix.mulVec_diagonal, cleanVec, ket]
      by_cases hu : u = ((fun _ => false), D)
      · subst hu; simp [rootSet]
      · simp [hu]
    have hfix : rootVac n *ᵥ Xi E Ω Δ D k = Xi E Ω Δ D k := by
      unfold Xi
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hvac]
    intro u hu
    rw [← hfix] at hu
    simp only [rootVac, Matrix.mulVec_diagonal] at hu
    by_contra hcon
    rw [if_neg hcon] at hu
    simp at hu

lemma tn_zero {a : Type} [Fintype a] [DecidableEq a] : WildeQIT.traceNorm (0 : Op a) = 0 := by
  have := trace_norm_toolkit.2.1 (0:ℂ) (0 : Op a)
  simpa using this

lemma tn_sum {a ι : Type} [Fintype a] [DecidableEq a] (s : Finset ι) (X : ι → Op a) :
    WildeQIT.traceNorm (∑ k ∈ s, X k) ≤ ∑ k ∈ s, WildeQIT.traceNorm (X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tn_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (trace_norm_toolkit.1 _ _).trans (by linarith)

open scoped MatrixOrder in
theorem pure_reduction {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Λ : Op a → Op b) (hadd : ∀ X Y, Λ (X + Y) = Λ X + Λ Y) (ε : ℝ)
    (h : ∀ v : a → ℂ, WildeQIT.traceNorm (Λ (Matrix.vecMulVec v (star v))) ≤ ε * (vnorm v)^2)
    (η : Op a) (hη : WildeQIT.IsDensityOperator η) : WildeQIT.traceNorm (Λ η) ≤ ε := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hη.1.nonneg
  let v : a → (a → ℂ) := fun k i => star (B k i)
  have hdec : η = ∑ k, Matrix.vecMulVec (v k) (star (v k)) := by
    rw [hB]; ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, v, Matrix.sum_apply, Matrix.star_apply]
  have h0 : Λ 0 = 0 := by
    have := hadd 0 0; simp at this; exact this
  have hsum : ∀ s : Finset a, Λ (∑ k ∈ s, Matrix.vecMulVec (v k) (star (v k))) =
      ∑ k ∈ s, Λ (Matrix.vecMulVec (v k) (star (v k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hadd, ih]
  have htr : ∑ k, (vnorm (v k))^2 = 1 := by
    have ht := hη.2
    rw [hdec] at ht
    have e : ∀ k, (vnorm (v k))^2 = ∑ i, ‖v k i‖^2 := fun k => Real.sq_sqrt (by positivity)
    simp only [e]
    have : ((∑ k, ∑ i, ‖v k i‖^2 : ℝ) : ℂ) = 1 := by
      rw [← ht, Matrix.trace_sum]
      push_cast
      apply Finset.sum_congr rfl; intro k _
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    exact_mod_cast this
  rw [hdec, hsum]
  calc WildeQIT.traceNorm (∑ k, Λ (Matrix.vecMulVec (v k) (star (v k))))
      ≤ ∑ k, WildeQIT.traceNorm (Λ (Matrix.vecMulVec (v k) (star (v k)))) := tn_sum _ _
    _ ≤ ∑ k, ε * (vnorm (v k))^2 := Finset.sum_le_sum (fun k _ => h (v k))
    _ = ε := by rw [← Finset.mul_sum, htr, mul_one]

end ScalablePassiveQRAM.Device.STAT

open scoped BigOperators Matrix ComplexOrder Kronecker
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

def IsCh {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (Φ : Map a b) : Prop :=
  ∃ N : WildeQIT.QChannel a b, ∀ X, Φ X = N.apply X

lemma isCh_comp {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    (Φ : Map a b) (Ψ : Map b c) (hΦ : IsCh Φ) (hΨ : IsCh Ψ) : IsCh (fun X => Ψ (Φ X)) := by
  obtain ⟨N1, h1⟩ := hΦ
  obtain ⟨N2, h2⟩ := hΨ
  refine ⟨⟨N1.ι × N2.ι, fun p => N2.K p.2 * N1.K p.1, ?_⟩, fun X => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_mul]
    have : ∀ x : N1.ι, ∑ y : N2.ι, (N1.K x)ᴴ * (N2.K y)ᴴ * (N2.K y * N1.K x) =
        (N1.K x)ᴴ * (∑ y, (N2.K y)ᴴ * N2.K y) * N1.K x := by
      intro x
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [Matrix.mul_assoc]
    simp_rw [this, N2.complete, Matrix.mul_one]
    exact N1.complete
  · simp only [WildeQIT.QChannel.apply] at h1 h2 ⊢
    rw [h1, h2, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma isCh_conjugate {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) : IsCh (conjugate V) := by
  refine ⟨⟨Unit, fun _ => V, by simpa using hV⟩, fun X => ?_⟩
  simp [WildeQIT.QChannel.apply, conjugate]

lemma isCh_extend {a b r : Type} [Fintype a] [Fintype b] [Fintype r] [DecidableEq a] [DecidableEq r]
    (Φ : Map a b) (hΦ : IsCh Φ) : IsCh (extend (r := r) Φ) := by
  classical
  obtain ⟨N, h⟩ := hΦ
  refine ⟨⟨N.ι, fun i => (1 : Matrix r r ℂ) ⊗ₖ N.K i, ?_⟩, fun X => ?_⟩
  · have : ∀ i, ((1 : Matrix r r ℂ) ⊗ₖ N.K i)ᴴ * ((1 : Matrix r r ℂ) ⊗ₖ N.K i) =
        (1 : Matrix r r ℂ) ⊗ₖ ((N.K i)ᴴ * N.K i) := by
      intro i
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]; simp
    simp_rw [this]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    have hc := congrFun (congrFun N.complete p2) q2
    simp only [Matrix.sum_apply] at hc
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [← Finset.mul_sum, hc]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  · ext ⟨u1, u2⟩ ⟨v1, v2⟩
    simp only [extend]
    change Φ (Matrix.of fun i j => X (u1, i) (v1, j)) u2 v2 = _
    rw [h]
    simp only [WildeQIT.QChannel.apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul',
      Matrix.one_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_comm (γ := r)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm (γ := r)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma isCh_replace {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (c : q → Bool) :
    IsCh (replace S c) := by
  classical
  let fill : (q → Bool) → (q → Bool) := fun u0 s => if s ∈ S then c s else u0 s
  let upd : (q → Bool) → ({s // s ∈ S} → Bool) → (q → Bool) :=
    fun u w s => if h : s ∈ S then w ⟨s, h⟩ else u s
  let K : ({s // s ∈ S} → Bool) → Matrix (q → Bool) (q → Bool) ℂ := fun w =>
    Matrix.of fun u u0 => if (fun s : {s // s ∈ S} => u0 s.1) = w ∧ u = fill u0 then 1 else 0
  have hK : ∀ w u u0, K w u u0 = if (∀ s ∈ S, u s = c s) ∧ u0 = upd u w then 1 else 0 := by
    intro w u u0
    simp only [K, Matrix.of_apply]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      subst h2
      refine ⟨fun s hs => by simp [fill, hs], ?_⟩
      funext s
      by_cases hs : s ∈ S
      · simp only [upd, hs, dif_pos]; rw [← h1]
      · simp [upd, fill, hs]
    · rintro ⟨h1, h2⟩
      subst h2
      refine ⟨by funext s; simp [upd, s.2], ?_⟩
      funext s
      by_cases hs : s ∈ S
      · simp [fill, hs, h1 s hs]
      · simp [fill, upd, hs]
  refine ⟨⟨({s // s ∈ S} → Bool), K, ?_⟩, fun X => ?_⟩
  · ext u0 u0'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
    simp only [ite_and]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : u0 = u0'
    · subst h; simp
    · rw [if_neg h]
      split_ifs with h1 h2
      · exfalso; apply h
        funext s
        by_cases hs : s ∈ S
        · have := congrFun h1 ⟨s, hs⟩; simp at this; exact this.symm
        · have := congrFun h2 s; simpa [fill, hs] using this
      · rfl
      · rfl
  · ext u v
    have e1 : ∀ w, (K w * X * (K w)ᴴ) u v = if (∀ s ∈ S, u s = c s) ∧ (∀ s ∈ S, v s = c s) then
        X (upd u w) (upd v w) else 0 := by
      intro w
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK, apply_ite star, star_one,
        star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one]
      by_cases hu : ∀ s ∈ S, u s = c s
      · by_cases hv : ∀ s ∈ S, v s = c s
        · simp only [eq_true hu, eq_true hv, true_and, and_self, if_true, Finset.sum_ite_eq',
            Finset.mem_univ]
        · simp [hv]
      · simp [hu]
    simp only [WildeQIT.QChannel.apply, Matrix.sum_apply, e1]
    unfold replace
    by_cases hu : ∀ s ∈ S, u s = c s
    · by_cases hv : ∀ s ∈ S, v s = c s
      · have huv : ∀ s ∈ S, u s = c s ∧ v s = c s := fun s hs => ⟨hu s hs, hv s hs⟩
        rw [if_pos huv]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [if_pos ⟨hu, hv⟩]
      · have huv : ¬ ∀ s ∈ S, u s = c s ∧ v s = c s := fun h => hv (fun s hs => (h s hs).2)
        simp only [huv, hv, and_false, if_false, Finset.sum_const_zero]
    · have huv : ¬ ∀ s ∈ S, u s = c s ∧ v s = c s := fun h => hu (fun s hs => (h s hs).1)
      simp only [huv, hu, false_and, if_false, Finset.sum_const_zero]

lemma portEncoding_inj (n : ℕ) : Function.Injective (portEncoding n) := by
  intro l l' h
  have hb : ∀ k : Fin (n+1), (if hk : k.val < n then l.1 ⟨k.val, hk⟩ else l.2) =
      (if hk : k.val < n then l'.1 ⟨k.val, hk⟩ else l'.2) := by
    intro k
    have := congrFun h (k, true)
    simpa [portEncoding] using this
  apply Prod.ext
  · funext i
    have := hb ⟨i.val, by omega⟩
    simpa [i.2] using this
  · have := hb ⟨n, by omega⟩
    simpa using this

lemma isCh_decode (n : ℕ) {r : Type} [Fintype r] [DecidableEq r] :
    IsCh (decode (r := r) n) := by
  classical
  let valid : PortBasis n → Prop := fun p => ∃ l, p = portEncoding n l
  let K : Option (PortBasis n) → Matrix (Logical n × r) (PortBasis n × r) ℂ := fun o =>
    match o with
    | none => Matrix.of fun i j => if j.1 = portEncoding n i.1 ∧ j.2 = i.2 then 1 else 0
    | some p => Matrix.of fun i j =>
        if ¬ valid p ∧ i.1 = zeroLogical n ∧ j.1 = p ∧ j.2 = i.2 then 1 else 0
  refine ⟨⟨Option (PortBasis n), K, ?_⟩, fun X => ?_⟩
  · rw [Fintype.sum_option]
    ext a b
    rw [Matrix.one_apply]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      K, Matrix.of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
    by_cases hv : valid a.1
    · obtain ⟨l, hl⟩ := hv
      rw [Finset.sum_eq_single (l, a.2)]
      · rw [Finset.sum_eq_zero]
        · simp only [add_zero]
          by_cases hab : a = b
          · subst hab; simp [hl]
          · rw [if_neg hab]
            have : ¬ (b.1 = portEncoding n (l, a.2).1 ∧ b.2 = (l, a.2).2) := by
              rintro ⟨h1, h2⟩; exact hab (Prod.ext (by rw [hl, h1]) h2.symm)
            simp [this]
        · intro c _
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have : ¬ (¬ valid c ∧ i.1 = zeroLogical n ∧ a.1 = c ∧ a.2 = i.2) := by
            rintro ⟨h1, -, h3, -⟩; exact h1 ⟨l, h3 ▸ hl⟩
          simp [this]
      · intro i _ hi
        have : ¬ (a.1 = portEncoding n i.1 ∧ a.2 = i.2) := by
          rintro ⟨h1, h2⟩
          apply hi
          have := (portEncoding_inj n) (hl.symm.trans h1)
          exact Prod.ext this.symm h2.symm
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero, zero_add, Finset.sum_eq_single a.1]
      · rw [Finset.sum_eq_single (zeroLogical n, a.2)]
        · by_cases hab : a = b
          · subst hab; simp [hv]
          · rw [if_neg hab]
            have : ¬ (¬ valid a.1 ∧ (zeroLogical n, a.2).1 = zeroLogical n ∧ b.1 = a.1 ∧
                b.2 = (zeroLogical n, a.2).2) := by
              rintro ⟨-, -, h3, h4⟩; exact hab (Prod.ext h3.symm h4.symm)
            have h' : ¬ (¬valid a.1 ∧ b.1 = a.1 ∧ b.2 = a.2) := by
              rintro ⟨-, h3, h4⟩; exact hab (Prod.ext h3.symm h4.symm)
            split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h2.1, h2.2.2.1, h2.2.2.2⟩ h'
        · intro i _ hi
          have : ¬ (¬ valid a.1 ∧ i.1 = zeroLogical n ∧ a.1 = a.1 ∧ a.2 = i.2) := by
            rintro ⟨-, h2, -, h4⟩; exact hi (Prod.ext h2 h4.symm)
          rw [if_neg this]
        · simp
      · intro c _ hc
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have : ¬ (¬ valid c ∧ i.1 = zeroLogical n ∧ a.1 = c ∧ a.2 = i.2) := by
          rintro ⟨-, -, h3, -⟩; exact hc h3.symm
        simp [this]
      · simp
      · intro i _
        have : ¬ (a.1 = portEncoding n i.1 ∧ a.2 = i.2) := by
          rintro ⟨h1, -⟩; exact hv ⟨i.1, h1⟩
        simp [this]
  · ext ⟨l, x⟩ ⟨l', x'⟩
    simp only [decode, WildeQIT.QChannel.apply, Fintype.sum_option, Matrix.add_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one,
      Fintype.sum_prod_type]
    congr 1
    · rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', ite_and]
    · by_cases hl : l = zeroLogical n ∧ l' = zeroLogical n
      · rw [if_pos hl]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hv : valid p
        · rw [if_pos hv]; simp [hv]
        · rw [if_neg hv]
          simp only [hv, not_false_eq_true, hl.1, hl.2, true_and]
          rw [Finset.sum_comm]
          simp [Finset.sum_ite_eq', ite_and]
      · rw [if_neg hl]
        symm
        refine Finset.sum_eq_zero (fun p _ => ?_)
        by_cases h1 : l = zeroLogical n
        · have h2 : l' ≠ zeroLogical n := fun h2 => hl ⟨h1, h2⟩
          simp [h2]
        · simp [h1]

def permMat {a b : Type} (e : b ≃ a) : Matrix b a ℂ := fun i j => if j = e i then 1 else 0

lemma permMat_iso {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (e : b ≃ a) :
    (permMat e)ᴴ * permMat e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp only [Equiv.apply_symm_apply, if_true]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg]; intro h'; exact h (by simp_all)
  · intro b _ hb
    rw [if_neg]; intro h; apply hb; rw [h]; simp
  · simp

lemma conjugate_permMat {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (e : b ≃ a) (X : Op a) :
    conjugate (permMat e) X = X.submatrix e e := by
  ext i j
  simp only [conjugate, Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.submatrix_apply]

lemma isCh_submatrix {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (e : b ≃ a) :
    IsCh (fun X : Op a => X.submatrix e e) := by
  obtain ⟨N, hN⟩ := isCh_conjugate (permMat e) (permMat_iso e)
  exact ⟨N, fun X => by rw [← hN, conjugate_permMat]⟩

lemma isCh_ptraceLeft {t a : Type} [Fintype t] [Fintype a] [DecidableEq t] [DecidableEq a] :
    IsCh (fun X : Op (t × a) => WildeQIT.partialTraceLeft X) := by
  let K : t → Matrix a (t × a) ℂ := fun s => Matrix.of fun i j => if j = (s, i) then 1 else 0
  refine ⟨⟨t, K, ?_⟩, fun X => ?_⟩
  · ext ⟨t1, i1⟩ ⟨t2, i2⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
    rw [Finset.sum_eq_single t1]
    · rw [Finset.sum_eq_single i1]
      · simp only [if_true]
        by_cases h : (t1, i1) = (t2, i2)
        · rw [if_pos h.symm, if_pos h]
        · rw [if_neg (fun e => h e.symm), if_neg h]
      · intro i _ hi; rw [if_neg]; intro e; exact hi (Prod.ext_iff.mp e).2.symm
      · simp
    · intro s _ hs
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [if_neg]; intro e; exact hs (Prod.ext_iff.mp e).1.symm
    · simp
  · ext i j
    simp only [WildeQIT.partialTraceLeft, WildeQIT.QChannel.apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, K, apply_ite star, star_one, star_zero, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma isCh_extendRight {a b r : Type} [Fintype a] [Fintype b] [Fintype r] [DecidableEq a] [DecidableEq b]
    [DecidableEq r] (Φ : Map a b) (hΦ : IsCh Φ) :
    IsCh (fun (X : Op (a × r)) (i j : b × r) => Φ (fun x y => X (x, i.2) (y, j.2)) i.1 j.1) := by
  have h1 := isCh_submatrix (Equiv.prodComm r a)
  have h2 := isCh_extend (r := r) Φ hΦ
  have h3 := isCh_submatrix (Equiv.prodComm b r)
  have := isCh_comp _ _ (isCh_comp _ _ h1 h2) h3
  obtain ⟨N, hN⟩ := this
  refine ⟨N, fun X => ?_⟩
  rw [← hN]
  ext i j
  rfl

lemma xorAddress_invol {n : ℕ} (a b : Address n) : xorAddress n (xorAddress n a b) b = a := by
  funext i; simp [xorAddress]

def decEquiv (n : ℕ) : (Address n × (Logical n × Retained n)) ≃ (Address n × (Logical n × Retained n)) where
  toFun i := (i.2.1.1, ((xorAddress n i.1 i.2.1.1, i.2.1.2), i.2.2))
  invFun i := (xorAddress n i.2.1.1 i.1, ((i.1, i.2.1.2), i.2.2))
  left_inv i := by
    obtain ⟨t, ⟨a, b⟩, r⟩ := i
    simp only [Prod.mk.injEq, and_true]
    funext k; simp [xorAddress]
  right_inv i := by
    obtain ⟨t, ⟨a, b⟩, r⟩ := i
    simp only [Prod.mk.injEq, and_true, true_and]
    funext k; simp [xorAddress]

lemma recordedDecode_eq (n : ℕ) (X : Op (Recorded n)) :
    recordedDecode n X = WildeQIT.partialTraceLeft
      ((extend (decode (r := Retained n) n) X).submatrix (decEquiv n) (decEquiv n)) := by
  ext i j
  simp only [recordedDecode, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.submatrix_apply,
    extend, decEquiv, Equiv.coe_fn_mk]

lemma isCh_recordedDecode (n : ℕ) : IsCh (recordedDecode n) := by
  have h := isCh_comp _ _ (isCh_comp _ _ (isCh_extend (r := Address n) _ (isCh_decode (r := Retained n) n))
    (isCh_submatrix (decEquiv n))) (isCh_ptraceLeft (t := Address n) (a := Logical n × Retained n))
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun X => by rw [recordedDecode_eq, ← hN]⟩

lemma recordEncoding_iso (n : ℕ) : (recordEncoding n)ᴴ * recordEncoding n = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, recordEncoding, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single (j.1.1, (portEncoding n j.1, j.2))]
  · simp only [and_self, if_true]
    by_cases h : j = j'
    · subst h; simp
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩
      apply h
      have := portEncoding_inj n h2
      exact Prod.ext this h3
  · intro b _ hb
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hb (Prod.ext h1 (Prod.ext h2 h3))
  · simp

lemma isCh_prepareRetained (n : ℕ) : IsCh (prepareRetained n) := by
  obtain ⟨N, hN⟩ := isCh_extendRight (r := Database n) (prepareCarrier n)
    (@isCh_replace (Auxiliary n) _ (interfacesDecidableEq _) _ _)
  exact ⟨N, fun X => by rw [← hN]; rfl⟩

lemma isCh_resetRetained (n : ℕ) : IsCh (resetRetained n) := by
  obtain ⟨N, hN⟩ := isCh_extendRight (r := Database n) (resetCarriers n)
    (@isCh_replace (Auxiliary n) _ (interfacesDecidableEq _) _ _)
  exact ⟨N, fun X => by rw [← hN]; rfl⟩

theorem ch_channel (n : ℕ) :
    ∃ N : WildeQIT.QChannel (Recorded n) (Logical n × Retained n), ∀ X, Ch n X = N.apply X := by
  obtain ⟨N, hN⟩ := isCh_comp (recordedDecode n) (extend (r := Logical n) (resetRetained n))
    (isCh_recordedDecode n) (isCh_extend _ (isCh_resetRetained n))
  exact ⟨N, fun X => by rw [← hN]; rfl⟩

lemma evolve_inst {a : Type} [Fintype a] (i1 i2 : DecidableEq a) (H : Op a) (t : ℝ) :
    @evolve a _ i1 H t = @evolve a _ i2 H t := by
  congr; exact Subsingleton.elim _ _

lemma isCh_query_gen (n : ℕ) (V : Op (Recorded n)) (hV : Vᴴ * V = 1) :
    IsCh (fun X => Ch n (conjugate V (conjugate (recordEncoding n) (extend (r := Logical n) (prepareRetained n) X)))) := by
  have h1 := isCh_extend (r := Logical n) _ (isCh_prepareRetained n)
  have h2 := isCh_conjugate _ (recordEncoding_iso n)
  have h3 := isCh_conjugate _ hV
  have h12 := isCh_comp (extend (r := Logical n) (prepareRetained n)) (conjugate (recordEncoding n)) h1 h2
  have h123 := isCh_comp (fun X => conjugate (recordEncoding n) (extend (r := Logical n) (prepareRetained n) X))
    (conjugate V) h12 h3
  exact isCh_comp (fun X => conjugate V
      (conjugate (recordEncoding n) (extend (r := Logical n) (prepareRetained n) X))) (Ch n) h123 (ch_channel n)

theorem query_channel {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) :
    ∃ N : WildeQIT.QChannel (Logical n × Retained n) (Logical n × Retained n),
      ∀ X, staticQuery E Ω Δ X = N.apply X := by
  have hU := evolve_unitary _ (herm_realized E Ω Δ) (Real.pi / Ω)
  obtain ⟨N, hN⟩ := isCh_query_gen n _ hU
  refine ⟨N, fun X => ?_⟩
  rw [← hN X]
  unfold staticQuery Ch
  congr
  all_goals exact Subsingleton.elim _ _

end ScalablePassiveQRAM.Device.STAT

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

lemma extend_conjugate_pure {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (ψ : R × a → ℂ) :
    extend (conjugate M) (Matrix.vecMulVec ψ (star ψ)) =
      Matrix.vecMulVec (lift M ψ) (star (lift M ψ)) := by
  ext u v
  simp only [extend, conjugate]
  change (M * Matrix.of (fun i j => ψ (u.1,i) * star (ψ (v.1,j))) * Mᴴ) u.2 v.2 = _
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    lift, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma lift_mul {R a b c : Type} [Fintype a] [Fintype b] (A : Matrix c b ℂ) (B : Matrix b a ℂ)
    (φ : R × a → ℂ) : lift (A * B) φ = lift A (lift B φ) := by
  funext i
  simp only [lift, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _; ring

lemma setOp_mulVec {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (c : q → Bool)
    (ψ : (q → Bool) → ℂ) (u : q → Bool) :
    (setOp S c *ᵥ ψ) u = if (∀ s ∈ S, u s = c s) then ψ (fun s => if s ∈ S then false else u s) else 0 := by
  simp only [Matrix.mulVec, dotProduct, setOp, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_ite_eq']; simp
  · simp

lemma setOp_false_vac {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (ψ : (q → Bool) → ℂ)
    (hψ : ∀ u, ψ u ≠ 0 → ∀ s ∈ S, u s = false) : setOp S (fun _ => false) *ᵥ ψ = ψ := by
  funext u
  rw [setOp_mulVec]
  split_ifs with h
  · congr 1; funext s; split_ifs with hs
    · exact (h s hs).symm
    · rfl
  · by_contra hne
    exact h (hψ u (Ne.symm hne))

lemma replace_set {q : Type} [Fintype q] [DecidableEq q] (S : Finset q)
    (c c' : q → Bool) (ψ1 ψ2 : (q → Bool) → ℂ) :
    replace S c' (Matrix.vecMulVec (setOp S c *ᵥ ψ1) (star (setOp S c *ᵥ ψ2))) =
      Matrix.vecMulVec (setOp S c' *ᵥ ψ1) (star (setOp S c' *ᵥ ψ2)) := by
  ext u v
  simp only [replace, Matrix.vecMulVec_apply, Pi.star_apply, setOp_mulVec]
  have hclr : ∀ (x : q → Bool) (w : {s // s ∈ S} → Bool),
      (fun s => if s ∈ S then false else if h : s ∈ S then w ⟨s, h⟩ else x s) =
        (fun s => if s ∈ S then false else x s) := by
    intro x w; funext s; by_cases hs : s ∈ S <;> simp [hs]
  have hset : ∀ (x : q → Bool) (w : {s // s ∈ S} → Bool),
      (∀ s ∈ S, (if h : s ∈ S then w ⟨s, h⟩ else x s) = c s) ↔ w = fun s => c s.1 := by
    intro x w
    constructor
    · intro h; funext s; have := h s.1 s.2; simpa [s.2] using this
    · intro h s hs; subst h; simp [hs]
  simp only [hset, hclr]
  by_cases hu : ∀ s ∈ S, u s = c' s
  · by_cases hv : ∀ s ∈ S, v s = c' s
    · have huv : ∀ s ∈ S, u s = c' s ∧ v s = c' s := fun s hs => ⟨hu s hs, hv s hs⟩
      rw [if_pos huv, if_pos hu, if_pos hv]
      rw [Finset.sum_eq_single (fun s => c s.1)]
      · simp
      · intro w _ hw
        rw [if_neg hw]; simp
      · simp
    · have huv : ¬ ∀ s ∈ S, u s = c' s ∧ v s = c' s := fun h => hv (fun s hs => (h s hs).2)
      rw [if_neg huv, if_neg hv]; simp
  · have huv : ¬ ∀ s ∈ S, u s = c' s ∧ v s = c' s := fun h => hu (fun s hs => (h s hs).1)
    rw [if_neg huv, if_neg hu]; simp

lemma replace_inst {q : Type} [Fintype q] (i1 i2 : DecidableEq q) :
    @replace q _ i1 = @replace q _ i2 := by
  cases Subsingleton.elim i1 i2; rfl

lemma replace_set2 {q : Type} [Fintype q] (i1 : DecidableEq q) [inst : DecidableEq q] (S : Finset q)
    (c c' : q → Bool) (ψ1 ψ2 : (q → Bool) → ℂ) :
    @replace q _ i1 S c' (Matrix.vecMulVec (setOp S c *ᵥ ψ1) (star (setOp S c *ᵥ ψ2))) =
      Matrix.vecMulVec (setOp S c' *ᵥ ψ1) (star (setOp S c' *ᵥ ψ2)) := by
  rw [replace_inst i1 inst]; exact @replace_set q _ inst S c c' ψ1 ψ2

lemma lift_auxLift {n : ℕ} {R : Type} (A : Op (AuxBasis n)) (φ : R × (Logical n × Retained n) → ℂ)
    (r : R) (l : Logical n) (a : AuxBasis n) (d : Database n) :
    lift (auxLift A) φ (r, (l, (a, d))) = (A *ᵥ (fun x => φ (r, (l, (x, d))))) a := by
  simp only [lift, auxLift, Matrix.mulVec, dotProduct, ite_and]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp only [if_true]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma prep_pure {n : ℕ} {R : Type} (φ : R × (Logical n × Retained n) → ℂ)
    (hφ : ∀ i, φ i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false) :
    extend (extend (r := Logical n) (prepareRetained n)) (Matrix.vecMulVec φ (star φ)) =
      Matrix.vecMulVec (lift (P0 n) φ) (star (lift (P0 n) φ)) := by
  ext ⟨r, l, a, d⟩ ⟨r', l', a', d'⟩
  simp only [extend, prepareRetained, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [P0, lift_auxLift, lift_auxLift]
  set ψ1 : AuxBasis n → ℂ := fun x => φ (r, (l, (x, d)))
  set ψ2 : AuxBasis n → ℂ := fun x => φ (r', (l', (x, d')))
  have h1 : ∀ u, ψ1 u ≠ 0 → ∀ s ∈ rootCarrier n 0, u s = false := fun u hu => hφ _ hu
  have h2 : ∀ u, ψ2 u ≠ 0 → ∀ s ∈ rootCarrier n 0, u s = false := fun u hu => hφ _ hu
  have key := replace_set2 (interfacesDecidableEq _) (rootCarrier n 0) (fun _ => false) (startCarrier n) ψ1 ψ2
  rw [setOp_false_vac _ _ h1, setOp_false_vac _ _ h2] at key
  have e : (fun x y => φ (r, (l, (x, d))) * star (φ (r', (l', (y, d'))))) =
      Matrix.vecMulVec ψ1 (star ψ2) := by
    ext x y; simp [Matrix.vecMulVec_apply, ψ1, ψ2]
  rw [e]
  unfold prepareCarrier
  have k2 := congrFun (congrFun key a) a'
  simp only [Matrix.vecMulVec_apply, Pi.star_apply] at k2
  convert k2 using 5

lemma reset_pure {n : ℕ} {R : Type} (ζ : R × (Logical n × Retained n) → ℂ)
    (hζ : ∀ i, ζ i ≠ 0 → ∀ q ∈ rootSet n, i.2.2.1 q = false) :
    extend (extend (r := Logical n) (resetRetained n))
        (Matrix.vecMulVec (lift (FL n) ζ) (star (lift (FL n) ζ))) =
      Matrix.vecMulVec ζ (star ζ) := by
  ext ⟨r, l, a, d⟩ ⟨r', l', a', d'⟩
  simp only [extend, resetRetained, Matrix.vecMulVec_apply, Pi.star_apply]
  set ψ1 : AuxBasis n → ℂ := fun x => ζ (r, (l, (x, d)))
  set ψ2 : AuxBasis n → ℂ := fun x => ζ (r', (l', (x, d')))
  have h1 : ∀ u, ψ1 u ≠ 0 → ∀ s ∈ rootSet n, u s = false := fun u hu => hζ _ hu
  have h2 : ∀ u, ψ2 u ≠ 0 → ∀ s ∈ rootSet n, u s = false := fun u hu => hζ _ hu
  have key := replace_set2 (interfacesDecidableEq _) (rootSet n) (endCarrier n) (fun _ => false) ψ1 ψ2
  rw [setOp_false_vac _ _ h1, setOp_false_vac _ _ h2] at key
  have e : (fun x y => lift (FL n) ζ (r, (l, (x, d))) * star (lift (FL n) ζ (r', (l', (y, d'))))) =
      Matrix.vecMulVec (setOp (rootSet n) (endCarrier n) *ᵥ ψ1)
        (star (setOp (rootSet n) (endCarrier n) *ᵥ ψ2)) := by
    ext x y; simp only [Matrix.vecMulVec_apply, FL, lift_auxLift, Pi.star_apply]; rfl
  rw [e]
  unfold resetCarriers
  have k2 := congrFun (congrFun key a) a'
  simp only [Matrix.vecMulVec_apply, Pi.star_apply] at k2
  convert k2 using 5
  all_goals (unfold rootSet; congr; exact Subsingleton.elim _ _)

lemma liftW_enc {n : ℕ} {R : Type} (ξ : R × (Logical n × Retained n) → ℂ) (r : R) (x : Address n)
    (l : Logical n) (ret : Retained n) :
    lift (recordEncoding n) ξ (r, (x, (portEncoding n l, ret))) = if l.1 = x then ξ (r, (l, ret)) else 0 := by
  simp only [lift, recordEncoding, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (l, ret)]
  · simp only [and_true]; split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  · intro j _ hj
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hj (Prod.ext (portEncoding_inj n h2).symm h3.symm)
  · simp

lemma liftW_inv {n : ℕ} {R : Type} (ξ : R × (Logical n × Retained n) → ℂ) (r : R) (x : Address n)
    (p : PortBasis n) (ret : Retained n) (hp : ¬ ∃ l, p = portEncoding n l) :
    lift (recordEncoding n) ξ (r, (x, (p, ret))) = 0 := by
  simp only [lift, recordEncoding, ite_mul, one_mul, zero_mul]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [if_neg]
  rintro ⟨-, h2, -⟩
  exact hp ⟨j.1, h2⟩

lemma xor_self_iff {n : ℕ} (t a : Address n) : xorAddress n t a = a ↔ t = fun _ => false := by
  constructor
  · intro h; funext i; have := congrFun h i; simp only [xorAddress] at this; revert this
    cases t i <;> cases a i <;> simp
  · intro h; subst h; funext i; simp [xorAddress]

lemma xor_zero {n : ℕ} (a : Address n) : xorAddress n (fun _ => false) a = a := by
  funext i; simp [xorAddress]

lemma recdec_pure {n : ℕ} {R : Type} (ξ : R × (Logical n × Retained n) → ℂ) :
    extend (recordedDecode n)
        (Matrix.vecMulVec (lift (recordEncoding n) ξ) (star (lift (recordEncoding n) ξ))) =
      Matrix.vecMulVec ξ (star ξ) := by
  ext ⟨r, ⟨a, b⟩, ret⟩ ⟨r', ⟨a', b'⟩, ret'⟩
  simp only [extend, recordedDecode, decode, Matrix.vecMulVec_apply, Pi.star_apply]
  have hinv : ∀ (t : Address n),
      (if (xorAddress n t a, b) = zeroLogical n ∧ (xorAddress n t a', b') = zeroLogical n then
        ∑ p : PortBasis n, (if (∃ l, p = portEncoding n l) then 0 else
          lift (recordEncoding n) ξ (r, (a, (p, ret))) *
            star (lift (recordEncoding n) ξ (r', (a', (p, ret'))))) else 0) = 0 := by
    intro t
    split_ifs
    · refine Finset.sum_eq_zero (fun p _ => ?_)
      split_ifs with hp
      · rfl
      · rw [liftW_inv ξ r a p ret hp, zero_mul]
    · rfl
  simp only [hinv, add_zero, liftW_enc]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [xor_zero]
  · intro t _ ht
    rw [if_neg (fun h => ht ((xor_self_iff t a).mp h)), zero_mul]
  · simp

theorem decode_factor (n : ℕ) {R : Type} [Fintype R] [DecidableEq R]
    (ζ : R × (Logical n × Retained n) → ℂ)
    (hζ : ∀ i, ζ i ≠ 0 → ∀ q ∈ rootSet n, i.2.2.1 q = false) :
    extend (Ch n) (Matrix.vecMulVec (lift (Gop n) ζ) (star (lift (Gop n) ζ))) =
      Matrix.vecMulVec ζ (star ζ) := by
  have e : ∀ Y : Op (R × Recorded n), extend (Ch n) Y =
      extend (extend (r := Logical n) (resetRetained n)) (extend (recordedDecode n) Y) := fun Y => rfl
  rw [e, Gop, lift_mul, recdec_pure, reset_pure ζ hζ]

theorem query_factor {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) {R : Type} [Fintype R] [DecidableEq R]
    (φ : R × (Logical n × Retained n) → ℂ)
    (hφ : ∀ i, φ i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false) :
    extend (staticQuery E Ω Δ) (Matrix.vecMulVec φ (star φ)) =
      extend (Ch n) (Matrix.vecMulVec (lift (Mop E Ω Δ) φ) (star (lift (Mop E Ω Δ) φ))) := by
  have e : ∀ Y : Op (R × (Logical n × Retained n)), extend (staticQuery E Ω Δ) Y =
      extend (Ch n) (extend (conjugate (evolve (realizedHamiltonian E Ω Δ) (Real.pi / Ω)))
        (extend (conjugate (recordEncoding n)) (extend (extend (r := Logical n) (prepareRetained n)) Y))) := by
    intro Y
    unfold staticQuery
    conv_lhs => rw [evolve_inst _ inferInstance]
    rfl
  rw [e, prep_pure φ hφ, extend_conjugate_pure, extend_conjugate_pure, ← lift_mul, ← lift_mul, Mop]

lemma auxLift_mulVec {n : ℕ} (A : Op (AuxBasis n)) (v : Logical n × Retained n → ℂ)
    (l : Logical n) (a : AuxBasis n) (d : Database n) :
    (auxLift A *ᵥ v) (l, (a, d)) = (A *ᵥ (fun x => v (l, (x, d)))) a := by
  have := lift_auxLift (R := Unit) A (fun i => v i.2) () l a d
  simpa [lift, Matrix.mulVec, dotProduct] using this

lemma auxLift_conjT {n : ℕ} (A : Op (AuxBasis n)) : (auxLift A)ᴴ = auxLift Aᴴ := by
  ext i j
  simp only [auxLift, Matrix.conjTranspose_apply]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h, star_zero]

lemma setOp_adj {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (c : q → Bool)
    (ψ : (q → Bool) → ℂ) (hψ : ∀ u, ψ u ≠ 0 → ∀ s ∈ S, u s = false) :
    (setOp S c)ᴴ *ᵥ (setOp S c *ᵥ ψ) = ψ := by
  funext u'
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  simp only [← Matrix.mulVec.eq_1, ← dotProduct.eq_1]
  have h2 : ∀ u, (setOp S c *ᵥ ψ) u = if (∀ s ∈ S, u s = c s) then ψ (fun s => if s ∈ S then false else u s) else 0 :=
    setOp_mulVec S c ψ
  simp only [dotProduct, h2, setOp, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  let u0 : q → Bool := fun s => if s ∈ S then c s else u' s
  have hu0 : ∀ s ∈ S, u0 s = c s := fun s hs => by simp [u0, hs]
  by_cases hv : ∀ s ∈ S, u' s = false
  · have hclr : (fun s => if s ∈ S then false else u0 s) = u' := by
      funext s; by_cases hs : s ∈ S
      · simp [hs, hv s hs]
      · simp [u0, hs]
    rw [Finset.sum_eq_single u0]
    · rw [if_pos ⟨hu0, hclr.symm⟩, if_pos hu0, hclr]
    · intro u _ hu
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hu; funext s; by_cases hs : s ∈ S
      · rw [h1 s hs, hu0 s hs]
      · have := congrFun h2 s; simp only [hs, if_false] at this; simp [u0, hs, this]
    · simp
  · have hz : ψ u' = 0 := by
      by_contra h; exact hv (hψ u' h)
    rw [hz]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [if_neg]
    rintro ⟨-, h2⟩
    apply hv; intro s hs; rw [h2]; simp [hs]

lemma lift_iso {R a b : Type} [Fintype R] [Fintype a] [Fintype b] [DecidableEq a]
    (M : Matrix b a ℂ) (φ : R × a → ℂ)
    (h : ∀ r, (Mᴴ * M) *ᵥ (fun j => φ (r, j)) = fun j => φ (r, j)) :
    vnorm (lift M φ) = vnorm φ := by
  unfold vnorm; congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro r _
  have hl : (fun i => lift M φ (r, i)) = M *ᵥ (fun j => φ (r, j)) := rfl
  have key : star (M *ᵥ (fun j => φ (r, j))) ⬝ᵥ (M *ᵥ (fun j => φ (r, j))) =
      star (fun j => φ (r, j)) ⬝ᵥ (fun j => φ (r, j)) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h r]
  rw [← hl, ← vsq_eq, ← vsq_eq] at key
  exact_mod_cast key

theorem iso_G (n : ℕ) {R : Type} [Fintype R] [DecidableEq R]
    (ζ : R × (Logical n × Retained n) → ℂ)
    (hζ : ∀ i, ζ i ≠ 0 → ∀ q ∈ rootSet n, i.2.2.1 q = false) :
    vnorm (lift (Gop n) ζ) = vnorm ζ := by
  apply lift_iso
  intro r
  rw [Gop, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (recordEncoding n)ᴴ,
    recordEncoding_iso, Matrix.one_mul, ← Matrix.mulVec_mulVec, FL, auxLift_conjT]
  funext ⟨l, a, d⟩
  rw [auxLift_mulVec]
  have : (fun x => (auxLift (setOp (rootSet n) (endCarrier n)) *ᵥ fun j => ζ (r, j)) (l, x, d)) =
      setOp (rootSet n) (endCarrier n) *ᵥ (fun x => ζ (r, (l, (x, d)))) := by
    funext x; rw [auxLift_mulVec]
  rw [this]
  convert congrFun (setOp_adj (rootSet n) (endCarrier n) (fun x => ζ (r, (l, (x, d)))) (fun u hu => hζ _ hu)) a using 3

theorem iso_M {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) {R : Type} [Fintype R] [DecidableEq R]
    (φ : R × (Logical n × Retained n) → ℂ)
    (hφ : ∀ i, φ i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false) :
    vnorm (lift (Mop E Ω Δ) φ) = vnorm φ := by
  apply lift_iso
  intro r
  have hU := evolve_unitary _ (herm_realized E Ω Δ) (Real.pi / Ω)
  have hMM : (Mop E Ω Δ)ᴴ * Mop E Ω Δ = (P0 n)ᴴ * P0 n := by
    rw [Mop, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (evolve (realizedHamiltonian E Ω Δ) (Real.pi / Ω))ᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc (recordEncoding n)ᴴ, recordEncoding_iso, Matrix.one_mul]
  rw [hMM, ← Matrix.mulVec_mulVec, P0, auxLift_conjT]
  funext ⟨l, a, d⟩
  rw [auxLift_mulVec]
  have : (fun x => (auxLift (setOp (rootCarrier n 0) (startCarrier n)) *ᵥ fun j => φ (r, j)) (l, x, d)) =
      setOp (rootCarrier n 0) (startCarrier n) *ᵥ (fun x => φ (r, (l, (x, d)))) := by
    funext x; rw [auxLift_mulVec]
  rw [this]
  convert congrFun (setOp_adj (rootCarrier n 0) (startCarrier n) (fun x => φ (r, (l, (x, d)))) (fun u hu => hφ _ hu)) a using 3

end ScalablePassiveQRAM.Device.STAT

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

lemma vnorm_eq {a : Type} [Fintype a] (f : a → ℂ) : vnorm f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ a)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma vnorm_mulVec_le {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (f : a → ℂ) :
    vnorm (A *ᵥ f) ≤ spectralNorm A * vnorm f := by
  rw [vnorm_eq, vnorm_eq, spectralNorm, ← Matrix.toEuclideanCLM_toLp]
  exact ContinuousLinearMap.le_opNorm _ _

lemma spectralNorm_le_of {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ f, vnorm (A *ᵥ f) ≤ c * vnorm f) : spectralNorm A ≤ c := by
  unfold spectralNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have := h (WithLp.ofLp x)
  rw [vnorm_eq, vnorm_eq, WithLp.toLp_ofLp] at this
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ = ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ a)‖ := by
        rw [← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp]
    _ ≤ c * ‖x‖ := this

lemma spectralNorm_nonneg {a : Type} [Fintype a] [DecidableEq a] (A : Op a) : 0 ≤ spectralNorm A :=
  norm_nonneg _

lemma spectralNorm_add_le {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  unfold spectralNorm; rw [map_add]; exact norm_add_le _ _

lemma spectralNorm_sum_le {a ι : Type} [Fintype a] [DecidableEq a] (s : Finset ι) (A : ι → Op a) :
    spectralNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, spectralNorm (A i) := by
  unfold spectralNorm; rw [map_sum]; exact norm_sum_le _ _

lemma spectralNorm_mul_le {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  unfold spectralNorm; rw [map_mul]; exact norm_mul_le _ _

lemma vnorm_sub_le {a : Type} [Fintype a] (f g : a → ℂ) : vnorm (f - g) ≤ vnorm f + vnorm g := by
  rw [vnorm_eq, vnorm_eq, vnorm_eq]
  exact norm_sub_le (WithLp.toLp 2 f : EuclideanSpace ℂ a) (WithLp.toLp 2 g)

lemma vnorm_add_le {a : Type} [Fintype a] (f g : a → ℂ) : vnorm (f + g) ≤ vnorm f + vnorm g := by
  rw [vnorm_eq, vnorm_eq, vnorm_eq]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ a) (WithLp.toLp 2 g)

lemma duhamel_vec {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (t : ℝ) (f : a → ℂ) :
    vnorm (evolve A t *ᵥ f - evolve B t *ᵥ f) ≤ |t| * spectralNorm (A - B) * vnorm f := by
  rw [← Matrix.sub_mulVec]
  calc vnorm ((evolve A t - evolve B t) *ᵥ f) ≤ spectralNorm (evolve A t - evolve B t) * vnorm f :=
        vnorm_mulVec_le _ _
    _ ≤ |t| * spectralNorm (A - B) * vnorm f := by
        gcongr
        · exact Real.sqrt_nonneg _
        · exact matrix_exp_toolkit.2.2.2.2.2 A B t hA hB

lemma le_foldl_max_of_mem (l : List ℝ) (a v : ℝ) (hv : v ∈ l) : v ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hv
  | cons y t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hv with h | h
    · subst h
      have : ∀ (l : List ℝ) (b : ℝ), b ≤ l.foldl max b := by
        intro l; induction l with
        | nil => intro b; simp
        | cons z t' ih' => intro b; simp only [List.foldl_cons]; exact (le_max_left b z).trans (ih' _)
      exact (le_max_right a v).trans (this t _)
    · exact ih _ h

lemma foldl_max_nonneg (l : List ℝ) : 0 ≤ l.foldl max 0 := by
  have : ∀ (l : List ℝ) (b : ℝ), b ≤ l.foldl max b := by
    intro l; induction l with
    | nil => intro b; simp
    | cons z t' ih' => intro b; simp only [List.foldl_cons]; exact (le_max_left b z).trans (ih' _)
  exact this l 0

def Wx {n : ℕ} (E : StaticErrors n) (x : Address n) : ℝ := ∑ α ∈ (Gx E x)ᶜ, E.bound α

lemma Wx_le {n : ℕ} (E : StaticErrors n) (x : Address n) : Wx E x ≤ branchWeight E := by
  unfold branchWeight
  apply le_foldl_max_of_mem
  rw [List.mem_map]
  refine ⟨x, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  unfold Wx
  rw [Finset.sum_congr rfl (g := fun α => if α ∈ (Gx E x)ᶜ then E.bound α else 0)
    (fun α _ => by split_ifs <;> simp_all [Gx])]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma branchWeight_nonneg {n : ℕ} (E : StaticErrors n) : 0 ≤ branchWeight E := by
  unfold branchWeight; exact foldl_max_nonneg _

lemma vnorm_nonneg {a : Type} [Fintype a] (v : a → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma term_norm_le {n : ℕ} (E : StaticErrors n) (α : Fin E.count) :
    spectralNorm (E.term α) ≤ E.bound α := by
  convert E.norm_le α

lemma bound_nonneg {n : ℕ} (E : StaticErrors n) (α : Fin E.count) : 0 ≤ E.bound α :=
  le_trans (spectralNorm_nonneg _) (term_norm_le E α)

def noRec {n : ℕ} (E : StaticErrors n) (α : Fin E.count) : Prop := ∀ k : Fin n, Sum.inl k ∉ E.support α

lemma noRec_of_Gx {n : ℕ} (E : StaticErrors n) (x : Address n) (α : Fin E.count) (h : α ∈ Gx E x) :
    noRec E α := by
  intro k hk
  simp only [Gx, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Finset.disjoint_left.mp h hk (by simp [extendedFootprint])

lemma noRec_offdiag {n : ℕ} (E : StaticErrors n) (α : Fin E.count) (h : noRec E α)
    (i j : Recorded n) (hij : i.1 ≠ j.1) : E.term α i j = 0 := by
  obtain ⟨A, hA⟩ := E.supported α
  rw [hA, if_neg]
  intro hall
  apply hij
  funext k
  exact hall (Sum.inl k) (h k)

lemma noRec_record {n : ℕ} (E : StaticErrors n) (α : Fin E.count) (h : noRec E α)
    (r r' : Address n) (p p' : Physical n) : E.term α (r, p) (r, p') = E.term α (r', p) (r', p') := by
  obtain ⟨A, hA⟩ := E.supported α
  rw [hA, hA]
  have hc : (∀ q, q ∉ E.support α → recordedBits n (r, p) q = recordedBits n (r, p') q) ↔
      (∀ q, q ∉ E.support α → recordedBits n (r', p) q = recordedBits n (r', p') q) := by
    constructor
    · intro hh q hq
      cases q with
      | inl k => rfl
      | inr q => exact hh (Sum.inr q) hq
    · intro hh q hq
      cases q with
      | inl k => rfl
      | inr q => exact hh (Sum.inr q) hq
  have hf : ∀ pp : Physical n, (fun q : {q // q ∈ E.support α} => recordedBits n (r, pp) q.1) =
      (fun q : {q // q ∈ E.support α} => recordedBits n (r', pp) q.1) := by
    intro pp; funext q
    obtain ⟨q, hq⟩ := q
    cases q with
    | inl k => exact absurd hq (h k)
    | inr q => rfl
  by_cases h1 : ∀ q, q ∉ E.support α → recordedBits n (r, p) q = recordedBits n (r, p') q
  · rw [if_pos h1, if_pos (hc.mp h1), hf p, hf p']
  · rw [if_neg h1, if_neg (fun h2 => h1 (hc.mpr h2))]

lemma diff_entry {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (i j : Recorded n) :
    (realizedHamiltonian E Ω Δ - Khat E Ω Δ) i j = ∑ α ∈ (Gx E i.1)ᶜ, E.term α i j := by
  simp only [Matrix.sub_apply, realizedHamiltonian, Khat, Kx, Matrix.add_apply, Matrix.sum_apply]
  have hsplit := Finset.sum_add_sum_compl (Gx E i.1) (fun α => E.term α i j)
  by_cases h : i.1 = j.1
  · rw [if_pos h, ← hsplit]; ring
  · rw [if_neg h]
    have h0 : ∑ α ∈ Gx E i.1, E.term α i j = 0 :=
      Finset.sum_eq_zero (fun α hα => noRec_offdiag E α (noRec_of_Gx E _ α hα) i j h)
    have hr : recordedHamiltonian n Ω Δ i j = 0 := by simp [recordedHamiltonian, h]
    rw [hr, ← hsplit, h0]; ring

lemma vnorm_sq {a : Type} [Fintype a] (f : a → ℂ) : vnorm f ^ 2 = ∑ i, ‖f i‖^2 :=
  Real.sq_sqrt (by positivity)

lemma vnorm_le_of_sq {a b : Type} [Fintype a] [Fintype b] (f : a → ℂ) (g : b → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∑ i, ‖f i‖^2 ≤ c^2 * ∑ i, ‖g i‖^2) : vnorm f ≤ c * vnorm g := by
  unfold vnorm
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h

lemma vnorm_errsum_le {n : ℕ} (E : StaticErrors n) (s : Finset (Fin E.count)) (f : Recorded n → ℂ) :
    vnorm ((∑ α ∈ s, E.term α) *ᵥ f) ≤ (∑ α ∈ s, E.bound α) * vnorm f := by
  refine (vnorm_mulVec_le _ _).trans ?_
  gcongr
  · exact vnorm_nonneg _
  · exact (spectralNorm_sum_le _ _).trans (Finset.sum_le_sum (fun α _ => term_norm_le E α))

theorem khat_bound {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) :
    spectralNorm (realizedHamiltonian E Ω Δ - Khat E Ω Δ) ≤ branchWeight E := by
  classical
  let A : Finset (Fin E.count) := Finset.univ.filter fun α => ¬ noRec E α
  let B : Address n → Finset (Fin E.count) := fun x => (Gx E x)ᶜ.filter fun α => noRec E α
  have hAB : ∀ x, (Gx E x)ᶜ = A ∪ B x := by
    intro x; ext α
    simp only [A, B, Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_cases hr : noRec E α
      · exact Or.inr ⟨h, hr⟩
      · exact Or.inl hr
    · rintro (h | ⟨h, -⟩)
      · exact fun hg => h (noRec_of_Gx E x α hg)
      · exact h
  have hdisj : ∀ x, Disjoint A (B x) := by
    intro x
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [A, B, Finset.mem_filter] at ha hb
    exact ha.2 hb.2
  obtain ⟨xs, -, hxs⟩ := Finset.exists_max_image Finset.univ (fun x => ∑ α ∈ B x, E.bound α)
    ⟨fun _ => false, Finset.mem_univ _⟩
  set a := ∑ α ∈ A, E.bound α
  set w := ∑ α ∈ B xs, E.bound α
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun α _ => bound_nonneg E α)
  have hw0 : 0 ≤ w := Finset.sum_nonneg (fun α _ => bound_nonneg E α)
  have haw : a + w ≤ branchWeight E := by
    refine le_trans (le_of_eq ?_) (Wx_le E xs)
    unfold Wx; rw [hAB xs, Finset.sum_union (hdisj xs)]
  apply spectralNorm_le_of _ _ (branchWeight_nonneg E)
  intro f

  let fx : Address n → Recorded n → ℂ := fun x j => if j.1 = x then f j else 0
  let g1 : Recorded n → ℂ := (∑ α ∈ A, E.term α) *ᵥ f
  let g2 : Recorded n → ℂ := fun i => ((∑ α ∈ B i.1, E.term α) *ᵥ fx i.1) i
  have hsplit : (realizedHamiltonian E Ω Δ - Khat E Ω Δ) *ᵥ f = g1 + g2 := by
    funext i
    rw [Pi.add_apply]
    simp only [g1, g2, Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl (fun j _ => by rw [diff_entry, hAB i.1, Finset.sum_union (hdisj i.1), add_mul])]
    rw [Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; rw [Matrix.sum_apply]
    · apply Finset.sum_congr rfl; intro j _
      rw [Matrix.sum_apply]
      simp only [fx]
      by_cases hj : j.1 = i.1
      · rw [if_pos hj]
      · rw [if_neg hj, mul_zero, Finset.sum_eq_zero, zero_mul]
        intro α hα
        exact noRec_offdiag E α (Finset.mem_filter.mp hα).2 i j (fun e => hj e.symm)
  have h1 : vnorm g1 ≤ a * vnorm f := vnorm_errsum_le E A f
  have h2 : vnorm g2 ≤ w * vnorm f := by
    apply vnorm_le_of_sq _ _ _ hw0
    have hx : ∀ x, ∑ p : Physical n, ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) (x, p)‖^2 ≤
        w^2 * ∑ p : Physical n, ‖f (x, p)‖^2 := by
      intro x
      have hb := vnorm_errsum_le E (B x) (fx x)
      have hb2 : vnorm ((∑ α ∈ B x, E.term α) *ᵥ fx x) ≤ w * vnorm (fx x) :=
        hb.trans (mul_le_mul_of_nonneg_right (hxs x (Finset.mem_univ _)) (vnorm_nonneg _))
      have hsq := pow_le_pow_left₀ (vnorm_nonneg _) hb2 2
      rw [mul_pow, vnorm_sq, vnorm_sq] at hsq
      have e1 : ∑ i, ‖fx x i‖^2 = ∑ p : Physical n, ‖f (x, p)‖^2 := by
        rw [Fintype.sum_prod_type (f := fun i => ‖fx x i‖^2), Finset.sum_eq_single x]
        · simp [fx]
        · intro b _ hb; simp [fx, hb]
        · simp
      have e2 : ∑ p : Physical n, ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) (x, p)‖^2 ≤
          ∑ i, ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) i‖^2 := by
        rw [Fintype.sum_prod_type (f := fun i => ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) i‖^2)]
        exact Finset.single_le_sum (f := fun y => ∑ p : Physical n,
          ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) (y, p)‖^2) (fun y _ => by positivity) (Finset.mem_univ x)
      rw [e1] at hsq
      exact e2.trans hsq
    rw [Fintype.sum_prod_type (f := fun i => ‖g2 i‖^2), Fintype.sum_prod_type (f := fun i => ‖f i‖^2),
      Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => hx x)
  rw [hsplit]
  calc vnorm (g1 + g2) ≤ vnorm g1 + vnorm g2 := vnorm_add_le _ _
    _ ≤ a * vnorm f + w * vnorm f := add_le_add h1 h2
    _ = (a + w) * vnorm f := by ring
    _ ≤ branchWeight E * vnorm f := mul_le_mul_of_nonneg_right haw (vnorm_nonneg _)

end ScalablePassiveQRAM.Device.STAT

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

def offMem {n : ℕ} (f g : Basis n) : Prop := ∀ q : Qubit n, (∀ a, q ≠ memoryQ n a) → f q = g q

lemma offMem_update {n : ℕ} {inst : DecidableEq (Qubit n)} {f g : Basis n} (h : offMem f g) (q : Qubit n)
    (v : Bool) : offMem (@Function.update _ _ inst f q v) (@Function.update _ _ inst g q v) := by
  intro r hr
  by_cases hrq : r = q
  · subst hrq; simp
  · rw [Function.update_of_ne hrq, Function.update_of_ne hrq]; exact h r hr

lemma advance_rel {n : ℕ} (k : ℕ) (x : Address n) (b : Bool) (D D' : Database n) (hD : D x = D' x)
    (s s' : Fin 3 × Basis n) (h1 : s.1 = s'.1) (h2 : offMem s.2 s'.2) :
    (advance n k x b D s).1 = (advance n k x b D' s').1 ∧
      offMem (advance n k x b D s).2 (advance n k x b D' s').2 := by
  obtain ⟨a, f⟩ := s
  obtain ⟨a', g⟩ := s'
  simp only at h1 h2
  subst h1
  unfold advance
  simp only
  split
  · exact ⟨rfl, h2⟩
  · refine ⟨rfl, ?_⟩
    dsimp only
    repeat (first | exact h2 | apply offMem_update | split)
  · refine ⟨rfl, ?_⟩
    dsimp only
    repeat (first | exact h2 | apply offMem_update | split)
  · rw [hD]; refine ⟨rfl, ?_⟩
    dsimp only
    repeat (first | exact h2 | apply offMem_update)

lemma hist_rel {n : ℕ} (j : ℕ) (x : Address n) (b : Bool) (D D' : Database n) (hD : D x = D' x) :
    offMem (historyConfig n j x b D) (historyConfig n j x b D') := by
  have key : ∀ j, ((List.range j).foldl (fun state k => advance n k x b D state) (0, endpoint n 0 x b D)).1 =
      ((List.range j).foldl (fun state k => advance n k x b D' state) (0, endpoint n 0 x b D')).1 ∧
      offMem ((List.range j).foldl (fun state k => advance n k x b D state) (0, endpoint n 0 x b D)).2
        ((List.range j).foldl (fun state k => advance n k x b D' state) (0, endpoint n 0 x b D')).2 := by
    intro j
    induction j with
    | zero =>
      refine ⟨rfl, ?_⟩
      intro q hq
      simp only [List.range_zero, List.foldl_nil]
      rcases q with p | (a | m)
      · rfl
      · rfl
      · exact absurd rfl (hq m)
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact advance_rel j x b D D' hD _ _ ih.1 ih.2
  exact (key j).2

lemma schedule_last (n : ℕ) (hn : 1 ≤ n) :
    ∃ l, schedule n = l ++ [Operation.exchange (.address 0) false 0] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨(List.range (m+1)).flatMap load ++ query (m+1) ++
    ((List.range m).map Nat.succ).reverse.flatMap (unload (m+1)) ++
    [Operation.exchange (.switch 0 (visits (m+1) 0)) true 0], ?_⟩
  unfold schedule
  rw [List.range_succ_eq_map, List.reverse_cons, List.flatMap_append]
  simp [unload]

lemma layerDepth_last (n : ℕ) (hn : 1 ≤ n) : layerDepth n (length n) = 0 := by
  obtain ⟨l, hl⟩ := schedule_last n hn
  have hL : length n = l.length + 1 := by unfold length; rw [hl]; simp
  rw [hL]
  simp only [layerDepth, hl]
  rw [List.getElem?_append_right (le_refl _)]
  simp [Operation.targetDepth]

lemma fin_zero_fun_eq {k : ℕ} (hk : k = 0) (v w : Fin k → Bool) : v = w := by
  funext i; exact absurd i.2 (by omega)

lemma rootSet_footprint {n : ℕ} (hn : 1 ≤ n) (x : Address n) (q : Auxiliary n) (hq : q ∈ rootSet n) :
    (.inr (.inl q) : Qubit n) ∈ footprint n x := by
  unfold rootSet rootCarrier at hq
  rcases q with ⟨k, v, c⟩ | sw
  · have hk : layerDepth n k.val = 0 := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; rfl
      · rw [h]; exact layerDepth_last n hn
    unfold footprint
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fin_zero_fun_eq hk _ _
  · simp at hq

def uCfg {n : ℕ} (r : Retained n) : Basis n := assemble n (fun _ => false) r.1 r.2

def Good {n : ℕ} (x : Address n) (D : Database n) (r : Retained n) : Prop :=
  (∀ q : Auxiliary n, (.inr (.inl q) : Qubit n) ∈ footprint n x → r.1 q = false) ∧ r.2 x = D x

def brC {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (r : Retained n) : Basis n :=
  fun q => if (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x then
    historyConfig n j x b (fun a => uCfg r (memoryQ n a)) q else uCfg r q

def toRec {n : ℕ} (x : Address n) (c : Basis n) : Recorded n :=
  (x, (fun p => c (.inl p), (fun q => c (.inr (.inl q)), fun a => c (.inr (.inr a)))))

lemma fp_aux {n : ℕ} {x : Address n} {q : Qubit n} (h : q ∈ footprint n x) :
    ∃ a : Auxiliary n, q = .inr (.inl a) := by
  rcases q with p | (a | m)
  · unfold footprint at h; simp at h
  · exact ⟨a, rfl⟩
  · unfold footprint at h; simp at h

lemma uCfg_mem {n : ℕ} (r : Retained n) (a : Address n) : uCfg r (memoryQ n a) = r.2 a := rfl

lemma brC_off {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (r : Retained n) (q : Qubit n)
    (hp : ∀ p, q ≠ Sum.inl p) (hf : q ∉ footprint n x) : brC x b j r q = uCfg r q := by
  unfold brC
  rw [if_neg]
  rintro (⟨p, hp'⟩ | h)
  · exact hp p hp'
  · exact hf h

lemma brC_mem {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (r : Retained n) (a : Address n) :
    brC x b j r (memoryQ n a) = r.2 a := by
  rw [brC_off]
  · rfl
  · intro p h; cases h
  · intro h; obtain ⟨c, hc⟩ := fp_aux h; cases hc

lemma brC_on_eq {n : ℕ} (x : Address n) (D : Database n) (b : Bool) (j : ℕ) (r r' : Retained n)
    (hr : r.2 x = D x) (hr' : r'.2 x = D x) (q : Qubit n)
    (hq : (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x) : brC x b j r q = brC x b j r' q := by
  unfold brC
  rw [if_pos hq, if_pos hq]
  apply hist_rel j x b _ _ (by simp only [uCfg_mem]; rw [hr, hr'])
  intro a ha
  rcases hq with ⟨p, rfl⟩ | h
  · cases ha
  · obtain ⟨c, rfl⟩ := fp_aux h; cases ha

lemma brC_inj {n : ℕ} (x : Address n) (D : Database n) (b : Bool) (j : ℕ) (r r' : Retained n)
    (hr : Good x D r) (hr' : Good x D r') (h : brC x b j r = brC x b j r') : r = r' := by
  obtain ⟨r1, r2⟩ := r
  obtain ⟨r1', r2'⟩ := r'
  have e2 : r2 = r2' := by
    funext a
    have := congrFun h (memoryQ n a)
    rwa [brC_mem, brC_mem] at this
  have e1 : r1 = r1' := by
    funext a
    by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x
    · exact (hr.1 a ha).trans (hr'.1 a ha).symm
    · have := congrFun h (.inr (.inl a))
      rwa [brC_off _ _ _ _ _ (by intro p h; cases h) ha,
        brC_off _ _ _ _ _ (by intro p h; cases h) ha] at this
  rw [e1, e2]

lemma rb_toRec_inl {n : ℕ} (x : Address n) (c : Basis n) (k : Fin n) :
    recordedBits n (toRec x c) (.inl k) = x k := rfl

lemma rb_toRec_inr {n : ℕ} (x : Address n) (c : Basis n) (q : Qubit n) :
    recordedBits n (toRec x c) (.inr q) = c q := by
  rcases q with p | (a | m) <;> rfl

lemma toRec_uCfg {n : ℕ} (r : Retained n) :
    toRec (fun _ => false) (uCfg r) = ((fun _ => false), ((fun _ => false), r)) := rfl

lemma Gx_ext {n : ℕ} (E : StaticErrors n) (x : Address n) (α : Fin E.count) (hα : α ∈ Gx E x)
    (q : ExtendedQubit n) (hq : q ∈ extendedFootprint n x) : q ∉ E.support α := by
  simp only [Gx, Finset.mem_filter, Finset.mem_univ, true_and] at hα
  exact fun h => Finset.disjoint_left.mp hα h hq

lemma ext_port {n : ℕ} (x : Address n) (p : Ports n) : (.inr (.inl p) : ExtendedQubit n) ∈ extendedFootprint n x := by
  simp [extendedFootprint]

lemma ext_rec {n : ℕ} (x : Address n) (k : Fin n) : (.inl k : ExtendedQubit n) ∈ extendedFootprint n x := by
  simp [extendedFootprint]

lemma ext_memx {n : ℕ} (x : Address n) : (.inr (memoryQ n x) : ExtendedQubit n) ∈ extendedFootprint n x := by
  simp [extendedFootprint, memoryQ]

lemma ext_fp {n : ℕ} (x : Address n) (q : Qubit n) (hq : q ∈ footprint n x) :
    (.inr q : ExtendedQubit n) ∈ extendedFootprint n x := by
  obtain ⟨a, rfl⟩ := fp_aux hq
  simp only [extendedFootprint, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hq

lemma err_entry {n : ℕ} (E : StaticErrors n) (x : Address n) (D : Database n) (b : Bool) (j : ℕ)
    (α : Fin E.count) (hα : α ∈ Gx E x) (r r' : Retained n) (hr : Good x D r) (hr' : Good x D r') :
    E.term α (toRec x (brC x b j r')) (toRec x (brC x b j r)) =
      E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) := by
  obtain ⟨A, hA⟩ := E.supported α
  rw [hA, hA]
  have hiff : ∀ q, (recordedBits n (toRec x (brC x b j r')) q = recordedBits n (toRec x (brC x b j r)) q) ↔
      (recordedBits n (toRec (fun _ => false) (uCfg r')) q = recordedBits n (toRec (fun _ => false) (uCfg r)) q) := by
    intro q
    rcases q with k | q
    · simp only [rb_toRec_inl]
    · simp only [rb_toRec_inr]
      by_cases hq : (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x
      · rw [brC_on_eq x D b j r' r hr'.2 hr.2 q hq]
        simp only [true_iff]
        rcases hq with ⟨p, rfl⟩ | h
        · rfl
        · obtain ⟨a, rfl⟩ := fp_aux h
          show r'.1 a = r.1 a
          rw [hr.1 a h, hr'.1 a h]
      · have hp : ∀ p, q ≠ Sum.inl p := fun p h => hq (Or.inl ⟨p, h⟩)
        have hf : q ∉ footprint n x := fun h => hq (Or.inr h)
        rw [brC_off _ _ _ _ _ hp hf, brC_off _ _ _ _ _ hp hf]
  have hfun : ∀ r0 : Retained n, (fun q : {q // q ∈ E.support α} => recordedBits n (toRec x (brC x b j r0)) q.1) =
      (fun q : {q // q ∈ E.support α} => recordedBits n (toRec (fun _ => false) (uCfg r0)) q.1) := by
    intro r0
    funext ⟨q, hq⟩
    rcases q with k | q
    · exact absurd hq (Gx_ext E x α hα _ (ext_rec x k))
    · simp only [rb_toRec_inr]
      apply brC_off
      · intro p h; subst h; exact Gx_ext E x α hα _ (ext_port x p) hq
      · intro h; exact Gx_ext E x α hα _ (ext_fp x q h) hq
  rw [hfun r, hfun r']
  by_cases hc : ∀ q, q ∉ E.support α → recordedBits n (toRec x (brC x b j r')) q =
      recordedBits n (toRec x (brC x b j r)) q
  · rw [if_pos hc, if_pos (fun q hq => (hiff q).mp (hc q hq))]
  · rw [if_neg hc, if_neg (fun h => hc (fun q hq => (hiff q).mpr (h q hq)))]

lemma err_support {n : ℕ} (E : StaticErrors n) (x : Address n) (D : Database n) (b : Bool) (j : ℕ)
    (α : Fin E.count) (hα : α ∈ Gx E x) (r : Retained n) (hr : Good x D r) (i : Recorded n)
    (hi : E.term α i (toRec x (brC x b j r)) ≠ 0) :
    ∃ r', Good x D r' ∧ i = toRec x (brC x b j r') := by
  obtain ⟨A, hA⟩ := E.supported α
  rw [hA] at hi
  have hc : ∀ q, q ∉ E.support α → recordedBits n i q = recordedBits n (toRec x (brC x b j r)) q := by
    by_contra h; exact hi (if_neg h)
  have hext : ∀ q ∈ extendedFootprint n x, recordedBits n i q = recordedBits n (toRec x (brC x b j r)) q :=
    fun q hq => hc q (Gx_ext E x α hα q hq)
  let r' : Retained n := (fun a => if (.inr (.inl a) : Qubit n) ∈ footprint n x then false else i.2.2.1 a, i.2.2.2)
  have hmx : i.2.2.2 x = D x := by
    have := hext _ (ext_memx x)
    rw [rb_toRec_inr, brC_mem] at this
    rw [← hr.2]; exact this
  have hgood : Good x D r' := by
    refine ⟨fun a ha => ?_, hmx⟩
    simp only [r']; rw [if_pos ha]
  refine ⟨r', hgood, ?_⟩
  obtain ⟨i1, ip, ia, im⟩ := i
  have e1 : x = i1 := by
    funext k
    exact (hext _ (ext_rec x k)).symm
  subst e1
  have key : ∀ q, (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x →
      recordedBits n (x, ip, ia, im) (.inr q) = brC x b j r' q := by
    intro q hq
    rw [← brC_on_eq x D b j r r' hr.2 hmx q hq]
    have h := hext (.inr q) (by
      rcases hq with ⟨p, rfl⟩ | h
      · exact ext_port x p
      · exact ext_fp x q h)
    rw [h, rb_toRec_inr]
  simp only [toRec, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · funext p; exact key (.inl p) (Or.inl ⟨p, rfl⟩)
  · funext a
    by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x
    · exact key _ (Or.inr ha)
    · rw [brC_off _ _ _ _ _ (by intro p h; cases h) ha]
      show ia a = r'.1 a
      simp only [r']; rw [if_neg ha]
  · funext a; exact (brC_mem x b j r' a).symm

def asm {n : ℕ} (i : Physical n) : Basis n := assemble n i.1 i.2.1 i.2.2

lemma asm_toRec {n : ℕ} (x : Address n) (c : Basis n) : asm (toRec x c).2 = c := by
  funext q; rcases q with p | (a | m) <;> rfl

lemma toRec_asm {n : ℕ} (i : Recorded n) : toRec i.1 (asm i.2) = i := rfl

lemma ket_apply' {a : Type} [inst : DecidableEq a] (x y : a) :
    @ket a inst x y = if y = x then 1 else 0 := by
  unfold ket; split_ifs <;> simp_all

lemma mulVec_ket' {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) (c : α) :
    M *ᵥ ket c = fun y => M y c := by
  funext y; simp [Matrix.mulVec, dotProduct, ket_apply']

def push {n : ℕ} (x : Address n) (f : Basis n → ℂ) : Recorded n → ℂ :=
  fun i => if i.1 = x then f (asm i.2) else 0

lemma push_add {n : ℕ} (x : Address n) (f g : Basis n → ℂ) : push x (f + g) = push x f + push x g := by
  funext i; simp only [push, Pi.add_apply]; split_ifs <;> simp

lemma push_smul {n : ℕ} (x : Address n) (c : ℂ) (f : Basis n → ℂ) : push x (c • f) = c • push x f := by
  funext i; simp only [push, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma push_zero {n : ℕ} (x : Address n) : push x (0 : Basis n → ℂ) = 0 := by
  funext i; simp [push]

lemma push_sum {n : ℕ} {ι : Type} (s : Finset ι) (x : Address n) (f : ι → Basis n → ℂ) :
    push x (∑ k ∈ s, f k) = ∑ k ∈ s, push x (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [push_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, push_add, ih]

lemma push_ite {n : ℕ} (x : Address n) (P : Prop) [Decidable P] (f : Basis n → ℂ) :
    push x (if P then f else 0) = if P then push x f else 0 := by
  split_ifs <;> simp [push_zero]

lemma push_ket {n : ℕ} {inst : DecidableEq (Basis n)} (x : Address n) (w : Basis n) :
    push x (@ket _ inst w) = ket (toRec x w) := by
  funext i
  simp only [push, ket_apply']
  by_cases h1 : i.1 = x
  · rw [if_pos h1]
    by_cases h2 : asm i.2 = w
    · rw [if_pos h2, if_pos]; rw [← h1, ← h2]; rfl
    · rw [if_neg h2, if_neg]; intro h; apply h2; rw [h, asm_toRec]
  · rw [if_neg h1, if_neg]; intro h; apply h1; rw [h]; rfl

lemma recH_col {n : ℕ} (Ω Δ : ℝ) (x : Address n) (c : Basis n) :
    recordedHamiltonian n Ω Δ *ᵥ ket (toRec x c) = push x (physicalHamiltonian n Ω Δ *ᵥ ket c) := by
  rw [mulVec_ket', mulVec_ket']
  funext i
  have e : (toRec x c).1 = x := rfl
  simp only [recordedHamiltonian, push, fullMatrix, e]
  by_cases h : i.1 = x
  · rw [if_pos h, if_pos h]
    show physicalHamiltonian n Ω Δ (asm i.2) (asm (toRec x c).2) = _
    rw [asm_toRec]
  · rw [if_neg h, if_neg h]

lemma onQubit_offdiag {n : ℕ} (q : Qubit n) (A : Op Bool) (u v : Basis n) (h : u ≠ v)
    (hA : ∀ s t, s ≠ t → A s t = 0) : onQubit q A u v = 0 := by
  unfold onQubit
  split_ifs with h1
  · apply hA
    intro hs; apply h; funext r
    by_cases hr : r = q
    · subst hr; exact hs
    · exact h1 r hr
  · rfl

lemma pin_offdiag {n : ℕ} (Δ : ℝ) (u v : Basis n) (h : u ≠ v) : pinning n Δ u v = 0 := by
  unfold pinning
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro q _
  rw [number, onQubit_offdiag q _ u v h, mul_zero]
  intro s t hst
  simp only [outer, ket_apply']
  split_ifs <;> simp_all

lemma uCfg_inj {n : ℕ} {r r' : Retained n} (h : uCfg r = uCfg r') : r = r' := by
  obtain ⟨a, d⟩ := r; obtain ⟨a', d'⟩ := r'
  have e1 : a = a' := by funext q; exact congrFun h (.inr (.inl q))
  have e2 : d = d' := by funext q; exact congrFun h (.inr (.inr q))
  rw [e1, e2]

lemma uCfg_good_vac {n : ℕ} (x : Address n) (D : Database n) (r : Retained n) (hr : Good x D r) :
    ∀ q ∈ footprint n x, uCfg r q = false := by
  intro q hq
  obtain ⟨a, rfl⟩ := fp_aux hq
  exact hr.1 a hq

lemma compress_Kx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (r' r : Retained n) :
    compress (Kx E Ω Δ x) r' r = physicalHamiltonian n Ω Δ (uCfg r') (uCfg r) +
      ∑ α ∈ Gx E x, E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) := by
  simp only [compress, Kx, Matrix.add_apply, Matrix.sum_apply, recordedHamiltonian, fullMatrix]
  rfl

lemma good_of_compress {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (r' r : Retained n) (hr : Good x D r) (h : compress (Kx E Ω Δ x) r' r ≠ 0) : Good x D r' := by
  rw [compress_Kx] at h
  by_cases hph : physicalHamiltonian n Ω Δ (uCfg r') (uCfg r) = 0
  · rw [hph, zero_add] at h
    obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨A, hA⟩ := E.supported α
    rw [hA] at hne
    have hc : ∀ q, q ∉ E.support α → recordedBits n (toRec (fun _ => false) (uCfg r')) q =
        recordedBits n (toRec (fun _ => false) (uCfg r)) q := by
      by_contra hh; exact hne (if_neg hh)
    refine ⟨fun a ha => ?_, ?_⟩
    · have := hc (.inr (.inr (.inl a))) (Gx_ext E x α hα _ (ext_fp x _ ha))
      rw [rb_toRec_inr, rb_toRec_inr] at this
      exact this.trans (hr.1 a ha)
    · have := hc (.inr (memoryQ n x)) (Gx_ext E x α hα _ (ext_memx x))
      rw [rb_toRec_inr, rb_toRec_inr] at this
      exact this.trans hr.2
  · by_cases hrr : uCfg r' = uCfg r
    · rw [uCfg_inj hrr]; exact hr
    · have hH : hamiltonian n Ω (uCfg r') (uCfg r) ≠ 0 := by
        intro h0; apply hph
        rw [physicalHamiltonian, Matrix.add_apply, h0, pin_offdiag Δ _ _ hrr, add_zero]
      obtain ⟨-, h2, -⟩ := branch_separation n hn Ω Δ x false (uCfg r) (uCfg_good_vac x D r hr)
        (fun q => rfl) 0 (Nat.zero_le _)
      obtain ⟨hv, -, hm⟩ := h2 (uCfg r') hH
      refine ⟨fun a ha => hv _ ha, ?_⟩
      have := hm x
      rw [uCfg_mem, uCfg_mem] at this
      exact this.trans hr.2

def rvi {n : ℕ} (r : Retained n) : ℂ := if ∀ q ∈ rootSet n, r.1 q = false then 1 else 0

lemma Kidx_apply {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (r' r : Retained n) :
    Kidx E Ω Δ x r' r = rvi r' * compress (Kx E Ω Δ x) r' r * rvi r := by
  simp only [Kidx, rootVac, Matrix.diagonal_mul, Matrix.mul_diagonal, rvi]

lemma rvi_good {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (r : Retained n) (hr : Good x D r) :
    rvi r = 1 := by
  unfold rvi
  rw [if_pos]
  intro q hq
  exact hr.1 q (rootSet_footprint hn x q hq)

lemma Kidx_good {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (r' r : Retained n) (hr : Good x D r) (hr' : Good x D r') :
    Kidx E Ω Δ x r' r = compress (Kx E Ω Δ x) r' r := by
  rw [Kidx_apply, rvi_good hn x D r hr, rvi_good hn x D r' hr', one_mul, mul_one]

lemma Kidx_bad {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (r' r : Retained n) (hr : Good x D r) (hr' : ¬ Good x D r') : Kidx E Ω Δ x r' r = 0 := by
  rw [Kidx_apply]
  by_cases h : compress (Kx E Ω Δ x) r' r = 0
  · rw [h]; ring
  · exact absurd (good_of_compress hn E Ω Δ x D r' r hr h) hr'

lemma Kidx_bad' {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (r' r : Retained n) (hr' : Good x D r') (hr : ¬ Good x D r) : Kidx E Ω Δ x r' r = 0 := by
  have hH := herm_Kidx E Ω Δ x
  have : Kidx E Ω Δ x r' r = star (Kidx E Ω Δ x r r') := by
    conv_lhs => rw [← hH]
    rfl
  rw [this, Kidx_bad hn E Ω Δ x D r r' hr' hr, star_zero]

def brG {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (v : Basis n) : Basis n :=
  fun q => if (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x then
    historyConfig n j x b (fun a => v (memoryQ n a)) q else v q

lemma brC_eq_brG {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (r : Retained n) :
    brC x b j r = brG x b j (uCfg r) := rfl

def Vb {n : ℕ} (x : Address n) (D : Database n) (b : Bool) : Matrix (Recorded n) (Path n × Retained n) ℂ :=
  fun i k => if Good x D k.2 ∧ i = toRec x (brC x b k.1.val k.2) then 1 else 0

lemma Vcol_good {n : ℕ} (x : Address n) (D : Database n) (b : Bool) (k : Path n × Retained n)
    (hk : Good x D k.2) : (fun i => Vb x D b i k) = ket (toRec x (brC x b k.1.val k.2)) := by
  funext i; simp only [Vb, ket_apply', hk, true_and]

lemma Vcol_bad {n : ℕ} (x : Address n) (D : Database n) (b : Bool) (k : Path n × Retained n)
    (hk : ¬ Good x D k.2) : (fun i => Vb x D b i k) = 0 := by
  funext i; simp only [Vb, hk, false_and, if_false, Pi.zero_apply]

def cD (n : ℕ) (Δ : ℝ) : ℂ := ((((n+2 : ℕ) : ℝ) * Δ : ℝ) : ℂ)

def Bop {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : Op (Path n × Retained n) :=
  fun i k => (if i.2 = k.2 then pathHamiltonian (length n) Ω i.1 k.1 else 0) +
    (if i.1 = k.1 then Kidx E Ω Δ x i.2 k.2 else 0) + (if i = k then cD n Δ else 0)

lemma rhs_split {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) {M : Type} [AddCommGroup M] [Module ℂ M]
    (V : Path n × Retained n → M) (k : Path n × Retained n) :
    ∑ m, Bop E Ω Δ x m k • V m = (∑ j', pathHamiltonian (length n) Ω j' k.1 • V (j', k.2)) +
      (∑ r', Kidx E Ω Δ x r' k.2 • V (k.1, r')) + cD n Δ • V k := by
  simp only [Bop, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  congr 1
  congr 1
  · rw [Fintype.sum_prod_type (f := fun m : Path n × Retained n =>
      if m.2 = k.2 then pathHamiltonian (length n) Ω m.1 k.1 • V m else 0)]
    apply Finset.sum_congr rfl; intro j' _
    rw [Finset.sum_ite_eq']; simp
  · rw [Fintype.sum_prod_type (f := fun m : Path n × Retained n =>
      if m.1 = k.1 then Kidx E Ω Δ x m.2 k.2 • V m else 0)]
    rw [Finset.sum_eq_single k.1]
    · simp
    · intro j' _ hj'; apply Finset.sum_eq_zero; intro r' _; simp [hj']
    · simp
  · rw [Finset.sum_ite_eq']; simp

lemma pathH_apply' (L : ℕ) (Ω : ℝ) (j' j : Fin (L+1)) :
    pathHamiltonian L Ω j' j =
      (if j'.val = j.val + 1 then ((Ω / 2 * Real.sqrt (((j.val+1 : ℕ) : ℝ) * ((L - j.val : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) +
      (if j.val = j'.val + 1 then ((Ω / 2 * Real.sqrt (((j'.val+1 : ℕ) : ℝ) * ((L - j'.val : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) := by
  unfold pathHamiltonian
  rw [Matrix.sum_apply]
  have ho : ∀ (a c j' j : Fin (L+1)), outer (ket a) (ket c) j' j = if j' = a ∧ j = c then 1 else 0 := by
    intro a c j' j; unfold outer; simp only [ket_apply']; split_ifs <;> simp_all
  simp only [Matrix.smul_apply, Matrix.add_apply, ho, smul_eq_mul, mul_add, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib]
  congr 1
  · by_cases h : j'.val = j.val + 1
    · have hlt : j.val < L := by have := j'.2; omega
      rw [if_pos h, Finset.sum_eq_single ⟨j.val, hlt⟩]
      · rw [if_pos ⟨Fin.ext h, Fin.ext rfl⟩]
      · intro i _ hi
        rw [if_neg]; rintro ⟨_, hj⟩; apply hi; ext; simp only [Fin.ext_iff] at hj; simp; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]; rintro ⟨h1, h2⟩; apply h; simp [Fin.ext_iff] at h1 h2; omega
  · by_cases h : j.val = j'.val + 1
    · have hlt : j'.val < L := by have := j.2; omega
      rw [if_pos h, Finset.sum_eq_single ⟨j'.val, hlt⟩]
      · rw [if_pos ⟨Fin.ext rfl, Fin.ext h⟩]
      · intro i _ hi
        rw [if_neg]; rintro ⟨hj, _⟩; apply hi; ext; simp only [Fin.ext_iff] at hj; simp; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]; rintro ⟨h1, h2⟩; apply h; simp [Fin.ext_iff] at h1 h2; omega

lemma path_terms {n : ℕ} (Ω : ℝ) {M : Type} [AddCommGroup M] [Module ℂ M] (W : ℕ → M) (j : Path n) :
    ∑ j' : Path n, pathHamiltonian (length n) Ω j' j • W j'.val =
      (if j.val < length n then (coupling n Ω j.val : ℂ) • W (j.val+1) else 0) +
      (if 0 < j.val then (coupling n Ω (j.val-1) : ℂ) • W (j.val-1) else 0) := by
  simp only [pathH_apply', add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · by_cases hjl : j.val < length n
    · rw [if_pos hjl, Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
      · rw [if_pos rfl]; rfl
      · intro j' _ hj'; rw [if_neg]; intro h; exact hj' (Fin.ext h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hjl]
      apply Finset.sum_eq_zero; intro j' _
      rw [if_neg]; intro h; have := j'.2; omega
  · by_cases hj0 : 0 < j.val
    · rw [if_pos hj0, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
        simp only [coupling]
      · intro j' _ hj'; rw [if_neg]; intro h; apply hj'; exact Fin.ext (by simp; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hj0]
      apply Finset.sum_eq_zero; intro j' _
      rw [if_neg]; omega

lemma reindex_retained {n : ℕ} {M : Type} [AddCommMonoid M] (f : Basis n → M)
    (hf : ∀ v, f v ≠ 0 → ∀ p, v (.inl p) = false) : ∑ v, f v = ∑ r : Retained n, f (uCfg r) := by
  rw [← Finset.sum_image (fun a _ b _ h => uCfg_inj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  by_contra h
  apply hv
  rw [Finset.mem_image]
  refine ⟨(fun q => v (.inr (.inl q)), fun a => v (.inr (.inr a))), Finset.mem_univ _, ?_⟩
  funext q; rcases q with p | (a | m)
  · exact (hf v h p).symm
  · rfl
  · rfl

lemma match_H {n : ℕ} (hn : 1 ≤ n) (Ω Δ : ℝ) (x : Address n) (D : Database n) (b : Bool) (j : Path n)
    (r : Retained n) (hr : Good x D r) :
    ∑ v, hamiltonian n Ω v (uCfg r) • ket (toRec x (brG x b j.val v)) =
      ∑ r', hamiltonian n Ω (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) := by
  obtain ⟨-, h2, -⟩ := branch_separation n hn Ω Δ x b (uCfg r) (uCfg_good_vac x D r hr)
    (fun q => rfl) j.val (by omega)
  rw [reindex_retained]
  · apply Finset.sum_congr rfl; intro r' _
    by_cases h0 : hamiltonian n Ω (uCfg r') (uCfg r) = 0
    · rw [h0, zero_smul, zero_smul]
    · obtain ⟨hv, -, hm⟩ := h2 _ h0
      have hg : Good x D r' := by
        refine ⟨fun a ha => hv _ ha, ?_⟩
        have := hm x; rw [uCfg_mem, uCfg_mem] at this; exact this.trans hr.2
      rw [Vcol_good x D b (j, r') hg]
      rfl
  · intro v hv p
    have h0 : hamiltonian n Ω v (uCfg r) ≠ 0 := fun h => hv (by rw [h, zero_smul])
    exact (h2 v h0).2.1 p

lemma match_P {n : ℕ} (Δ : ℝ) (x : Address n) (D : Database n) (b : Bool) (j : Path n)
    (r : Retained n) (hr : Good x D r) :
    pinning n Δ (uCfg r) (uCfg r) • ket (toRec x (brC x b j.val r)) =
      ∑ r', pinning n Δ (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) := by
  rw [Finset.sum_eq_single r]
  · rw [Vcol_good x D b (j, r) hr]
  · intro r' _ hr'
    rw [pin_offdiag Δ _ _ (fun h => hr' (uCfg_inj h)), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma toRec_inj {n : ℕ} (x : Address n) {c c' : Basis n} (h : toRec x c = toRec x c') : c = c' := by
  rw [← asm_toRec x c, ← asm_toRec x c', h]

lemma match_E {n : ℕ} (E : StaticErrors n) (x : Address n) (D : Database n) (b : Bool) (j : Path n)
    (α : Fin E.count) (hα : α ∈ Gx E x) (r : Retained n) (hr : Good x D r) :
    (fun i => E.term α i (toRec x (brC x b j.val r))) =
      ∑ r', E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) •
        (fun i => Vb x D b i (j, r')) := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hex : ∃ r0, Good x D r0 ∧ i = toRec x (brC x b j.val r0)
  · obtain ⟨r0, hg0, rfl⟩ := hex
    rw [Finset.sum_eq_single r0]
    · simp only [Vb, hg0, true_and, if_true, mul_one]
      exact err_entry E x D b j.val α hα r r0 hr hg0
    · intro r' _ hr'
      simp only [Vb]
      rw [if_neg, mul_zero]
      rintro ⟨hg', he⟩
      exact hr' (brC_inj x D b j.val r' r0 hg' hg0 (toRec_inj x he).symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      exact hex (err_support E x D b j.val α hα r hr i hne)
    · intro r' _
      simp only [Vb]
      rw [if_neg, mul_zero]
      rintro ⟨hg', he⟩
      exact hex ⟨r', hg', he⟩

lemma sum_mulVec' {a ι : Type} [Fintype a] (s : Finset ι) (A : ι → Op a) (v : a → ℂ) :
    (∑ i ∈ s, A i) *ᵥ v = ∑ i ∈ s, A i *ᵥ v := by
  funext y
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm

theorem col_eq {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (b : Bool) (k : Path n × Retained n) :
    Kx E Ω Δ x *ᵥ (fun i => Vb x D b i k) = ∑ m, Bop E Ω Δ x m k • (fun i => Vb x D b i m) := by
  rw [rhs_split]
  obtain ⟨j, r⟩ := k
  dsimp only
  by_cases hr : Good x D r
  · have hpath : ∑ j' : Path n, pathHamiltonian (length n) Ω j' j • (fun i => Vb x D b i (j', r)) =
        ∑ j' : Path n, pathHamiltonian (length n) Ω j' j • ket (toRec x (brC x b j'.val r)) := by
      apply Finset.sum_congr rfl; intro j' _; rw [Vcol_good x D b (j', r) hr]
    rw [hpath, path_terms Ω (fun m => ket (toRec x (brC x b m r))) j]
    have hK : ∑ r', Kidx E Ω Δ x r' r • (fun i => Vb x D b i (j, r')) =
        ∑ r', hamiltonian n Ω (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) +
        ∑ r', pinning n Δ (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) +
        ∑ α ∈ Gx E x, ∑ r', E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) •
          (fun i => Vb x D b i (j, r')) := by
      rw [Finset.sum_comm (s := Gx E x), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r' _
      by_cases hr' : Good x D r'
      · rw [Kidx_good hn E Ω Δ x D r' r hr hr', compress_Kx, physicalHamiltonian, Matrix.add_apply,
          add_smul, add_smul, Finset.sum_smul]
      · rw [Vcol_bad x D b (j, r') hr']; simp
    rw [hK, Vcol_good x D b (j, r) hr]
    dsimp only
    have hb := branch_separation n hn Ω Δ x b (uCfg r) (uCfg_good_vac x D r hr) (fun q => rfl) j.val (by omega)
    have hb1 : hamiltonian n Ω *ᵥ ket (brG x b j.val (uCfg r)) =
        (if j.val < length n then (coupling n Ω j.val : ℂ) • ket (brG x b (j.val+1) (uCfg r)) else 0) +
        (if 0 < j.val then (coupling n Ω (j.val-1) : ℂ) • ket (brG x b (j.val-1) (uCfg r)) else 0) +
        ∑ v, hamiltonian n Ω v (uCfg r) • ket (brG x b j.val v) := hb.1
    have hb3 : pinning n Δ *ᵥ ket (brG x b j.val (uCfg r)) =
        cD n Δ • ket (brG x b j.val (uCfg r)) +
          pinning n Δ (uCfg r) (uCfg r) • ket (brG x b j.val (uCfg r)) := hb.2.2
    have hE : ∑ α ∈ Gx E x, E.term α *ᵥ ket (toRec x (brC x b j.val r)) =
        ∑ α ∈ Gx E x, ∑ r', E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) •
          (fun i => Vb x D b i (j, r')) := by
      apply Finset.sum_congr rfl; intro α hα
      rw [mulVec_ket']
      exact match_E E x D b j α hα r hr
    rw [Kx, Matrix.add_mulVec, sum_mulVec', hE, recH_col, physicalHamiltonian, Matrix.add_mulVec, push_add,
      brC_eq_brG, hb1, hb3]
    simp only [push_add, push_ite, push_smul, push_ket, push_sum]
    have hP : pinning n Δ (uCfg r) (uCfg r) • ket (toRec x (brG x b j.val (uCfg r))) =
        ∑ r', pinning n Δ (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) := match_P Δ x D b j r hr
    rw [match_H hn Ω Δ x D b j r hr, hP]
    simp only [brC_eq_brG]
    abel
  · rw [Vcol_bad x D b (j, r) hr, Matrix.mulVec_zero]
    have h1 : ∑ j' : Path n, pathHamiltonian (length n) Ω j' j • (fun i => Vb x D b i (j', r)) = 0 := by
      apply Finset.sum_eq_zero; intro j' _; rw [Vcol_bad x D b (j', r) hr, smul_zero]
    have h2 : ∑ r', Kidx E Ω Δ x r' r • (fun i => Vb x D b i (j, r')) = 0 := by
      apply Finset.sum_eq_zero; intro r' _
      by_cases hr' : Good x D r'
      · rw [Kidx_bad' hn E Ω Δ x D r' r hr' hr, zero_smul]
      · rw [Vcol_bad x D b (j, r') hr', smul_zero]
    rw [h1, h2, smul_zero]; simp

theorem intertwine {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (b : Bool) : Kx E Ω Δ x * Vb x D b = Vb x D b * Bop E Ω Δ x := by
  ext i k
  have := congrFun (col_eq hn E Ω Δ x D b k) i
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [show (∑ j, Kx E Ω Δ x i j * Vb x D b j k) = (Kx E Ω Δ x *ᵥ fun i => Vb x D b i k) i from rfl, this]
  apply Finset.sum_congr rfl; intro m _; ring

def kA {P R : Type} [DecidableEq R] (H : Op P) : Op (P × R) := fun i k => if i.2 = k.2 then H i.1 k.1 else 0
def kB {P R : Type} [DecidableEq P] (K : Op R) : Op (P × R) := fun i k => if i.1 = k.1 then K i.2 k.2 else 0

lemma Bop_split {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    Bop E Ω Δ x = kA (pathHamiltonian (length n) Ω) + kB (Kidx E Ω Δ x) +
      Matrix.diagonal (fun _ => cD n Δ) := by
  ext i k; simp only [Bop, kA, kB, Matrix.add_apply, Matrix.diagonal_apply]

lemma kA_kB_comm {P R : Type} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R] (H : Op P) (K : Op R) :
    (kA H : Op (P × R)) * kB K = kB K * kA H := by
  ext i k
  simp only [Matrix.mul_apply, kA, kB]
  rw [Fintype.sum_prod_type (f := fun m : P × R => (if i.2 = m.2 then H i.1 m.1 else 0) *
    (if m.1 = k.1 then K m.2 k.2 else 0))]
  rw [Fintype.sum_prod_type (f := fun m : P × R => (if i.1 = m.1 then K i.2 m.2 else 0) *
    (if m.2 = k.2 then H m.1 k.1 else 0))]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_eq_single k.1, Finset.sum_eq_single i.1]
  · simp only [if_true]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]; ring
  · intro p _ hp; simp [Ne.symm hp]
  · simp
  · intro p _ hp; simp [hp]
  · simp

lemma diag_comm {a : Type} [Fintype a] [DecidableEq a] (M : Op a) (c : ℂ) :
    M * Matrix.diagonal (fun _ => c) = Matrix.diagonal (fun _ => c) * M := by
  ext i k; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

lemma evolve_kB_vec {P R : Type} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R] (K : Op R) (t : ℝ)
    (p0 : P) (φ : R → ℂ) :
    evolve (kB K : Op (P × R)) t *ᵥ (fun m => if m.1 = p0 then φ m.2 else 0) =
      fun m => if m.1 = p0 then (evolve K t *ᵥ φ) m.2 else 0 := by
  let Wv : Matrix (P × R) R ℂ := fun m r => if m.1 = p0 ∧ m.2 = r then 1 else 0
  have hW : (kB K : Op (P × R)) * Wv = Wv * K := by
    ext i r
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [kB, Wv]
    rw [Fintype.sum_prod_type (f := fun m : P × R => (if i.1 = m.1 then K i.2 m.2 else 0) *
      (if m.1 = p0 ∧ m.2 = r then 1 else 0))]
    simp only [ite_and, ite_mul, mul_ite, mul_one, mul_zero, zero_mul]
    rw [Finset.sum_eq_single i.1]
    · by_cases h : i.1 = p0
      · subst h; simp [Finset.sum_ite_eq']
      · simp [h]
    · intro p _ hp; simp [Ne.symm hp]
    · simp
  have hev := matrix_exp_toolkit.1 _ _ Wv t hW
  have hv : ∀ ψ : R → ℂ, Wv *ᵥ ψ = fun m => if m.1 = p0 then ψ m.2 else 0 := by
    intro ψ; funext m
    simp only [Matrix.mulVec, dotProduct, Wv, ite_and, ite_mul, one_mul, zero_mul]
    split_ifs with h
    · rw [Finset.sum_ite_eq]; simp
    · simp
  rw [← hv φ, Matrix.mulVec_mulVec, hev, ← Matrix.mulVec_mulVec, hv]

lemma evolve_kA_vec {P R : Type} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R] (H : Op P) (t : ℝ)
    (p0 : P) (ψ : R → ℂ) :
    evolve (kA H : Op (P × R)) t *ᵥ (fun m => if m.1 = p0 then ψ m.2 else 0) =
      fun m => (evolve H t *ᵥ ket p0) m.1 * ψ m.2 := by
  let Uv : Matrix (P × R) P ℂ := fun m p => if m.1 = p then ψ m.2 else 0
  have hU : (kA H : Op (P × R)) * Uv = Uv * H := by
    ext i p
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [kA, Uv]
    rw [Fintype.sum_prod_type (f := fun m : P × R => (if i.2 = m.2 then H i.1 m.1 else 0) *
      (if m.1 = p then ψ m.2 else 0))]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero]
    rw [Finset.sum_eq_single p]
    · simp only [if_true]; rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]
      rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]; ring
    · intro q _ hq; simp [hq]
    · simp
  have hev := matrix_exp_toolkit.1 _ _ Uv t hU
  have hv : ∀ f : P → ℂ, Uv *ᵥ f = fun m => f m.1 * ψ m.2 := by
    intro f; funext m
    simp only [Matrix.mulVec, dotProduct, Uv, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]; ring
  have h0 : (fun m : P × R => if m.1 = p0 then ψ m.2 else 0) = Uv *ᵥ ket p0 := by
    rw [hv]; funext m; simp only [ket_apply']; split_ifs <;> simp
  rw [h0, Matrix.mulVec_mulVec, hev, ← Matrix.mulVec_mulVec, hv]

lemma evolve_Bop_vec {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (t : ℝ) (φ : Retained n → ℂ) :
    evolve (Bop E Ω Δ x) t *ᵥ (fun m => if m.1 = (⟨0, by omega⟩ : Path n) then φ m.2 else 0) =
      Complex.exp (-(t:ℂ) * Complex.I * cD n Δ) • fun m =>
        (evolve (pathHamiltonian (length n) Ω) t *ᵥ ket (⟨0, by omega⟩ : Path n)) m.1 *
          (evolve (Kidx E Ω Δ x) t *ᵥ φ) m.2 := by
  rw [Bop_split]
  have hc1 := kA_kB_comm (pathHamiltonian (length n) Ω) (Kidx E Ω Δ x)
  rw [matrix_exp_toolkit.2.2.1 _ _ t (diag_comm _ _), matrix_exp_toolkit.2.2.1 _ _ t hc1,
    matrix_exp_toolkit.2.2.2.2.1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e : (Matrix.diagonal fun _ : Path n × Retained n => Complex.exp (-(t:ℂ) * Complex.I * cD n Δ)) *ᵥ
      (fun m : Path n × Retained n => (if m.1 = (⟨0, by omega⟩ : Path n) then φ m.2 else 0)) =
      fun m => if m.1 = (⟨0, by omega⟩ : Path n) then (Complex.exp (-(t:ℂ) * Complex.I * cD n Δ) • φ) m.2 else 0 := by
    funext m; rw [Matrix.mulVec_diagonal]; split_ifs <;> simp
  rw [e, evolve_kB_vec, evolve_kA_vec, Matrix.mulVec_smul]
  funext m; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma carrier_eq_iff {n : ℕ} (k k0 : Fin (length n + 1)) (v : Fin (layerDepth n k) → Bool) (s s0 : Fin 3) :
    (⟨k, (v, s)⟩ : Carrier n) = ⟨k0, (fun _ => false, s0)⟩ ↔ k = k0 ∧ v = (fun _ => false) ∧ s = s0 := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma endpoint_port {n j : ℕ} (x : Address n) (b : Bool) (D : Database n) (p : Ports n) :
    endpoint n j x b D (.inl p) = portEncoding n (x, b) p := by
  obtain ⟨k, c⟩ := p; rfl

lemma endpoint_carrier {n j : ℕ} (x : Address n) (b : Bool) (D : Database n) (k : Fin (length n + 1))
    (v : Fin (layerDepth n k) → Bool) (s : Fin 3) :
    endpoint n j x b D (.inr (.inl (.inl ⟨k, (v, s)⟩))) =
      decide (k.val = j % (length n + 1) ∧ v = (fun _ => false) ∧ s = 0) := by
  have e0 : endpoint n j x b D (.inr (.inl (.inl ⟨k, (v, s)⟩))) =
      ((⟨k, (v, s)⟩ : Carrier n) == ⟨⟨j % (length n + 1), Nat.mod_lt _ (by omega)⟩, (fun _ => false, 0)⟩) := rfl
  rw [e0]
  by_cases h : k.val = j % (length n + 1) ∧ v = (fun _ => false) ∧ s = 0
  · rw [decide_eq_true h, beq_iff_eq, carrier_eq_iff]
    exact ⟨Fin.ext h.1, h.2.1, h.2.2⟩
  · rw [decide_eq_false h, beq_eq_false_iff_ne, Ne, carrier_eq_iff]
    rintro ⟨h1, h2, h3⟩; exact h ⟨by rw [h1], h2, h3⟩

lemma endpoint_switch {n j : ℕ} (x : Address n) (b : Bool) (D : Database n) (sw : Switch n) :
    endpoint n j x b D (.inr (.inl (.inr sw))) = false := rfl

lemma mem_rootCarrier {n j : ℕ} (k : Fin (length n + 1)) (v : Fin (layerDepth n k) → Bool) (s : Fin 3) :
    (.inl ⟨k, (v, s)⟩ : Auxiliary n) ∈ rootCarrier n j ↔ k.val = j ∧ v = (fun _ => false) := by
  simp [rootCarrier]

lemma not_mem_rootCarrier_sw {n j : ℕ} (sw : Switch n) : (.inr sw : Auxiliary n) ∉ rootCarrier n j := by
  simp [rootCarrier]

lemma hist_zero {n : ℕ} (x : Address n) (b : Bool) (D : Database n) :
    historyConfig n 0 x b D = endpoint n 0 x b D := by
  simp [historyConfig]

def fill {n : ℕ} (S : Finset (Auxiliary n)) (c : AuxBasis n) (r : Retained n) : Retained n :=
  (fun a => if a ∈ S then c a else r.1 a, r.2)

lemma brC_zero {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (b : Bool) (r : Retained n)
    (hr : Good x D r) :
    toRec x (brC x b 0 r) = (x, (portEncoding n (x, b), fill (rootCarrier n 0) (startCarrier n) r)) := by
  simp only [toRec, fill, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · funext p
    simp only [brC]
    rw [if_pos (Or.inl ⟨p, rfl⟩), hist_zero, endpoint_port]
  · funext a
    by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x
    · simp only [brC]
      rw [if_pos (Or.inr ha), hist_zero]
      rcases a with ⟨k, v, s⟩ | sw
      · rw [endpoint_carrier]
        by_cases h0 : k.val = 0 ∧ v = (fun _ => false)
        · rw [if_pos ((mem_rootCarrier k v s).mpr h0)]
          simp only [startCarrier, Nat.zero_mod]
          rfl
        · rw [if_neg (fun h => h0 ((mem_rootCarrier k v s).mp h)), hr.1 _ ha]
          apply decide_eq_false
          rintro ⟨h1, h2, -⟩; exact h0 ⟨by simpa using h1, h2⟩
      · rw [endpoint_switch, if_neg (not_mem_rootCarrier_sw sw), hr.1 _ ha]
    · rw [brC_off _ _ _ _ _ (by intro p h; cases h) ha]
      rw [if_neg (fun h => ha (rootSet_footprint hn x a (Finset.mem_union_left _ h)))]
      rfl
  · funext a; exact brC_mem x b 0 r a

lemma brC_last {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (b : Bool) (r : Retained n)
    (hr : Good x D r) :
    toRec x (brC x b (length n) r) =
      (x, (portEncoding n (x, xor b (D x)), fill (rootSet n) (endCarrier n) r)) := by
  have hfin : historyConfig n (length n) x b (fun a => uCfg r (memoryQ n a)) =
      endpoint n (length n) x (xor b (D x)) (fun a => uCfg r (memoryQ n a)) := by
    rw [final_history n hn x b]; simp only [uCfg_mem]; rw [hr.2]
  have hL : 1 ≤ length n := by
    obtain ⟨l, hl⟩ := schedule_last n hn; unfold length; rw [hl]; simp
  simp only [toRec, fill, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · funext p
    simp only [brC]
    rw [if_pos (Or.inl ⟨p, rfl⟩), hfin, endpoint_port]
  · funext a
    by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x
    · simp only [brC]
      rw [if_pos (Or.inr ha), hfin]
      rcases a with ⟨k, v, s⟩ | sw
      · rw [endpoint_carrier, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
        by_cases h0 : (k.val = 0 ∧ v = (fun _ => false)) ∨ (k.val = length n ∧ v = (fun _ => false))
        · rw [if_pos (by
            rcases h0 with h | h
            · exact Finset.mem_union_left _ ((mem_rootCarrier k v s).mpr h)
            · exact Finset.mem_union_right _ ((mem_rootCarrier k v s).mpr h))]
          simp only [endCarrier]
        · rw [if_neg (by
            intro h; rcases Finset.mem_union.mp h with h | h
            · exact h0 (Or.inl ((mem_rootCarrier k v s).mp h))
            · exact h0 (Or.inr ((mem_rootCarrier k v s).mp h))), hr.1 _ ha]
          simp only [decide_eq_false_iff_not]
          rintro ⟨h1, h2, -⟩; exact h0 (Or.inr ⟨h1, h2⟩)
      · rw [endpoint_switch, if_neg (by
          intro h; rcases Finset.mem_union.mp h with h | h <;> exact not_mem_rootCarrier_sw sw h), hr.1 _ ha]
    · rw [brC_off _ _ _ _ _ (by intro p h; cases h) ha]
      rw [if_neg (fun h => ha (rootSet_footprint hn x a h))]
      rfl
  · funext a; exact brC_mem x b (length n) r a

lemma WS_entry {n : ℕ} (S : Finset (Auxiliary n)) (c : AuxBasis n) (i : Recorded n) (l : Logical n)
    (r : Retained n) (hr : ∀ q ∈ S, r.1 q = false) :
    (recordEncoding n * auxLift (setOp S c)) i (l, r) =
      if i = (l.1, (portEncoding n l, fill S c r)) then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (l, fill S c r)]
  · have hs : auxLift (setOp S c) (l, fill S c r) (l, r) = 1 := by
      have hcond : (∀ s ∈ S, (fill S c r).1 s = c s) ∧
          r.1 = (fun s => if s ∈ S then false else (fill S c r).1 s) := by
        refine ⟨fun s hs => by simp [fill, hs], ?_⟩
        funext a; by_cases ha : a ∈ S
        · simp [fill, ha, hr a ha]
        · simp [fill, ha]
      unfold auxLift setOp
      rw [if_pos ⟨rfl, rfl⟩, if_pos hcond]
    rw [hs, mul_one]
    by_cases h : i = (l.1, (portEncoding n l, fill S c r))
    · subst h; simp [recordEncoding]
    · rw [if_neg h]; simp only [recordEncoding]; rw [if_neg]
      rintro ⟨h1, h2, h3⟩; exact h (Prod.ext h1 (Prod.ext h2 h3))
  · intro m _ hm
    simp only [auxLift, setOp]
    by_cases h1 : m.1 = l ∧ m.2.2 = r.2
    · rw [if_pos h1]
      by_cases h2 : (∀ s ∈ S, m.2.1 s = c s) ∧ r.1 = (fun s => if s ∈ S then false else m.2.1 s)
      · exfalso; apply hm
        obtain ⟨m1, m2, m3⟩ := m
        simp only at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        simp only [fill, Prod.mk.injEq, true_and, and_true]
        funext a; by_cases ha : a ∈ S
        · simp [ha, h2.1 a ha]
        · simp [ha, h2.2]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma good_root0 {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (r : Retained n) (hr : Good x D r) :
    ∀ q ∈ rootCarrier n 0, r.1 q = false :=
  fun q hq => hr.1 q (rootSet_footprint hn x q (Finset.mem_union_left _ hq))

lemma good_rootSet {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (r : Retained n) (hr : Good x D r) :
    ∀ q ∈ rootSet n, r.1 q = false :=
  fun q hq => hr.1 q (rootSet_footprint hn x q hq)

def P0Idx {n : ℕ} : Path n := ⟨0, by omega⟩
def PLIdx {n : ℕ} : Path n := ⟨length n, by omega⟩

lemma WP0_vec {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (b : Bool) (φ : Retained n → ℂ)
    (hφ : ∀ r, φ r ≠ 0 → Good x D r) :
    (recordEncoding n * P0 n) *ᵥ (fun l : Logical n × Retained n => if l.1 = (x, b) then φ l.2 else 0) =
      Vb x D b *ᵥ (fun m => if m.1 = P0Idx then φ m.2 else 0) := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type (f := fun l : Logical n × Retained n =>
    (recordEncoding n * P0 n) i l * (if l.1 = (x, b) then φ l.2 else 0))]
  rw [Fintype.sum_prod_type (f := fun m : Path n × Retained n =>
    Vb x D b i m * (if m.1 = P0Idx then φ m.2 else 0))]
  rw [Finset.sum_eq_single (x, b), Finset.sum_eq_single P0Idx]
  · apply Finset.sum_congr rfl; intro r _
    simp only [if_true]
    by_cases hr : Good x D r
    · rw [P0, WS_entry _ _ _ _ _ (good_root0 hn x D r hr)]
      simp only [Vb, hr, true_and]
      rw [show (P0Idx : Path n).val = 0 from rfl, brC_zero hn x D b r hr]
    · have : φ r = 0 := by by_contra h; exact hr (hφ r h)
      rw [this, mul_zero, mul_zero]
  · intro j _ hj; apply Finset.sum_eq_zero; intro r _; rw [if_neg hj, mul_zero]
  · simp
  · intro l _ hl; apply Finset.sum_eq_zero; intro r _; rw [if_neg hl, mul_zero]
  · simp

lemma Gop_vec {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (b : Bool) (ψ : Retained n → ℂ)
    (hψ : ∀ r, ψ r ≠ 0 → Good x D r) :
    Gop n *ᵥ (fun l : Logical n × Retained n => if l.1 = (x, xor b (D x)) then ψ l.2 else 0) =
      Vb x D b *ᵥ (fun m => if m.1 = PLIdx then ψ m.2 else 0) := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type (f := fun l : Logical n × Retained n =>
    Gop n i l * (if l.1 = (x, xor b (D x)) then ψ l.2 else 0))]
  rw [Fintype.sum_prod_type (f := fun m : Path n × Retained n =>
    Vb x D b i m * (if m.1 = PLIdx then ψ m.2 else 0))]
  rw [Finset.sum_eq_single (x, xor b (D x)), Finset.sum_eq_single PLIdx]
  · apply Finset.sum_congr rfl; intro r _
    simp only [if_true]
    by_cases hr : Good x D r
    · rw [Gop, FL, WS_entry _ _ _ _ _ (good_rootSet hn x D r hr)]
      simp only [Vb, hr, true_and]
      rw [show (PLIdx : Path n).val = length n from rfl, brC_last hn x D b r hr]
    · have : ψ r = 0 := by by_contra h; exact hr (hψ r h)
      rw [this, mul_zero, mul_zero]
  · intro j _ hj; apply Finset.sum_eq_zero; intro r _; rw [if_neg hj, mul_zero]
  · simp
  · intro l _ hl; apply Finset.sum_eq_zero; intro r _; rw [if_neg hl, mul_zero]
  · simp

def goodProj {n : ℕ} (x : Address n) (D : Database n) : Op (Retained n) :=
  Matrix.diagonal fun r => if Good x D r then 1 else 0

lemma Kidx_goodProj {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n) :
    Kidx E Ω Δ x * goodProj x D = goodProj x D * Kidx E Ω Δ x := by
  ext r' r
  simp only [goodProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hr : Good x D r <;> by_cases hr' : Good x D r'
  · simp [hr, hr']
  · simp [hr, hr', Kidx_bad hn E Ω Δ x D r' r hr hr']
  · simp [hr, hr', Kidx_bad' hn E Ω Δ x D r' r hr' hr]
  · simp [hr, hr']

lemma good_inv {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (t : ℝ) (φ : Retained n → ℂ) (hφ : ∀ r, φ r ≠ 0 → Good x D r) :
    ∀ r, (evolve (Kidx E Ω Δ x) t *ᵥ φ) r ≠ 0 → Good x D r := by
  have hc := matrix_exp_toolkit.2.2.2.1 _ _ t (Kidx_goodProj hn E Ω Δ x D)
  have hφ' : goodProj x D *ᵥ φ = φ := by
    funext r; simp only [goodProj, Matrix.mulVec_diagonal]
    by_cases hr : Good x D r
    · simp [hr]
    · have : φ r = 0 := by by_contra h; exact hr (hφ r h)
      simp [hr, this]
  intro r hr
  rw [← hφ', Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec] at hr
  simp only [goodProj, Matrix.mulVec_diagonal] at hr
  by_contra h; exact hr (by simp [h])

lemma phase_eq {n : ℕ} (Ω Δ : ℝ) :
    Complex.exp (-((Real.pi / Ω : ℝ) : ℂ) * Complex.I * cD n Δ) * Complex.exp (Complex.I * (phase (length n) : ℂ)) =
      gphase (n := n) Ω Δ := by
  rw [← Complex.exp_add, gphase, cD]
  congr 1
  push_cast
  ring

theorem exact0 {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (hΩ : 0 < Ω) (x : Address n)
    (D : Database n) (b : Bool) (φ : Retained n → ℂ) (hφ : ∀ r, φ r ≠ 0 → Good x D r) :
    (evolve (Kx E Ω Δ x) (Real.pi / Ω) * recordEncoding n * P0 n) *ᵥ
        (fun l : Logical n × Retained n => if l.1 = (x, b) then φ l.2 else 0) =
      gphase (n := n) Ω Δ • (Gop n *ᵥ (fun l : Logical n × Retained n =>
        if l.1 = (x, xor b (D x)) then (evolve (Kidx E Ω Δ x) (Real.pi / Ω) *ᵥ φ) l.2 else 0)) := by
  have hev := matrix_exp_toolkit.1 _ _ (Vb x D b) (Real.pi / Ω) (intertwine hn E Ω Δ x D b)
  have hPST : evolve (pathHamiltonian (length n) Ω) (Real.pi / Ω) *ᵥ ket (P0Idx : Path n) =
      Complex.exp (Complex.I * (phase (length n) : ℂ)) • ket (PLIdx : Path n) := by
    convert deterministic_transfer (length n) Ω hΩ using 3
    all_goals rfl
  rw [Gop_vec hn x D b _ (good_inv hn E Ω Δ x D _ φ hφ), Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    WP0_vec hn x D b φ hφ, Matrix.mulVec_mulVec, hev, ← Matrix.mulVec_mulVec]
  have hB := evolve_Bop_vec E Ω Δ x (Real.pi / Ω) φ
  rw [show (fun m : Path n × Retained n => if m.1 = P0Idx then φ m.2 else 0) =
    (fun m => if m.1 = (⟨0, by omega⟩ : Path n) then φ m.2 else 0) from rfl, hB]
  rw [show (ket (⟨0, by omega⟩ : Path n)) = ket (P0Idx : Path n) from rfl, hPST, ← Matrix.mulVec_smul]
  congr 1
  funext m
  simp only [Pi.smul_apply, smul_eq_mul, ket_apply']
  rw [← phase_eq Ω Δ]
  split_ifs <;> ring

end ScalablePassiveQRAM.Device.STAT

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

lemma vnorm_smul {a : Type} [Fintype a] (c : ℂ) (v : a → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  unfold vnorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma vnorm_prod {a b : Type} [Fintype a] [Fintype b] (v : a → ℂ) (w : b → ℂ) :
    vnorm (fun i : a × b => v i.1 * w i.2) = vnorm v * vnorm w := by
  unfold vnorm
  rw [← Real.sqrt_mul (by positivity), Finset.sum_mul_sum, ← Finset.univ_product_univ,
    Finset.sum_product]
  congr 1
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [norm_mul, mul_pow]

lemma vnorm_comp_equiv {a : Type} [Fintype a] (e : a ≃ a) (v : a → ℂ) :
    vnorm (fun i => v (e i)) = vnorm v := by
  unfold vnorm; congr 1; exact Equiv.sum_comp e (fun i => ‖v i‖^2)

lemma vnorm_comp_equiv' {a b : Type} [Fintype a] [Fintype b] (e : a ≃ b) (v : b → ℂ) :
    vnorm (fun i => v (e i)) = vnorm v := by
  unfold vnorm; congr 1; exact Equiv.sum_comp e (fun i => ‖v i‖^2)

lemma unit_phase (Ω Δ : ℝ) (n : ℕ) : ‖gphase (n := n) Ω Δ‖ = 1 := by
  unfold gphase
  rw [Complex.norm_exp]; simp

lemma vnorm_tensor {R a b : Type} [Fintype R] [Fintype a] [Fintype b] (v : R × a → ℂ) (φ : b → ℂ) :
    vnorm (fun i : R × (a × b) => v (i.1, i.2.1) * φ i.2.2) = vnorm v * vnorm φ := by
  rw [← vnorm_prod]
  exact vnorm_comp_equiv' (Equiv.prodAssoc R a b).symm (fun i : (R × a) × b => v i.1 * φ i.2)

lemma lift_sub_left {R a b : Type} [Fintype a] (M M' : Matrix b a ℂ) (φ : R × a → ℂ) :
    lift M φ - lift M' φ = lift (M - M') φ := by
  funext i; simp only [lift, Pi.sub_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma lift_sub_right {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (φ φ' : R × a → ℂ) :
    lift M (φ - φ') = lift M φ - lift M φ' := by
  funext i; simp only [lift, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma lift_add_right {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (φ φ' : R × a → ℂ) :
    lift M (φ + φ') = lift M φ + lift M φ' := by
  funext i; simp only [lift, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma lift_smul_right {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (c : ℂ) (φ : R × a → ℂ) :
    lift M (c • φ) = c • lift M φ := by
  funext i; simp only [lift, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

lemma lift_sum_right {R a b ι : Type} [Fintype a] (M : Matrix b a ℂ) (s : Finset ι) (φ : ι → R × a → ℂ) :
    lift M (∑ x ∈ s, φ x) = ∑ x ∈ s, lift M (φ x) := by
  funext i; simp only [lift, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma lift_bound {R a b : Type} [Fintype R] [Fintype a] [Fintype b] (M : Matrix b a ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ f, vnorm (M *ᵥ f) ≤ c * vnorm f) (φ : R × a → ℂ) : vnorm (lift M φ) ≤ c * vnorm φ := by
  apply vnorm_le_of_sq _ _ _ hc
  rw [Fintype.sum_prod_type (f := fun i => ‖lift M φ i‖^2), Fintype.sum_prod_type (f := fun i => ‖φ i‖^2),
    Finset.mul_sum]
  apply Finset.sum_le_sum; intro r _
  have h1 := h (fun j => φ (r, j))
  have h2 := pow_le_pow_left₀ (vnorm_nonneg _) h1 2
  rw [mul_pow, vnorm_sq, vnorm_sq] at h2
  exact h2

lemma lift_unitary {R a : Type} [Fintype R] [Fintype a] [DecidableEq a] (U : Op a) (hU : Uᴴ * U = 1)
    (φ : R × a → ℂ) : vnorm (lift U φ) = vnorm φ := by
  apply lift_iso; intro r; rw [hU, Matrix.one_mulVec]

lemma sector_sq {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] (key : α → ι) (d : ι → α → ℂ)
    (hd : ∀ x a, d x a ≠ 0 → key a = x) : vnorm (∑ x, d x) ^ 2 = ∑ x, vnorm (d x) ^ 2 := by
  rw [vnorm_sq]
  simp only [vnorm_sq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_apply, Finset.sum_eq_single (key a), Finset.sum_eq_single (key a)]
  · intro x _ hx
    have : d x a = 0 := by by_contra h; exact hx (hd x a h).symm
    rw [this, norm_zero]; ring
  · simp
  · intro x _ hx
    by_contra h; exact hx (hd x a h).symm
  · simp

lemma spectralNorm_diag01 {a : Type} [Fintype a] [DecidableEq a] (P : a → Prop) [DecidablePred P] :
    spectralNorm (Matrix.diagonal fun u => if P u then (1:ℂ) else 0) ≤ 1 := by
  apply spectralNorm_le_of _ _ zero_le_one
  intro f
  apply vnorm_le_of_sq _ _ _ zero_le_one
  rw [one_pow, one_mul]
  apply Finset.sum_le_sum; intro u _
  rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma spectralNorm_compress {n : ℕ} (A : Op (Recorded n)) : spectralNorm (compress A) ≤ spectralNorm A := by
  apply spectralNorm_le_of _ _ (spectralNorm_nonneg _)
  intro f
  let F : Recorded n → ℂ := fun w => if w.1 = (fun _ => false) ∧ w.2.1 = (fun _ => false) then f w.2.2 else 0
  have hF : vnorm F = vnorm f := by
    unfold vnorm; congr 1
    rw [Fintype.sum_prod_type (f := fun w => ‖F w‖^2), Finset.sum_eq_single (fun _ => false)]
    · rw [Fintype.sum_prod_type (f := fun w : Physical n => ‖F ((fun _ => false), w)‖^2),
        Finset.sum_eq_single (fun _ => false)]
      · simp [F]
      · intro p _ hp; apply Finset.sum_eq_zero; intro u _; simp [F, hp]
      · simp
    · intro x _ hx; apply Finset.sum_eq_zero; intro w _; simp [F, hx]
    · simp
  have hc : compress A *ᵥ f = fun u => (A *ᵥ F) ((fun _ => false), ((fun _ => false), u)) := by
    funext u
    simp only [Matrix.mulVec, dotProduct, compress]
    rw [Fintype.sum_prod_type (f := fun w => A ((fun _ => false), ((fun _ => false), u)) w * F w),
      Finset.sum_eq_single (fun _ => false)]
    · rw [Fintype.sum_prod_type (f := fun w : Physical n =>
          A ((fun _ => false), ((fun _ => false), u)) ((fun _ => false), w) * F ((fun _ => false), w)),
        Finset.sum_eq_single (fun _ => false)]
      · simp [F]
      · intro p _ hp; apply Finset.sum_eq_zero; intro u' _; simp [F, hp]
      · simp
    · intro x _ hx; apply Finset.sum_eq_zero; intro w _; simp [F, hx]
    · simp
  rw [hc, ← hF]
  refine le_trans ?_ (vnorm_mulVec_le A F)
  refine (vnorm_le_of_sq _ _ 1 zero_le_one ?_).trans (le_of_eq (one_mul _))
  rw [one_pow, one_mul]
  have := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.image
    (fun u : Retained n => ((fun _ => false), ((fun _ => false), u)) : Retained n → Recorded n))
    (t := Finset.univ) (f := fun w => ‖(A *ᵥ F) w‖^2) (Finset.subset_univ _) (fun _ _ _ => by positivity)
  rw [Finset.sum_image (fun u _ v _ h => by simpa using h)] at this
  exact this

lemma Kid_sub {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    Kid E Ω Δ - Kidx E Ω Δ x = rootVac n * compress (∑ α ∈ (Gx E x)ᶜ, E.term α) * rootVac n := by
  have h : realizedHamiltonian E Ω Δ - Kx E Ω Δ x = ∑ α ∈ (Gx E x)ᶜ, E.term α := by
    rw [realizedHamiltonian, Kx, ← Finset.sum_compl_add_sum (Gx E x)]; abel
  rw [Kid, Kidx, ← Matrix.sub_mul, ← Matrix.mul_sub, ← h]
  congr 2

theorem kid_bound {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    spectralNorm (Kid E Ω Δ - Kidx E Ω Δ x) ≤ branchWeight E := by
  rw [Kid_sub]
  set S := ∑ α ∈ (Gx E x)ᶜ, E.term α
  have h1 : spectralNorm (rootVac n) ≤ 1 := spectralNorm_diag01 _
  have h2 := spectralNorm_mul_le (rootVac n * compress S) (rootVac n)
  have h3 := spectralNorm_mul_le (rootVac n) (compress S)
  have h4 := spectralNorm_compress S
  have h5 : spectralNorm S ≤ Wx E x :=
    (spectralNorm_sum_le _ _).trans (Finset.sum_le_sum (fun α _ => term_norm_le E α))
  have n2 := spectralNorm_nonneg (compress S)
  have n3 := spectralNorm_nonneg (rootVac n * compress S)
  calc spectralNorm (rootVac n * compress S * rootVac n)
      ≤ spectralNorm (rootVac n * compress S) * spectralNorm (rootVac n) := h2
    _ ≤ spectralNorm (rootVac n * compress S) * 1 := mul_le_mul_of_nonneg_left h1 n3
    _ = spectralNorm (rootVac n * compress S) := mul_one _
    _ ≤ spectralNorm (rootVac n) * spectralNorm (compress S) := h3
    _ ≤ 1 * spectralNorm (compress S) := mul_le_mul_of_nonneg_right h1 n2
    _ = spectralNorm (compress S) := one_mul _
    _ ≤ spectralNorm S := h4
    _ ≤ Wx E x := h5
    _ ≤ branchWeight E := Wx_le E x

def Px {n : ℕ} (x : Address n) : Op (Recorded n) := Matrix.diagonal fun i => if i.1 = x then 1 else 0

lemma Kx_blockdiag {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (i j : Recorded n)
    (h : i.1 ≠ j.1) : Kx E Ω Δ x i j = 0 := by
  simp only [Kx, Matrix.add_apply, Matrix.sum_apply, recordedHamiltonian, if_neg h, zero_add]
  exact Finset.sum_eq_zero (fun α hα => noRec_offdiag E α (noRec_of_Gx E x α hα) i j h)

lemma Khat_Px {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    Khat E Ω Δ * Px x = Px x * Kx E Ω Δ x := by
  ext i j
  simp only [Px, Matrix.mul_diagonal, Matrix.diagonal_mul, Khat]
  by_cases hj : j.1 = x <;> by_cases hi : i.1 = x
  · rw [if_pos (hi.trans hj.symm), hi, if_pos hj, if_pos rfl]; ring
  · rw [if_neg (fun h => hi (h.trans hj)), if_neg hi]; ring
  · rw [if_neg hj, if_pos hi, Kx_blockdiag E Ω Δ x i j (fun h => hj (h.symm.trans hi))]; ring
  · rw [if_neg hj, if_neg hi]; ring

lemma Kx_Py {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x y : Address n) :
    Kx E Ω Δ x * Px y = Px y * Kx E Ω Δ x := by
  ext i j
  simp only [Px, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hj : j.1 = y <;> by_cases hi : i.1 = y
  · rw [if_pos hi, if_pos hj]; ring
  · rw [if_pos hj, if_neg hi, Kx_blockdiag E Ω Δ x i j (fun h => hi (h.trans hj))]; ring
  · rw [if_neg hj, if_pos hi, Kx_blockdiag E Ω Δ x i j (fun h => hj (h.symm.trans hi))]; ring
  · rw [if_neg hj, if_neg hi]; ring

lemma Kx_Px {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    Kx E Ω Δ x * Px x = Px x * Kx E Ω Δ x := Kx_Py E Ω Δ x x

lemma evolve_Kx_block {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (t : ℝ) (i j : Recorded n)
    (h : evolve (Kx E Ω Δ x) t i j ≠ 0) : i.1 = j.1 := by
  have hc := matrix_exp_toolkit.2.2.2.1 _ _ t (Kx_Py E Ω Δ x j.1)
  have := congrFun (congrFun hc i) j
  simp only [Px, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  rw [if_pos trivial, mul_one] at this
  by_contra hne
  rw [if_neg hne, zero_mul] at this
  exact h this

lemma evolve_Khat_vec {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (t : ℝ)
    (f : Recorded n → ℂ) (hf : ∀ i, f i ≠ 0 → i.1 = x) :
    evolve (Khat E Ω Δ) t *ᵥ f = evolve (Kx E Ω Δ x) t *ᵥ f := by
  have hP : Px x *ᵥ f = f := by
    funext i; simp only [Px, Matrix.mulVec_diagonal]
    by_cases hi : i.1 = x
    · simp [hi]
    · have : f i = 0 := by by_contra h; exact hi (hf i h)
      simp [hi, this]
  have h1 := matrix_exp_toolkit.1 _ _ _ t (Khat_Px E Ω Δ x)
  have h2 := matrix_exp_toolkit.2.2.2.1 _ _ t (Kx_Px E Ω Δ x)
  rw [← hP, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, h2]

lemma lift_supp {R a b : Type} [Fintype a] {ι : Type} (M : Matrix b a ℂ) (kin : a → ι) (kout : b → ι)
    (hM : ∀ i j, M i j ≠ 0 → kout i = kin j) (x : ι) (ψ : R × a → ℂ)
    (hψ : ∀ r j, ψ (r, j) ≠ 0 → kin j = x) : ∀ r i, lift M ψ (r, i) ≠ 0 → kout i = x := by
  intro r i h
  by_contra hne
  apply h
  apply Finset.sum_eq_zero; intro j _
  by_cases h1 : M i j = 0
  · rw [h1, zero_mul]
  · by_cases h2 : ψ (r, j) = 0
    · rw [h2, mul_zero]
    · exact absurd ((hM i j h1).trans (hψ r j h2)) hne

lemma recEnc_key {n : ℕ} (i : Recorded n) (j : Logical n × Retained n) (h : recordEncoding n i j ≠ 0) :
    i.1 = j.1.1 := by
  simp only [recordEncoding] at h
  by_contra hne; exact h (if_neg (fun hh => hne hh.1))

lemma auxLift_key {n : ℕ} (A : Op (AuxBasis n)) (i j : Logical n × Retained n) (h : auxLift A i j ≠ 0) :
    i.1.1 = j.1.1 := by
  simp only [auxLift] at h
  by_contra hne; exact h (if_neg (fun hh => hne (by rw [hh.1])))

lemma N_supp {n : ℕ} {R : Type} (S : Finset (Auxiliary n)) (c : AuxBasis n) (x : Address n)
    (ψ : R × (Logical n × Retained n) → ℂ) (hψ : ∀ r j, ψ (r, j) ≠ 0 → j.1.1 = x) :
    ∀ r i, lift (recordEncoding n * auxLift (setOp S c)) ψ (r, i) ≠ 0 → i.1 = x := by
  rw [lift_mul]
  apply lift_supp _ (fun j : Logical n × Retained n => j.1.1) (fun i : Recorded n => i.1) recEnc_key
  exact lift_supp _ (fun j : Logical n × Retained n => j.1.1) (fun j : Logical n × Retained n => j.1.1)
    (auxLift_key _) x ψ hψ

lemma lift_eq_of_vec {R a : Type} [Fintype a] (M M' : Op a) (ψ : R × a → ℂ)
    (h : ∀ r, M *ᵥ (fun j => ψ (r, j)) = M' *ᵥ (fun j => ψ (r, j))) : lift M ψ = lift M' ψ := by
  funext ⟨r, i⟩
  exact congrFun (h r) i

theorem iso_MA {n : ℕ} (A : Op (Recorded n)) (hA : A.IsHermitian) (t : ℝ) {R : Type} [Fintype R] [DecidableEq R]
    (φ : R × (Logical n × Retained n) → ℂ)
    (hφ : ∀ i, φ i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false) :
    vnorm (lift (evolve A t * recordEncoding n * P0 n) φ) = vnorm φ := by
  apply lift_iso
  intro r
  have hU := evolve_unitary _ hA t
  have hMM : (evolve A t * recordEncoding n * P0 n)ᴴ * (evolve A t * recordEncoding n * P0 n) =
      (P0 n)ᴴ * P0 n := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (evolve A t)ᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc (recordEncoding n)ᴴ, recordEncoding_iso, Matrix.one_mul]
  rw [hMM, ← Matrix.mulVec_mulVec, P0, auxLift_conjT]
  funext ⟨l, a, d⟩
  rw [auxLift_mulVec]
  have : (fun x => (auxLift (setOp (rootCarrier n 0) (startCarrier n)) *ᵥ fun j => φ (r, j)) (l, x, d)) =
      setOp (rootCarrier n 0) (startCarrier n) *ᵥ (fun x => φ (r, (l, (x, d)))) := by
    funext x; rw [auxLift_mulVec]
  rw [this]
  convert congrFun (setOp_adj (rootCarrier n 0) (startCarrier n) (fun x => φ (r, (l, (x, d)))) (fun u hu => hφ _ hu)) a using 3

lemma decomp_in {n : ℕ} {R : Type} (x : Address n) (v : R × Logical n → ℂ) (hv : ∀ r l, v (r, l) ≠ 0 → l.1 = x)
    (r : R) (φ : Retained n → ℂ) :
    (fun j : Logical n × Retained n => v (r, j.1) * φ j.2) =
      ∑ b : Bool, v (r, (x, b)) • (fun j : Logical n × Retained n => if j.1 = (x, b) then φ j.2 else 0) := by
  funext ⟨⟨y, b0⟩, ret⟩
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = x
  · subst hy
    rw [Finset.sum_eq_single b0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · have : v (r, (y, b0)) = 0 := by by_contra h; exact hy (hv r _ h)
    rw [this, zero_mul]
    symm; apply Finset.sum_eq_zero; intro b _
    simp [hy]

lemma decomp_out {n : ℕ} {R : Type} (x : Address n) (D : Database n) (v : R × Logical n → ℂ)
    (hv : ∀ r l, v (r, l) ≠ 0 → l.1 = x) (r : R) (ψ : Retained n → ℂ) :
    (fun j : Logical n × Retained n => v (r, sigmaD D j.1) * ψ j.2) =
      ∑ b : Bool, v (r, (x, b)) •
        (fun j : Logical n × Retained n => if j.1 = (x, xor b (D x)) then ψ j.2 else 0) := by
  funext ⟨⟨y, b0⟩, ret⟩
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, sigmaD]
  by_cases hy : y = x
  · subst hy
    rw [Finset.sum_eq_single (xor b0 (D y))]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h
      apply hb
      have h2 : b0 = xor b (D y) := by simpa using h
      rw [h2]; cases b <;> cases D y <;> rfl
    · simp
  · have : v (r, (y, xor b0 (D y))) = 0 := by by_contra h; exact hy (hv r _ h)
    rw [this, zero_mul]
    symm; apply Finset.sum_eq_zero; intro b _
    simp [hy]

theorem exactL {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (hΩ : 0 < Ω) (x : Address n)
    (D : Database n) {R : Type} (v : R × Logical n → ℂ) (hv : ∀ r l, v (r, l) ≠ 0 → l.1 = x)
    (φ : Retained n → ℂ) (hφ : ∀ r, φ r ≠ 0 → Good x D r) :
    lift (evolve (Kx E Ω Δ x) (Real.pi / Ω) * recordEncoding n * P0 n)
        (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * φ i.2.2) =
      gphase (n := n) Ω Δ • lift (Gop n) (fun i : R × (Logical n × Retained n) =>
        v (i.1, sigmaD D i.2.1) * (evolve (Kidx E Ω Δ x) (Real.pi / Ω) *ᵥ φ) i.2.2) := by
  funext ⟨r, i⟩
  have e1 : lift (evolve (Kx E Ω Δ x) (Real.pi / Ω) * recordEncoding n * P0 n)
      (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * φ i.2.2) (r, i) =
      ((evolve (Kx E Ω Δ x) (Real.pi / Ω) * recordEncoding n * P0 n) *ᵥ
        (fun j : Logical n × Retained n => v (r, j.1) * φ j.2)) i := rfl
  have e2 : (gphase (n := n) Ω Δ • lift (Gop n) (fun i : R × (Logical n × Retained n) =>
        v (i.1, sigmaD D i.2.1) * (evolve (Kidx E Ω Δ x) (Real.pi / Ω) *ᵥ φ) i.2.2)) (r, i) =
      (gphase (n := n) Ω Δ • (Gop n *ᵥ (fun j : Logical n × Retained n =>
        v (r, sigmaD D j.1) * (evolve (Kidx E Ω Δ x) (Real.pi / Ω) *ᵥ φ) j.2))) i := rfl
  rw [e1, e2, decomp_in x v hv r φ, decomp_out x D v hv r, Matrix.mulVec_sum, Matrix.mulVec_sum,
    Finset.smul_sum]
  apply congrFun
  apply Finset.sum_congr rfl; intro b _
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, exact0 hn E Ω Δ hΩ x D b φ hφ, smul_comm]

lemma evolve_add {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (s t : ℝ) :
    evolve A (s + t) = evolve A s * evolve A t := by
  unfold evolve
  rw [← Matrix.exp_add_of_commute]
  · congr 1; rw [← add_smul]; congr 1; push_cast; ring
  · exact ((Commute.refl A).smul_left _).smul_right _

lemma vnorm_clean {n : ℕ} (D : Database n) : vnorm (cleanVec D) = 1 := by
  unfold vnorm cleanVec ket
  rw [Finset.sum_eq_single ((fun _ => false), D)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma clean_good {n : ℕ} (x : Address n) (D : Database n) : ∀ r, cleanVec D r ≠ 0 → Good x D r := by
  intro r hr
  have : r = ((fun _ => false), D) := by
    by_contra h; apply hr; simp only [cleanVec, ket_apply', if_neg h]
  subst this
  exact ⟨fun _ _ => rfl, rfl⟩

def sigmaEquiv {n : ℕ} (D : Database n) : Logical n ≃ Logical n :=
  Function.Involutive.toPerm (sigmaD D) (by
    intro l; obtain ⟨a, b⟩ := l; simp only [sigmaD]; congr 1; cases b <;> cases D a <;> rfl)

lemma vnorm_sigma {n : ℕ} {R : Type} [Fintype R] (D : Database n) (w : R × Logical n → ℂ) :
    vnorm (fun j : R × Logical n => w (j.1, sigmaD D j.2)) = vnorm w :=
  vnorm_comp_equiv (Equiv.prodCongr (Equiv.refl R) (sigmaEquiv D)) w

lemma rootvac_sub {n : ℕ} (f g : Retained n → ℂ) (hf : ∀ u, f u ≠ 0 → ∀ q ∈ rootSet n, u.1 q = false)
    (hg : ∀ u, g u ≠ 0 → ∀ q ∈ rootSet n, u.1 q = false) :
    ∀ u, (f - g) u ≠ 0 → ∀ q ∈ rootSet n, u.1 q = false := by
  intro u hu
  by_cases h : f u = 0
  · apply hg; intro h'; apply hu; simp [h, h']
  · exact hf u h

lemma xi_diff {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n) (t : ℝ) (ht : 0 ≤ t) :
    vnorm (evolve (Kid E Ω Δ) t *ᵥ cleanVec D - evolve (Kidx E Ω Δ x) t *ᵥ cleanVec D) ≤
      t * branchWeight E := by
  refine (duhamel_vec _ _ (herm_Kid E Ω Δ) (herm_Kidx E Ω Δ x) t _).trans ?_
  rw [vnorm_clean, mul_one, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (kid_bound E Ω Δ x) ht

theorem vector_bound {n : ℕ} (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω) (E : StaticErrors n)
    (D : Database n) (k : ℕ) {R : Type} [Fintype R] [DecidableEq R] (v : R × Logical n → ℂ) :
    vnorm (lift (Mop E Ω Δ) (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2) -
      gphase (n := n) Ω Δ • lift (Gop n) (fun i : R × (Logical n × Retained n) =>
        v (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2)) ≤
      (2*k+2) * (Real.pi / Ω) * branchWeight E * vnorm v := by
  have hτ : 0 < Real.pi / Ω := div_pos Real.pi_pos hΩ
  have hW : 0 ≤ branchWeight E := branchWeight_nonneg E
  set τ := Real.pi / Ω with hτdef
  set W := branchWeight E with hWdef
  set g := gphase (n := n) Ω Δ with hgdef
  set N := recordEncoding n * P0 n with hNdef
  let vx : Address n → R × Logical n → ℂ := fun x i => if i.2.1 = x then v i else 0
  let ψx : Address n → R × (Logical n × Retained n) → ℂ :=
    fun x i => vx x (i.1, i.2.1) * Xi E Ω Δ D k i.2.2
  let ζx : Address n → R × (Logical n × Retained n) → ℂ :=
    fun x i => vx x (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2
  have hvx_supp : ∀ x r l, vx x (r, l) ≠ 0 → l.1 = x := by
    intro x r l h; by_contra hne; exact h (by simp [vx, hne])
  have hvsum : v = ∑ x, vx x := by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single i.2.1]
    · simp [vx]
    · intro x _ hx; simp [vx, Ne.symm hx]
    · simp
  have hψsum : (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2) = ∑ x, ψx x := by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single i.2.1.1]
    · simp [ψx, vx]
    · intro x _ hx; simp [ψx, vx, Ne.symm hx]
    · simp
  have hζsum : (fun i : R × (Logical n × Retained n) => v (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2) =
      ∑ x, ζx x := by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single i.2.1.1]
    · simp [ζx, vx, sigmaD]
    · intro x _ hx; simp [ζx, vx, sigmaD, Ne.symm hx]
    · simp
  set χ := lift N (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2) with hχdef
  let dx : Address n → R × Recorded n → ℂ :=
    fun x => lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) - g • lift (Gop n) (ζx x)
  have hMop : Mop E Ω Δ = evolve (realizedHamiltonian E Ω Δ) τ * N := by
    rw [Mop, Matrix.mul_assoc]
  have hsplit : lift (Mop E Ω Δ) (fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2) -
      g • lift (Gop n) (fun i : R × (Logical n × Retained n) => v (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2) =
      (lift (evolve (realizedHamiltonian E Ω Δ) τ) χ - lift (evolve (Khat E Ω Δ) τ) χ) + ∑ x, dx x := by
    have h2 : lift (evolve (Khat E Ω Δ) τ) χ = ∑ x, lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) := by
      rw [hχdef, hψsum, lift_sum_right, lift_sum_right]
    have h3 : g • lift (Gop n) (fun i : R × (Logical n × Retained n) =>
        v (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2) = ∑ x, g • lift (Gop n) (ζx x) := by
      rw [hζsum, lift_sum_right, Finset.smul_sum]
    rw [hMop, lift_mul, h3]
    simp only [dx]
    rw [Finset.sum_sub_distrib, ← h2]
    abel

  have hψroot : ∀ i : R × (Logical n × Retained n), v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2 ≠ 0 →
      ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false := by
    intro i hi q hq
    exact (Xi_props E Ω Δ D k).2 i.2.2 (right_ne_zero_of_mul hi) q (Finset.mem_union_left _ hq)
  have hχ : vnorm χ = vnorm v := by
    have e1 : vnorm (lift (evolve (realizedHamiltonian E Ω Δ) τ) χ) = vnorm χ :=
      lift_unitary _ (evolve_unitary _ (herm_realized E Ω Δ) τ) χ
    rw [← e1, hχdef, ← lift_mul, ← hMop, iso_M E Ω Δ _ hψroot, vnorm_tensor, (Xi_props E Ω Δ D k).1, mul_one]
  have hfirst : vnorm (lift (evolve (realizedHamiltonian E Ω Δ) τ) χ - lift (evolve (Khat E Ω Δ) τ) χ) ≤
      τ * W * vnorm v := by
    rw [lift_sub_left, ← hχ]
    apply lift_bound _ _ (mul_nonneg hτ.le hW)
    intro f
    rw [Matrix.sub_mulVec]
    refine (duhamel_vec _ _ (herm_realized E Ω Δ) (herm_Khat E Ω Δ) τ f).trans ?_
    rw [abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (khat_bound E Ω Δ) hτ.le) (vnorm_nonneg f)

  have hdx : ∀ x, vnorm (dx x) ≤ ((2*k+1) * τ * W) * vnorm (vx x) := by
    intro x
    set φk := evolve (Kidx E Ω Δ x) (k * τ) *ᵥ cleanVec D with hφkdef
    have hφk : ∀ r, φk r ≠ 0 → Good x D r := good_inv hn E Ω Δ x D _ _ (clean_good x D)
    set φk1 := evolve (Kidx E Ω Δ x) τ *ᵥ φk with hφk1def
    have hφk1 : φk1 = evolve (Kidx E Ω Δ x) (((k+1 : ℕ) : ℝ) * τ) *ᵥ cleanVec D := by
      rw [hφk1def, hφkdef, Matrix.mulVec_mulVec, ← evolve_add]; congr 2; push_cast; ring
    have hφk1g : ∀ r, φk1 r ≠ 0 → Good x D r := good_inv hn E Ω Δ x D _ _ hφk
    have hsuppN : ∀ r i, lift N (ψx x) (r, i) ≠ 0 → i.1 = x :=
      N_supp _ _ x (ψx x) (fun r j h => hvx_supp x r j.1 (left_ne_zero_of_mul h))
    have hblock : lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) = lift (evolve (Kx E Ω Δ x) τ * N) (ψx x) := by
      rw [lift_mul (evolve (Kx E Ω Δ x) τ) N (ψx x)]; apply lift_eq_of_vec; intro r; apply evolve_Khat_vec; intro i hi; exact hsuppN r i hi
    set A2 : R × (Logical n × Retained n) → ℂ :=
      fun i => vx x (i.1, i.2.1) * (Xi E Ω Δ D k - φk) i.2.2 with hA2def
    set B2 : R × (Logical n × Retained n) → ℂ :=
      fun i => vx x (i.1, sigmaD D i.2.1) * (Xi E Ω Δ D (k+1) - φk1) i.2.2 with hB2def
    have hA : ψx x = (fun i => vx x (i.1, i.2.1) * φk i.2.2) + A2 := by
      funext i; simp only [ψx, A2, Pi.add_apply, Pi.sub_apply]; ring
    have hB : ζx x = (fun i => vx x (i.1, sigmaD D i.2.1) * φk1 i.2.2) + B2 := by
      funext i; simp only [ζx, B2, Pi.add_apply, Pi.sub_apply]; ring
    have hex := exactL hn E Ω Δ hΩ x D (vx x) (hvx_supp x) φk hφk
    have hdx_eq : dx x = lift (evolve (Kx E Ω Δ x) τ * recordEncoding n * P0 n) A2 - g • lift (Gop n) B2 := by
      simp only [dx]
      rw [hblock, hA, hB, lift_add_right, lift_add_right, smul_add, hNdef, ← Matrix.mul_assoc, hex]
      abel
    have hXr := (Xi_props E Ω Δ D k).2
    have hXr' := (Xi_props E Ω Δ D (k+1)).2
    have hA2r : ∀ i, A2 i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false := by
      intro i hi q hq
      exact rootvac_sub _ _ hXr (fun u hu => good_rootSet hn x D u (hφk u hu)) i.2.2
        (right_ne_zero_of_mul hi) q (Finset.mem_union_left _ hq)
    have hB2r : ∀ i, B2 i ≠ 0 → ∀ q ∈ rootSet n, i.2.2.1 q = false := by
      intro i hi q hq
      exact rootvac_sub _ _ hXr' (fun u hu => good_rootSet hn x D u (hφk1g u hu)) i.2.2
        (right_ne_zero_of_mul hi) q hq
    have hnA : vnorm A2 ≤ vnorm (vx x) * (k * τ * W) := by
      have e := vnorm_tensor (vx x) (Xi E Ω Δ D k - φk)
      rw [hA2def, e]
      apply mul_le_mul_of_nonneg_left _ (vnorm_nonneg _)
      have := xi_diff E Ω Δ x D (k * τ) (by positivity)
      have e2 : Xi E Ω Δ D k - φk = evolve (Kid E Ω Δ) (k * τ) *ᵥ cleanVec D -
          evolve (Kidx E Ω Δ x) (k * τ) *ᵥ cleanVec D := rfl
      rw [e2]; exact this
    have hnB : vnorm B2 ≤ vnorm (vx x) * ((k+1) * τ * W) := by
      have e := vnorm_tensor (fun j : R × Logical n => vx x (j.1, sigmaD D j.2)) (Xi E Ω Δ D (k+1) - φk1)
      beta_reduce at e
      rw [hB2def, e, vnorm_sigma]
      apply mul_le_mul_of_nonneg_left _ (vnorm_nonneg _)
      have := xi_diff E Ω Δ x D (((k+1 : ℕ) : ℝ) * τ) (by positivity)
      have e2 : Xi E Ω Δ D (k+1) - φk1 = evolve (Kid E Ω Δ) (((k+1 : ℕ) : ℝ) * τ) *ᵥ cleanVec D -
          evolve (Kidx E Ω Δ x) (((k+1 : ℕ) : ℝ) * τ) *ᵥ cleanVec D := by rw [hφk1]; rfl
      rw [e2]
      refine this.trans (le_of_eq ?_)
      rw [hWdef]; push_cast; ring
    rw [hdx_eq]
    calc vnorm (lift (evolve (Kx E Ω Δ x) τ * recordEncoding n * P0 n) A2 - g • lift (Gop n) B2)
        ≤ vnorm (lift (evolve (Kx E Ω Δ x) τ * recordEncoding n * P0 n) A2) + vnorm (g • lift (Gop n) B2) :=
          vnorm_sub_le _ _
      _ = vnorm A2 + vnorm B2 := by
          rw [iso_MA _ (herm_Kx E Ω Δ x) τ A2 hA2r, vnorm_smul, unit_phase, one_mul, iso_G n B2 hB2r]
      _ ≤ vnorm (vx x) * (k * τ * W) + vnorm (vx x) * ((k+1) * τ * W) := add_le_add hnA hnB
      _ = ((2*k+1) * τ * W) * vnorm (vx x) := by ring

  have hdx_supp : ∀ x (i : R × Recorded n), dx x i ≠ 0 → i.2.1 = x := by
    intro x ⟨r, i⟩ h
    simp only [dx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    by_cases h1 : lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) (r, i) = 0
    · rw [h1, zero_sub, neg_ne_zero] at h
      have h2 := right_ne_zero_of_mul h
      exact N_supp (rootSet n) (endCarrier n) x (ζx x)
        (fun r j hj => by
          have := hvx_supp x r _ (left_ne_zero_of_mul hj)
          simpa [sigmaD] using this) r i h2
    · have hsuppN : ∀ r i, lift N (ψx x) (r, i) ≠ 0 → i.1 = x :=
        N_supp _ _ x (ψx x) (fun r j h => hvx_supp x r j.1 (left_ne_zero_of_mul h))
      have hblock : lift (evolve (Khat E Ω Δ) τ) (lift N (ψx x)) =
          lift (evolve (Kx E Ω Δ x) τ) (lift N (ψx x)) := by
        apply lift_eq_of_vec; intro r; apply evolve_Khat_vec; intro i hi; exact hsuppN r i hi
      rw [hblock] at h1
      exact lift_supp _ (fun i : Recorded n => i.1) (fun i : Recorded n => i.1)
        (evolve_Kx_block E Ω Δ x τ) x _ hsuppN r i h1
  have hsec1 := sector_sq (fun i : R × Recorded n => i.2.1) dx hdx_supp
  have hsec2 : vnorm v ^ 2 = ∑ x, vnorm (vx x) ^ 2 := by
    conv_lhs => rw [hvsum]
    exact sector_sq (fun i : R × Logical n => i.2.1) vx (fun x i h => hvx_supp x i.1 i.2 h)
  have hc : 0 ≤ (2*(k:ℝ)+1) * τ * W := by positivity
  have hsum : vnorm (∑ x, dx x) ≤ ((2*k+1) * τ * W) * vnorm v := by
    rw [← pow_le_pow_iff_left₀ (vnorm_nonneg _) (mul_nonneg hc (vnorm_nonneg _)) two_ne_zero, hsec1,
      mul_pow, hsec2, Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (vnorm_nonneg _) (hdx x) 2
  rw [hsplit]
  calc vnorm ((lift (evolve (realizedHamiltonian E Ω Δ) τ) χ - lift (evolve (Khat E Ω Δ) τ) χ) + ∑ x, dx x)
      ≤ vnorm (lift (evolve (realizedHamiltonian E Ω Δ) τ) χ - lift (evolve (Khat E Ω Δ) τ) χ) +
          vnorm (∑ x, dx x) := vnorm_add_le _ _
    _ ≤ τ * W * vnorm v + ((2*k+1) * τ * W) * vnorm v := add_le_add hfirst hsum
    _ = (2*k+2) * τ * W * vnorm v := by ring

end ScalablePassiveQRAM.Device.STAT

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

lemma outer_smul_unit {a : Type} (c : ℂ) (hc : ‖c‖ = 1) (v : a → ℂ) :
    Matrix.vecMulVec (c • v) (star (c • v)) = Matrix.vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul']
  have : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  calc c * v i * (star c * star (v j)) = (c * star c) * (v i * star (v j)) := by ring
    _ = _ := by rw [this, one_mul]

lemma sum_eps (m : ℕ) (c : ℝ) :
    ∑ k ∈ Finset.range m, 4*((k:ℝ)+1)*c = 2*m*(m+1)*c := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma apply_add {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (N : WildeQIT.QChannel a b) (X Y : Op a) : N.apply (X + Y) = N.apply X + N.apply Y := by
  simp only [WildeQIT.QChannel.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma extend_add {a b r : Type} (Φ : Map a b) (hΦ : ∀ X Y, Φ (X + Y) = Φ X + Φ Y)
    (X Y : Op (r × a)) : extend Φ (X + Y) = extend Φ X + extend Φ Y := by
  ext u v
  simp only [extend, Matrix.add_apply]
  have := hΦ (fun i j => X (u.1, i) (v.1, j)) (fun i j => Y (u.1, i) (v.1, j))
  exact congrFun (congrFun this u.2) v.2

theorem per_query {n : ℕ} (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω) (E : StaticErrors n)
    (D : Database n) (k : ℕ) (R : Type) [Fintype R] [DecidableEq R] (η : Op (R × Logical n))
    (hη : WildeQIT.IsDensityOperator η) :
    WildeQIT.traceNorm (extend (staticQuery E Ω Δ) (Matrix.of fun (i j : R × (Logical n × Retained n)) =>
          η (i.1, i.2.1) (j.1, j.2.1) * outer (Xi E Ω Δ D k) (Xi E Ω Δ D k) i.2.2 j.2.2) -
        Matrix.of fun (i j : R × (Logical n × Retained n)) =>
          extend (idealQuery n D) η (i.1, i.2.1) (j.1, j.2.1) *
            outer (Xi E Ω Δ D (k+1)) (Xi E Ω Δ D (k+1)) i.2.2 j.2.2) ≤
      4*((k:ℝ)+1)*((Real.pi/Ω)*branchWeight E) := by
  obtain ⟨tn_tri, tn_smul, tn_nonneg, -, -, tn_ext, -, tn_pure, -⟩ := trace_norm_toolkit
  obtain ⟨N, hN⟩ := query_channel E Ω Δ
  obtain ⟨NC, hNC⟩ := ch_channel n
  have hQadd : ∀ X Y : Op (R × (Logical n × Retained n)), extend (staticQuery E Ω Δ) (X + Y) =
      extend (staticQuery E Ω Δ) X + extend (staticQuery E Ω Δ) Y :=
    extend_add _ (fun X Y => by rw [hN, hN, hN, apply_add])
  have hCadd : ∀ X Y : Op (R × Recorded n), extend (Ch n) (X + Y) = extend (Ch n) X + extend (Ch n) Y :=
    extend_add _ (fun X Y => by rw [hNC, hNC, hNC, apply_add])
  apply pure_reduction _ _ _ _ η hη
  · intro X Y
    rw [show (Matrix.of fun (i j : R × (Logical n × Retained n)) =>
          (X + Y) (i.1, i.2.1) (j.1, j.2.1) * outer (Xi E Ω Δ D k) (Xi E Ω Δ D k) i.2.2 j.2.2) =
        (Matrix.of fun (i j : R × (Logical n × Retained n)) =>
          X (i.1, i.2.1) (j.1, j.2.1) * outer (Xi E Ω Δ D k) (Xi E Ω Δ D k) i.2.2 j.2.2) +
        (Matrix.of fun (i j : R × (Logical n × Retained n)) =>
          Y (i.1, i.2.1) (j.1, j.2.1) * outer (Xi E Ω Δ D k) (Xi E Ω Δ D k) i.2.2 j.2.2) by
        ext i j; simp [add_mul], hQadd]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, extend, idealQuery]
    ring
  · intro v
    obtain ⟨hX1, hXr⟩ := Xi_props E Ω Δ D k
    obtain ⟨hX1', hXr'⟩ := Xi_props E Ω Δ D (k+1)
    set φ : R × (Logical n × Retained n) → ℂ := fun i => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2
    set ζ : R × (Logical n × Retained n) → ℂ := fun i => v (i.1, sigmaD D i.2.1) * Xi E Ω Δ D (k+1) i.2.2
    have hφr : ∀ i, φ i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false := by
      intro i hi q hq
      exact hXr i.2.2 (right_ne_zero_of_mul hi) q (Finset.mem_union_left _ hq)
    have hζr : ∀ i, ζ i ≠ 0 → ∀ q ∈ rootSet n, i.2.2.1 q = false := by
      intro i hi q hq
      exact hXr' i.2.2 (right_ne_zero_of_mul hi) q hq
    have e1 : (Matrix.of fun (i j : R × (Logical n × Retained n)) =>
          Matrix.vecMulVec v (star v) (i.1, i.2.1) (j.1, j.2.1) *
            outer (Xi E Ω Δ D k) (Xi E Ω Δ D k) i.2.2 j.2.2) = Matrix.vecMulVec φ (star φ) := by
      ext i j; simp only [Matrix.of_apply, Matrix.vecMulVec_apply, outer, Pi.star_apply, φ, star_mul']; ring
    have e2 : (Matrix.of fun (i j : R × (Logical n × Retained n)) =>
          extend (idealQuery n D) (Matrix.vecMulVec v (star v)) (i.1, i.2.1) (j.1, j.2.1) *
            outer (Xi E Ω Δ D (k+1)) (Xi E Ω Δ D (k+1)) i.2.2 j.2.2) = Matrix.vecMulVec ζ (star ζ) := by
      ext i j; simp only [Matrix.of_apply, Matrix.vecMulVec_apply, outer, Pi.star_apply, ζ, star_mul',
        extend, idealQuery, sigmaD]; ring
    rw [e1, e2, query_factor E Ω Δ φ hφr, ← decode_factor n ζ hζr]
    set χ := lift (Mop E Ω Δ) φ
    set χ' := gphase (n := n) Ω Δ • lift (Gop n) ζ
    rw [← outer_smul_unit (gphase (n := n) Ω Δ) (unit_phase Ω Δ n) (lift (Gop n) ζ)]
    have hsub : extend (Ch n) (Matrix.vecMulVec χ (star χ)) - extend (Ch n) (Matrix.vecMulVec χ' (star χ')) =
        extend (Ch n) (Matrix.vecMulVec χ (star χ) - Matrix.vecMulVec χ' (star χ')) := by
      have := hCadd (Matrix.vecMulVec χ (star χ) - Matrix.vecMulVec χ' (star χ'))
        (Matrix.vecMulVec χ' (star χ'))
      rw [sub_add_cancel] at this
      rw [this]; abel
    rw [hsub]
    have hnφ : vnorm φ = vnorm v := by
      rw [show φ = fun i : R × (Logical n × Retained n) => v (i.1, i.2.1) * Xi E Ω Δ D k i.2.2 from rfl]
      have := vnorm_prod v (Xi E Ω Δ D k)
      rw [hX1, mul_one] at this
      rw [← this]
      unfold vnorm; congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro r _; rw [Fintype.sum_prod_type]
    have hnζ : vnorm ζ = vnorm v := by
      have := vnorm_prod (fun i : R × Logical n => v (i.1, sigmaD D i.2)) (Xi E Ω Δ D (k+1))
      rw [hX1', mul_one] at this
      have h2 : vnorm (fun i : R × Logical n => v (i.1, sigmaD D i.2)) = vnorm v := by
        let e : R × Logical n ≃ R × Logical n :=
          { toFun := fun i => (i.1, sigmaD D i.2), invFun := fun i => (i.1, sigmaD D i.2),
            left_inv := fun i => by simp [sigmaD], right_inv := fun i => by simp [sigmaD] }
        exact vnorm_comp_equiv e v
      rw [← h2, ← this]
      unfold vnorm; congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro r _; rw [Fintype.sum_prod_type]
    have hχ : vnorm χ = vnorm v := by rw [iso_M E Ω Δ φ hφr, hnφ]
    have hχ' : vnorm χ' = vnorm v := by
      rw [vnorm_smul, unit_phase, one_mul, iso_G n ζ hζr, hnζ]
    have hd := vector_bound hn Ω Δ hΩ E D k v
    calc WildeQIT.traceNorm (extend (Ch n) (Matrix.vecMulVec χ (star χ) - Matrix.vecMulVec χ' (star χ')))
        ≤ WildeQIT.traceNorm (Matrix.vecMulVec χ (star χ) - Matrix.vecMulVec χ' (star χ')) := by
          have := (tn_ext NC (Matrix.vecMulVec χ (star χ) - Matrix.vecMulVec χ' (star χ'))).1
          convert this using 2
          ext u w; exact congrFun (congrFun (hNC _) u.2) w.2
      _ ≤ (vnorm χ + vnorm χ') * vnorm (χ - χ') := tn_pure χ χ'
      _ ≤ (vnorm v + vnorm v) * ((2*k+2) * (Real.pi / Ω) * branchWeight E * vnorm v) := by
          rw [hχ, hχ']; gcongr
          · exact add_nonneg (vnorm_nonneg _) (vnorm_nonneg _)
      _ = 4*((k:ℝ)+1)*((Real.pi/Ω)*branchWeight E) * (vnorm v)^2 := by ring

end ScalablePassiveQRAM.Device.STAT

section
local instance statSol2Decidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance statSol2DecidableEq (a : Type) : DecidableEq a := Classical.decEq a
open ScalablePassiveQRAM.Device ScalablePassiveQRAM.Device.STAT

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω)
    (E : StaticErrors n) (D : Database n) (m w : ℕ) (hm : 1 ≤ m) (A : Algorithm n w m) :
    staticError A E Ω Δ D ≤ min 2 (2*m*(m+1)*(Real.pi/Ω)*branchWeight E) := by
  have hξ0 : outer (Xi E Ω Δ D 0) (Xi E Ω Δ D 0) = cleanRetained n D := by
    unfold Xi cleanRetained cleanVec
    simp [evolve]
  have hdens : ∀ k, WildeQIT.IsDensityOperator (outer (Xi E Ω Δ D k) (Xi E Ω Δ D k)) := by
    intro k
    obtain ⟨h1, -⟩ := Xi_props E Ω Δ D k
    refine ⟨?_, ?_⟩
    · have := Matrix.posSemidef_vecMulVec_self_star (Xi E Ω Δ D k)
      convert this using 1
      ext i j; simp [outer, Matrix.vecMulVec_apply]
    · unfold vnorm at h1
      have h2 : ∑ i, ‖Xi E Ω Δ D k i‖^2 = 1 := by
        have h0 : 0 ≤ ∑ i, ‖Xi E Ω Δ D k i‖^2 := by positivity
        have := Real.sq_sqrt h0
        rw [h1] at this; linarith
      simp only [Matrix.trace, Matrix.diag, outer]
      have h3 : ∀ i, Xi E Ω Δ D k i * star (Xi E Ω Δ D k i) = ((‖Xi E Ω Δ D k i‖^2 : ℝ) : ℂ) := by
        intro i; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [h3]
      rw [← Complex.ofReal_sum, h2, Complex.ofReal_one]
  have H := (algorithm_hybrid A D (staticQuery E Ω Δ) (query_channel E Ω Δ)
    (fun k => outer (Xi E Ω Δ D k) (Xi E Ω Δ D k)) (fun k _ => hdens k)
    (fun k => 4*((k:ℝ)+1)*((Real.pi/Ω)*branchWeight E))
    (fun k _ R _ _ η hη => per_query hn Ω Δ hΩ E D k R η hη)).2
  rw [sum_eps] at H
  simp only [hξ0] at H
  unfold staticError staticAlgorithm
  convert H using 2
  ring
end
