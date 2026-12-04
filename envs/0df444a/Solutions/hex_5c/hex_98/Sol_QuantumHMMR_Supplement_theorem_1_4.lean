-- Prove2me | solution 1 for QuantumHMMR.Supplement.theorem_1_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T14:20:24.950686+00:00
-- url     : https://prove2.me/submissions/b963dbdf-35c9-4fb9-a970-c90906073c1f

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_12.hex_8b.Def_QuantumHMMR_AdaptiveAlg
import Definitions.hex_0d.hex_e8.Def_QuantumHMMR_IsAcceptanceMatrix
import Theorems.hex_91.hex_d1.Thm_QuantumHMMR_Supplement_t14_decoder_circuit
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_72.hex_d8.Def_QAlgorithms_Papers_Independent_Extend50_P45
import Definitions.hex_e3.hex_a1.Def_QAlgorithms_Defs_Fourier
import Definitions.hex_b4.hex_13.Def_ConstDepthUnitary_CleanlyImplements
import Definitions.hex_9a.hex_16.Def_QuantumHMMR_advantage
import Definitions.hex_21.hex_10.Def_QuantumHMMR_CopyTest
import Definitions.hex_7c.hex_3f.Def_QuantumHMMR_IsUniformFamily
import Theorems.hex_fd.hex_be.Thm_QuantumHMMR_lemma_4_1
import Theorems.hex_a5.hex_4f.Thm_ConstGapCircuits_main_spectral_gaps
universe u

section
noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexOrder ComplexConjugate

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

namespace QuantumHMMR.Dev.L41

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def nsq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

omit [DecidableEq ι] in
lemma star_dot_self (v : ι → ℂ) : star v ⬝ᵥ v = (nsq v : ℂ) := by
  simp only [dotProduct, nsq, Complex.ofReal_sum, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj']; push_cast; rfl

omit [DecidableEq ι] in
lemma qf_ctm {κ : Type*} [Fintype κ] (S : Matrix κ ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ ((Sᴴ * S) *ᵥ y) = star (S *ᵥ x) ⬝ᵥ (S *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma nsq_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    nsq (U *ᵥ v) = nsq v := by
  have h : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have h2 := qf_ctm U v v
  rw [h, Matrix.one_mulVec, star_dot_self, star_dot_self] at h2
  exact_mod_cast h2.symm

/-! ### Expansion of the oracle calls -/

lemma ordProd_succ {k : ℕ} (F : Fin (k + 1) → Matrix ι ι ℂ) :
    orderedProd F = F (Fin.last k) * orderedProd (fun j : Fin k => F j.castSucc) := by
  unfold orderedProd
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp

lemma ordProd_sum {J : Type*} [Fintype J] :
    ∀ (k : ℕ) (c : Fin k → J → ℂ) (N : Fin k → J → Matrix ι ι ℂ),
      orderedProd (fun j => ∑ p, c j p • N j p) =
        ∑ f : Fin k → J, (∏ j, c j (f j)) • orderedProd (fun j => N j (f j)) := by
  intro k
  induction k with
  | zero => intro c N; simp [orderedProd]
  | succ k ih =>
    intro c N
    rw [ordProd_succ, ih (fun j => c j.castSucc) (fun j => N j.castSucc)]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => J)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [smul_mul_smul_comm, ordProd_succ (fun j => N j ((Fin.snocEquiv fun _ => J) (p, f) j)),
      Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_comm]

/-! ### The matrix units on the oracle register -/

variable {n m : ℕ}

def unit (m : ℕ) (p : Qubits n × Qubits n) : Matrix (Qubits (n + m)) (Qubits (n + m)) ℂ :=
  embedOp (Matrix.single p.1 p.2 1) (Fin.castAddEmb m)

lemma embedOp_expand (U : QMat n) :
    embedOp U (Fin.castAddEmb m) = ∑ p : Qubits n × Qubits n, U p.1 p.2 • unit m p := by
  ext y z
  rw [Matrix.sum_apply]
  simp only [unit, embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (y ∘ Fin.castAddEmb m, z ∘ Fin.castAddEmb m)]
    · rw [Matrix.single_apply_same, mul_one]
    · intro p _ hp
      rw [Matrix.single_apply_of_ne, mul_zero]
      rintro ⟨h1, h2⟩
      exact hp (Prod.ext h1 h2)
    · simp
  · simp

def splitEquiv (n m : ℕ) : Qubits (n + m) ≃ Qubits n × Qubits m :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

lemma splitEquiv_symm_cast (x : Qubits n) (r : Qubits m) :
    ((splitEquiv n m).symm (x, r)) ∘ Fin.castAddEmb m = x := by
  funext i
  simp [splitEquiv, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]

lemma splitEquiv_symm_nat (x : Qubits n) (r : Qubits m) (i : Fin m) :
    ((splitEquiv n m).symm (x, r)) (Fin.natAdd n i) = r i := by
  simp [splitEquiv, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]

lemma agree_iff (x x' : Qubits n) (r r' : Qubits m) :
    (∀ a : Fin (n + m), a ∉ Set.range (Fin.castAddEmb m) →
      (splitEquiv n m).symm (x, r) a = (splitEquiv n m).symm (x', r') a) ↔ r = r' := by
  constructor
  · intro h
    funext i
    have := h (Fin.natAdd n i) (by
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega)
    rwa [splitEquiv_symm_nat, splitEquiv_symm_nat] at this
  · rintro rfl a ha
    induction a using Fin.addCases with
    | left i => exact absurd ⟨i, rfl⟩ ha
    | right i => rw [splitEquiv_symm_nat, splitEquiv_symm_nat]

lemma unit_mulVec (p : Qubits n × Qubits n) (v : Qubits (n + m) → ℂ) (x : Qubits n)
    (r : Qubits m) :
    (unit m p *ᵥ v) ((splitEquiv n m).symm (x, r)) =
      if p.1 = x then v ((splitEquiv n m).symm (p.2, r)) else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (splitEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
  simp only [unit, embedOp, Matrix.of_apply, agree_iff, splitEquiv_symm_cast, Matrix.single_apply,
    ite_mul, zero_mul, one_mul]
  by_cases h : p.1 = x
  · rw [if_pos h, Finset.sum_eq_single p.2]
    · rw [Finset.sum_eq_single r]
      · simp [h]
      · intro r' _ hr'; rw [if_neg (Ne.symm hr')]
      · simp
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun r' _ => ?_
      split_ifs with _ h2
      · exact absurd h2.2.symm hx'
      · rfl
      · rfl
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun r' _ => ?_
    split_ifs with _ h2
    · exact absurd h2.1 h
    · rfl
    · rfl

/-! ### The vectors `φ` -/

variable {n t : ℕ} (alg : AdaptiveAlg n t)

def phi (f : Fin t → Qubits n × Qubits n) : Qubits (n + alg.anc) → ℂ :=
  ((alg.A (Fin.last t) : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ) *
    orderedProd (fun k : Fin t => unit alg.anc (f k) *
      (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)))
    *ᵥ (WithLp.ofLp (zeroKet (n + alg.anc)))

lemma nsq_zero (N : ℕ) : nsq (WithLp.ofLp (zeroKet N)) = 1 := by
  unfold nsq zeroKet ket
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma state_expand (U : QMat n) :
    WithLp.ofLp (adaptiveState alg U) =
      ∑ f : Fin t → Qubits n × Qubits n, (∏ j, U (f j).1 (f j).2) • phi alg f := by
  unfold adaptiveState act phi
  have : (fun k : Fin t => embedOp U (Fin.castAddEmb alg.anc) *
        (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ))
      = fun k => ∑ p : Qubits n × Qubits n, U p.1 p.2 • (unit alg.anc p *
        (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)) := by
    funext k
    rw [embedOp_expand, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [Matrix.smul_mul]
  rw [this, ordProd_sum t (fun _ p => U p.1 p.2) (fun k p => unit alg.anc p *
        (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)),
    Finset.mul_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mulVec]

variable (M : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)

def Gm (a b a' b' : Fin t → Qubits n) : ℂ :=
  star (phi alg (fun i => (a i, b i))) ⬝ᵥ (M *ᵥ phi alg (fun i => (a' i, b' i)))

end QuantumHMMR.Dev.L41

namespace QuantumHMMR

open QuantumHMMR.Dev.L41

end QuantumHMMR

end
end

section

end

section
open ConstDepthUnitary
open scoped Matrix ComplexConjugate

namespace QuantumHMMR.Dev.T14Y

variable {W : Type} [Fintype W] [DecidableEq W]

def Impl (d : ℕ) (U : Matrix (W → Bool) (W → Bool) ℂ) : Prop :=
  ∃ C : Circuit W, C.IsStandard ∧ C.depth ≤ d ∧ C.matrix = U

lemma circuit_matrix_append (C1 C2 : Circuit W) :
    Circuit.matrix (C1 ++ C2) = Circuit.matrix C2 * Circuit.matrix C1 := by
  induction C1 with
  | nil => simp [Circuit.matrix]
  | cons l ls ih => simp [Circuit.matrix, ih, mul_assoc]

lemma Impl.mul {d e : ℕ} {U V : Matrix (W → Bool) (W → Bool) ℂ} (hU : Impl d U) (hV : Impl e V) :
    Impl (e + d) (U * V) := by
  obtain ⟨C, hs, hd, hm⟩ := hU
  obtain ⟨C', hs', hd', hm'⟩ := hV
  refine ⟨C' ++ C, ?_, ?_, ?_⟩
  · intro L hL g hg
    rcases List.mem_append.mp hL with h | h
    · exact hs' L h g hg
    · exact hs L h g hg
  · simp only [Circuit.depth, List.length_append] at *
    omega
  · rw [circuit_matrix_append, hm, hm']

lemma Impl.mono {d e : ℕ} {U : Matrix (W → Bool) (W → Bool) ℂ} (hU : Impl d U) (h : d ≤ e) :
    Impl e U := by
  obtain ⟨C, hs, hd, hm⟩ := hU
  exact ⟨C, hs, hd.trans h, hm⟩

lemma Impl.one : Impl 0 (1 : Matrix (W → Bool) (W → Bool) ℂ) :=
  ⟨[], by simp [Circuit.IsStandard], by simp [Circuit.depth], rfl⟩

lemma Impl.gate (g : Gate W) (hg : g.IsStandard) : Impl 1 g.matrix := by
  refine ⟨[⟨[g], List.pairwise_singleton _ _⟩], ?_, by simp [Circuit.depth], ?_⟩
  · intro l hl h hh
    simp only [List.mem_singleton] at hl
    subst hl
    simp only [List.mem_singleton] at hh
    subst hh
    exact hg
  · simp [Circuit.matrix, Layer.matrix]

/-! ### Embedding the register of three wires -/

abbrev J := Fin 3 → Bool

section Emb

variable (f : Fin 3 ↪ W)

noncomputable def split : (W → Bool) ≃ J × ({w : W // w ∉ Set.range f} → Bool) := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (fun w => w ∈ Set.range f) (fun _ => Bool)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective f f.injective).symm (Equiv.refl _))
      (Equiv.refl _))

lemma split_fst (x : W → Bool) (k : Fin 3) : (split f x).1 k = x (f k) := by
  simp [split, Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr]

lemma split_snd (x : W → Bool) (w : {w : W // w ∉ Set.range f}) : (split f x).2 w = x w := by
  simp [split, Equiv.piEquivPiSubtypeProd]

noncomputable def emb (u : Matrix J J ℂ) : Matrix (W → Bool) (W → Bool) ℂ := by
  classical
  exact (Matrix.kroneckerMap (· * ·) u
    (1 : Matrix ({w : W // w ∉ Set.range f} → Bool) ({w : W // w ∉ Set.range f} → Bool) ℂ)).submatrix
      (split f) (split f)

lemma emb_apply (u : Matrix J J ℂ) (x y : W → Bool) :
    emb f u x y = if (∀ w, w ∉ Set.range f → x w = y w) then
      u (fun k => x (f k)) (fun k => y (f k)) else 0 := by
  classical
  unfold emb
  rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h1 : (split f x).2 = (split f y).2 ↔ ∀ w, w ∉ Set.range f → x w = y w := by
    constructor
    · intro h w hw
      have := congrFun h ⟨w, hw⟩
      rwa [split_snd, split_snd] at this
    · intro h
      funext w
      rw [split_snd, split_snd]
      exact h w w.2
  have h2 : ∀ z : W → Bool, (split f z).1 = fun k => z (f k) := fun z =>
    funext fun k => split_fst f z k
  rw [h2, h2]
  by_cases h : (split f x).2 = (split f y).2
  · rw [if_pos h, if_pos (h1.mp h), mul_one]
  · rw [if_neg h, if_neg (fun hh => h (h1.mpr hh)), mul_zero]

lemma emb_mul (u v : Matrix J J ℂ) : emb f (u * v) = emb f u * emb f v := by
  classical
  unfold emb
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

lemma emb_one : emb f 1 = (1 : Matrix (W → Bool) (W → Bool) ℂ) := by
  classical
  unfold emb
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Two-qubit matrix `v` on the local wires `i`, `j`. -/
def loc2 (i j : Fin 3) (v : Matrix (Bool × Bool) (Bool × Bool) ℂ) : Matrix J J ℂ :=
  Matrix.of fun x y => if (∀ k, k ≠ i → k ≠ j → x k = y k) then v (x i, x j) (y i, y j) else 0

lemma loc2_impl (i j : Fin 3) (hij : i ≠ j) (v : Matrix.unitaryGroup (Bool × Bool) ℂ) :
    Impl 1 (emb f (loc2 i j v.val)) := by
  have h : emb f (loc2 i j v.val) =
      (Gate.two (f i) (f j) (fun h => hij (f.injective h)) v).matrix := by
    ext x y
    rw [emb_apply]
    show _ = if (∀ w, w ≠ f i → w ≠ f j → x w = y w) then _ else 0
    have hiff : (∀ w, w ≠ f i → w ≠ f j → x w = y w) ↔
        (∀ w, w ∉ Set.range f → x w = y w) ∧ ∀ k, k ≠ i → k ≠ j → x (f k) = y (f k) := by
      constructor
      · intro h
        refine ⟨fun w hw => h w (fun e => hw ⟨i, e.symm⟩) (fun e => hw ⟨j, e.symm⟩),
          fun k hi hj => h _ (fun e => hi (f.injective e)) (fun e => hj (f.injective e))⟩
      · rintro ⟨h1, h2⟩ w hi hj
        by_cases hw : w ∈ Set.range f
        · obtain ⟨k, rfl⟩ := hw
          exact h2 k (fun e => hi (by rw [e])) (fun e => hj (by rw [e]))
        · exact h1 w hw
    simp only [hiff, loc2, Matrix.of_apply]
    by_cases h1 : ∀ w, w ∉ Set.range f → x w = y w
    · by_cases h2 : ∀ k, k ≠ i → k ≠ j → x (f k) = y (f k)
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
  rw [h]
  exact Impl.gate _ trivial

/-! ### Controlled gates -/

/-- Block-diagonal in the bits other than `t`. -/
def ctrl (t : Fin 3) (M : J → Matrix Bool Bool ℂ) : Matrix J J ℂ :=
  Matrix.of fun x y => if (∀ k, k ≠ t → x k = y k) then M x (x t) (y t) else 0

def Indep (t : Fin 3) (M : J → Matrix Bool Bool ℂ) : Prop :=
  ∀ x y : J, (∀ k, k ≠ t → x k = y k) → M x = M y

lemma sum_update (t : Fin 3) (x : J) (g : J → ℂ) (hg : ∀ z, ¬(∀ k, k ≠ t → x k = z k) → g z = 0) :
    ∑ z, g z = ∑ b : Bool, g (Function.update x t b) := by
  have hinj : Function.Injective (fun b : Bool => Function.update x t b) :=
    Function.update_injective x t
  symm
  refine Finset.sum_of_injOn _ hinj.injOn (fun _ _ => Finset.mem_univ _) (fun z _ hz => ?_)
    (fun _ _ => rfl)
  apply hg
  intro h
  apply hz
  refine ⟨z t, by simp, ?_⟩
  funext k
  by_cases hk : k = t
  · subst hk
    simp
  · simp [Function.update_of_ne hk, h k hk]

lemma ctrl_mul (t : Fin 3) (M N : J → Matrix Bool Bool ℂ) (hN : Indep t N) :
    ctrl t M * ctrl t N = ctrl t (fun x => M x * N x) := by
  ext x y
  rw [Matrix.mul_apply, sum_update t x]
  swap
  · intro z hz
    simp only [ctrl, Matrix.of_apply, if_neg hz, zero_mul]
  have h1 : ∀ b, ∀ k, k ≠ t → x k = Function.update x t b k := fun b k hk => by
    rw [Function.update_of_ne hk]
  by_cases hxy : ∀ k, k ≠ t → x k = y k
  · have h2 : ∀ b, ∀ k, k ≠ t → Function.update x t b k = y k := fun b k hk => by
      rw [Function.update_of_ne hk]
      exact hxy k hk
    have h3 : ∀ b, N (Function.update x t b) = N x := fun b =>
      hN _ _ fun k hk => by rw [Function.update_of_ne hk]
    simp only [ctrl, Matrix.of_apply, if_pos (h1 _), if_pos (h2 _), if_pos hxy, h3,
      Function.update_self, Matrix.mul_apply]
  · have h2 : ∀ b, ¬∀ k, k ≠ t → Function.update x t b k = y k := fun b h =>
      hxy fun k hk => by rw [← h k hk, Function.update_of_ne hk]
    simp only [ctrl, Matrix.of_apply, if_neg (h2 _), if_neg hxy, mul_zero, Finset.sum_const_zero]

/-- The two-qubit matrix of `V` on the second qubit controlled on the first being `v`. -/
def cmat (v : Bool) (V : Matrix Bool Bool ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then
    (if p.1 = v then V p.2 q.2 else (1 : Matrix Bool Bool ℂ) p.2 q.2) else 0

lemma cmat_unitary (v : Bool) (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    cmat v V ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, b⟩ ⟨c, d⟩
  have hVV := Matrix.mem_unitaryGroup_iff.mp hV
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [Matrix.star_apply, cmat, Matrix.of_apply, if_true]
    by_cases hac : a = c
    · subst hac
      simp only [if_true]
      have e : (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (a, b) (a, d) =
          (1 : Matrix Bool Bool ℂ) b d := by
        simp [Matrix.one_apply]
      rw [e]
      by_cases hav : a = v
      · simp only [if_pos hav]
        have := congrFun (congrFun hVV b) d
        rwa [Matrix.mul_apply] at this
      · simp only [if_neg hav]
        simp [Matrix.one_apply, eq_comm]
    · have hca : c ≠ a := Ne.symm hac
      rw [Matrix.one_apply_ne (by simp [hac])]
      simp [hca]
  · intro e _ he
    simp [cmat, Ne.symm he]
  · simp

lemma ctrl_loc2 (i t : Fin 3) (hit : i ≠ t) (v : Bool) (V : Matrix Bool Bool ℂ) :
    ctrl t (fun x => if x i = v then V else 1) = loc2 i t (cmat v V) := by
  ext x y
  simp only [ctrl, loc2, cmat, Matrix.of_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ t → x k = y k
  · rw [if_pos h]
    by_cases hi : x i = y i
    · have h' : ∀ k, k ≠ t → x k = y k := fun k hk => by
        by_cases hki : k = i
        · rw [hki, hi]
        · exact h k hki hk
      rw [if_pos h', if_pos hi]
      split_ifs <;> rfl
    · rw [if_neg hi, if_neg (fun h' => hi (h' i hit))]
  · rw [if_neg h, if_neg (fun h' => h fun k _ hk => h' k hk)]

def Xm : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then 0 else 1

lemma Xm_unitary : Xm ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  cases a <;> cases b <;> simp [Xm, Matrix.mul_apply, Matrix.star_apply]

lemma exists_sqrt (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ R ∈ Matrix.unitaryGroup Bool ℂ, R * R = V := by
  open scoped Matrix.Norms.L2Operator in
  have : IsStarNormal V := ⟨by
    show star V * V = V * star V
    rw [Matrix.mem_unitaryGroup_iff'.mp hV, Matrix.mem_unitaryGroup_iff.mp hV]⟩
  open scoped Matrix.Norms.L2Operator in
  have hfin : (spectrum ℂ V).Finite := Matrix.finite_spectrum V
  open scoped Matrix.Norms.L2Operator in
  have hc : ∀ g : ℂ → ℂ, ContinuousOn g (spectrum ℂ V) := fun g => hfin.continuousOn g
  set g : ℂ → ℂ := fun z => z ^ ((2 : ℂ)⁻¹) with hg
  have hsq : ∀ z : ℂ, g z * g z = z := by
    intro z
    have := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
    simpa [hg, sq] using this
  open scoped Matrix.Norms.L2Operator in
  refine ⟨cfc g V, ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    have hn : ∀ z ∈ spectrum ℂ V, ‖z‖ = 1 := fun z hz =>
      mem_sphere_zero_iff_norm.mp (spectrum.subset_circle_of_unitary (𝕜 := ℂ) hV hz)
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.mem_unitaryGroup_iff, ← cfc_star, ← cfc_mul g (fun z => star (g z)) V (hc _) (hc _),
      ← cfc_one ℂ V]
    open scoped Matrix.Norms.L2Operator in
    refine cfc_congr fun z hz => ?_
    have h1 : ‖g z‖ = 1 := by
      have h2 : ‖g z‖ * ‖g z‖ = 1 := by rw [← norm_mul, hsq, hn z hz]
      nlinarith [norm_nonneg (g z)]
    show g z * conj (g z) = 1
    rw [Complex.mul_conj', h1]
    simp
  · open scoped Matrix.Norms.L2Operator in
    rw [← cfc_mul g g V (hc _) (hc _)]
    open scoped Matrix.Norms.L2Operator in
    conv_rhs => rw [← cfc_id ℂ V]
    open scoped Matrix.Norms.L2Operator in
    exact cfc_congr fun z _ => hsq z

/-- Barenco et al.: a doubly controlled gate is five two-qubit gates. -/
lemma ccv_impl (i j t : Fin 3) (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (v1 v2 : Bool)
    (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    Impl 5 (emb f (ctrl t (fun x => if x i = v1 ∧ x j = v2 then V else 1))) := by
  obtain ⟨R, hR, hRR⟩ := exists_sqrt V hV
  have hR' : star R ∈ Matrix.unitaryGroup Bool ℂ := Unitary.star_mem hR
  have h1 : Impl 1 (emb f (ctrl t (fun x => if x j = v2 then R else 1))) := by
    rw [ctrl_loc2 j t hjt]
    exact loc2_impl f j t hjt ⟨_, cmat_unitary v2 R hR⟩
  have h2 : Impl 1 (emb f (ctrl t (fun x => if x j = v2 then star R else 1))) := by
    rw [ctrl_loc2 j t hjt]
    exact loc2_impl f j t hjt ⟨_, cmat_unitary v2 _ hR'⟩
  have h3 : Impl 1 (emb f (ctrl t (fun x => if x i = v1 then R else 1))) := by
    rw [ctrl_loc2 i t hit]
    exact loc2_impl f i t hit ⟨_, cmat_unitary v1 R hR⟩
  have h4 : Impl 1 (emb f (loc2 i j (cmat v1 Xm))) :=
    loc2_impl f i j hij ⟨_, cmat_unitary v1 _ Xm_unitary⟩
  set P := loc2 i j (cmat v1 Xm) with hP
  set σ : J → J := fun x => Function.update x j (xor (x j) (decide (x i = v1))) with hσ
  have hσσ : ∀ x, σ (σ x) = x := by
    intro x
    funext k
    simp only [hσ]
    by_cases hk : k = j
    · subst hk
      simp [Function.update_of_ne hij]
    · simp [Function.update_of_ne hk]
  have hPe : ∀ x y, P x y = if y = σ x then 1 else 0 := by
    intro x y
    have hk : y = σ x ↔ (∀ k, k ≠ j → y k = x k) ∧ y j = xor (x j) (decide (x i = v1)) := by
      simp only [hσ]
      rw [Function.eq_update_iff, and_comm]
    simp only [hP, loc2, cmat, Matrix.of_apply, hk]
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
    swap
    · rw [if_neg h, if_neg]
      exact fun h' => h fun k _ hkj => (h'.1 k hkj).symm
    rw [if_pos h]
    by_cases hi : x i = y i
    swap
    · rw [if_neg hi, if_neg]
      exact fun h' => hi (h'.1 i hij).symm
    rw [if_pos hi]
    have h' : ∀ k, k ≠ j → y k = x k := fun k hkj => by
      by_cases hki : k = i
      · rw [hki, hi]
      · exact (h k hki hkj).symm
    simp only [eq_true h', true_and]
    by_cases hv : x i = v1
    · rw [if_pos hv, decide_eq_true hv]
      simp only [Xm, Matrix.of_apply]
      cases x j <;> cases y j <;> simp
    · rw [if_neg hv, decide_eq_false hv, Matrix.one_apply]
      cases x j <;> cases y j <;> simp
  have hconj : ∀ A : Matrix J J ℂ, ∀ x y, (P * A * P) x y = A (σ x) (σ y) := by
    intro A x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
      · rw [hPe, if_pos rfl, one_mul, hPe, hσσ, if_pos rfl, mul_one]
      · intro b _ hb
        rw [hPe, if_neg hb, zero_mul]
      · simp
    · intro b _ hb
      rw [hPe b, if_neg, mul_zero]
      intro h
      exact hb (by rw [h, hσσ])
    · simp
  have hσt : ∀ x, σ x t = x t := fun x => by
    simp only [hσ, Function.update_of_ne hjt.symm]
  have hσi : ∀ x, σ x i = x i := fun x => by
    simp only [hσ, Function.update_of_ne hij]
  have hσagree : ∀ x y : J, (∀ k, k ≠ t → σ x k = σ y k) ↔ (∀ k, k ≠ t → x k = y k) := by
    have key : ∀ x y : J, (∀ k, k ≠ t → x k = y k) → ∀ k, k ≠ t → σ x k = σ y k := by
      intro x y h k hk
      simp only [hσ]
      by_cases hkj : k = j
      · subst hkj
        simp [h k hk, h i hit]
      · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
        exact h k hk
    intro x y
    constructor
    · intro h k hk
      have := key _ _ h k hk
      rwa [hσσ, hσσ] at this
    · exact key x y
  have hmid : P * ctrl t (fun x => if x j = v2 then star R else 1) * P =
      ctrl t (fun x => if xor (x j) (decide (x i = v1)) = v2 then star R else 1) := by
    ext x y
    rw [hconj]
    have hj : σ x j = xor (x j) (decide (x i = v1)) := by simp [hσ]
    simp only [ctrl, Matrix.of_apply, hσagree, hσt, hj]
  have hI1 : Indep t (fun x : J => if x i = v1 then R else 1) := fun x y h => by
    simp only [h i hit]
  have hI2 : Indep t (fun x : J =>
      if xor (x j) (decide (x i = v1)) = v2 then star R else 1) := fun x y h => by
    simp only [h i hit, h j hjt]
  have heq : ctrl t (fun x => if x i = v1 ∧ x j = v2 then V else 1) =
      ctrl t (fun x => if x j = v2 then R else 1) *
        (P * ctrl t (fun x => if x j = v2 then star R else 1) * P) *
        ctrl t (fun x => if x i = v1 then R else 1) := by
    rw [hmid, ctrl_mul t _ _ hI2, ctrl_mul t _ _ hI1]
    congr 1
    funext x
    have hRs : R * star R = 1 := Matrix.mem_unitaryGroup_iff.mp hR
    have hsR : star R * R = 1 := Matrix.mem_unitaryGroup_iff'.mp hR
    by_cases h1 : x i = v1
    · by_cases h2 : x j = v2
      · have : ¬ xor (x j) (decide (x i = v1)) = v2 := by
          rw [decide_eq_true h1, h2]
          cases v2 <;> simp
        rw [if_pos ⟨h1, h2⟩, if_pos h2, if_neg this, if_pos h1, mul_one, hRR]
      · have : xor (x j) (decide (x i = v1)) = v2 := by
          rw [decide_eq_true h1]
          revert h2
          cases x j <;> cases v2 <;> simp
        rw [if_neg (fun h => h2 h.2), if_neg h2, if_pos this, if_pos h1, one_mul, hsR]
    · have e : xor (x j) (decide (x i = v1)) = x j := by
        rw [decide_eq_false h1, Bool.xor_false]
      rw [if_neg (fun h => h1 h.1), e, if_neg h1, mul_one]
      split_ifs
      · rw [hRs]
      · rw [one_mul]
  rw [heq, emb_mul, emb_mul, emb_mul, emb_mul]
  have := ((h1.mul ((h4.mul h2).mul h4)).mul h3)
  exact this.mono (by norm_num)

/-! ### Two-level unitaries -/

/-- `M` on the span of the basis states `x` (`false`) and `y` (`true`). -/
def tl {ι : Type*} [DecidableEq ι] (x y : ι) (M : Matrix Bool Bool ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b =>
    if a = x then (if b = x then M false false else if b = y then M false true else 0)
    else if a = y then (if b = x then M true false else if b = y then M true true else 0)
    else if a = b then 1 else 0

lemma three (i j t : Fin 3) (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (k : Fin 3) (hk : k ≠ t) :
    k = i ∨ k = j := by
  revert i j t k
  decide

lemma others (t : Fin 3) : ∃ i j : Fin 3, i ≠ j ∧ i ≠ t ∧ j ≠ t := by
  revert t
  decide

lemma adj_impl (x : J) (t : Fin 3) (M : Matrix Bool Bool ℂ) (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    Impl 5 (emb f (tl x (Function.update x t (!x t)) M)) := by
  obtain ⟨i, j, hij, hit, hjt⟩ := others t
  set y := Function.update x t (!x t) with hy
  -- `V` is `M` read in the computational basis of the target bit
  set e : Bool → Bool := fun b => xor b (x t) with he
  have hee : ∀ b, e (e b) = b := fun b => by simp [he]
  set E : Bool ≃ Bool := ⟨e, e, hee, hee⟩ with hE
  set V : Matrix Bool Bool ℂ := M.submatrix E E with hV
  have hVu : V ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hV, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp hM, Matrix.submatrix_one_equiv]
  have h := ccv_impl f i j t hij hit hjt (x i) (x j) V hVu
  have heq : tl x y M = ctrl t (fun a => if a i = x i ∧ a j = x j then V else 1) := by
    have hyx : y ≠ x := by
      intro h'
      have := congrFun h' t
      simp [hy] at this
    have hmem : ∀ a : J, (a i = x i ∧ a j = x j) ↔ (a = x ∨ a = y) := by
      intro a
      constructor
      · rintro ⟨h1, h2⟩
        have hk : ∀ k, k ≠ t → a k = x k := fun k hk => by
          rcases three i j t hij hit hjt k hk with h | h <;> rw [h]
          exacts [h1, h2]
        by_cases ht : a t = x t
        · refine Or.inl (funext fun k => ?_)
          by_cases hkt : k = t
          · rw [hkt, ht]
          · exact hk k hkt
        · refine Or.inr (funext fun k => ?_)
          by_cases hkt : k = t
          · rw [hkt, hy, Function.update_self]
            revert ht
            cases a t <;> cases x t <;> simp
          · rw [hy, Function.update_of_ne hkt, hk k hkt]
      · rintro (rfl | rfl)
        · exact ⟨rfl, rfl⟩
        · exact ⟨by rw [hy, Function.update_of_ne hit], by rw [hy, Function.update_of_ne hjt]⟩
    have hxt : y t = !x t := by simp [hy]
    have hyk : ∀ k, k ≠ t → y k = x k := fun k hk => by rw [hy, Function.update_of_ne hk]
    have hVxx : V (x t) (x t) = M false false := by simp [hV, hE, he]
    have hVxy : V (x t) (!x t) = M false true := by cases hx : x t <;> simp [hV, hE, he, hx]
    have hVyx : V (!x t) (x t) = M true false := by cases hx : x t <;> simp [hV, hE, he, hx]
    have hVyy : V (!x t) (!x t) = M true true := by cases hx : x t <;> simp [hV, hE, he, hx]
    ext a b
    simp only [tl, ctrl, Matrix.of_apply]
    by_cases ha : a = x
    · rw [ha, if_pos rfl, if_pos (show x i = x i ∧ x j = x j from ⟨rfl, rfl⟩)]
      by_cases hb : b = x
      · rw [hb, if_pos rfl, if_pos (fun _ _ => rfl), hVxx]
      by_cases hb' : b = y
      · rw [hb', if_neg hyx, if_pos rfl, if_pos (fun k hk => (hyk k hk).symm), hxt, hVxy]
      rw [if_neg hb, if_neg hb', if_neg]
      intro h'
      by_cases ht : b t = x t
      · refine hb (funext fun k => ?_)
        by_cases hkt : k = t
        · rw [hkt, ht]
        · exact (h' k hkt).symm
      · refine hb' (funext fun k => ?_)
        by_cases hkt : k = t
        · rw [hkt, hxt]
          revert ht
          cases b t <;> cases x t <;> simp
        · rw [hyk k hkt]
          exact (h' k hkt).symm
    by_cases ha' : a = y
    · rw [ha', if_neg hyx, if_pos rfl, if_pos ((hmem y).mpr (Or.inr rfl))]
      by_cases hb : b = x
      · rw [hb, if_pos rfl, if_pos (fun k hk => hyk k hk), hxt, hVyx]
      by_cases hb' : b = y
      · rw [hb', if_neg hyx, if_pos rfl, if_pos (fun _ _ => rfl), hxt, hVyy]
      rw [if_neg hb, if_neg hb', if_neg]
      intro h'
      by_cases ht : b t = x t
      · refine hb (funext fun k => ?_)
        by_cases hkt : k = t
        · rw [hkt, ht]
        · rw [← h' k hkt, hyk k hkt]
      · refine hb' (funext fun k => ?_)
        by_cases hkt : k = t
        · rw [hkt, hxt]
          revert ht
          cases b t <;> cases x t <;> simp
        · exact (h' k hkt).symm
    have hna : ¬(a i = x i ∧ a j = x j) := fun h' => by
      rcases (hmem a).mp h' with h'' | h''
      exacts [ha h'', ha' h'']
    rw [if_neg ha, if_neg ha', if_neg hna]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (fun k _ => by rw [hab]), hab, Matrix.one_apply_eq]
    · rw [if_neg hab]
      split_ifs with h'
      · rw [Matrix.one_apply_ne]
        intro ht
        apply hab
        funext k
        by_cases hkt : k = t
        · rw [hkt, ht]
        · exact h' k hkt
      · rfl
  rw [heq]
  exact h

lemma swap_eq_tl (x y : J) (h : x ≠ y) : (Equiv.swap x y).permMatrix ℂ = tl x y Xm := by
  ext a b
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, tl, Matrix.of_apply, Xm]
  by_cases ha : a = x
  · subst ha
    rw [Equiv.swap_apply_left]
    by_cases hb : b = a
    · subst hb
      simp [h.symm]
    · by_cases hb' : b = y
      · subst hb'
        simp [hb]
      · simp [hb, hb', Ne.symm hb']
  · by_cases ha' : a = y
    · subst ha'
      rw [Equiv.swap_apply_right]
      by_cases hb : b = x
      · subst hb
        simp [ha]
      · by_cases hb' : b = a
        · subst hb'
          simp [ha, Ne.symm ha]
        · simp [ha, hb, hb', Ne.symm hb]
    · rw [Equiv.swap_apply_of_ne_of_ne ha ha']
      simp [ha, ha']

lemma permMatrix_mul3 (σ τ ρ : Equiv.Perm J) :
    (σ * τ * ρ).permMatrix ℂ = ρ.permMatrix ℂ * τ.permMatrix ℂ * σ.permMatrix ℂ := by
  rw [Matrix.permMatrix_mul, Matrix.permMatrix_mul, Matrix.mul_assoc]

def diff (x y : J) : Finset (Fin 3) := Finset.univ.filter fun k => x k ≠ y k

lemma swap_impl : ∀ (d : ℕ) (x y : J), x ≠ y → (diff x y).card = d + 1 →
    Impl (5 * (2 * d + 1) + 5 * d * d) (emb f ((Equiv.swap x y).permMatrix ℂ)) := by
  intro d
  induction d with
  | zero =>
      intro x y h hd
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hd
      have hy : y = Function.update x t (!x t) := by
        funext k
        by_cases hk : k = t
        · rw [hk, Function.update_self]
          have : t ∈ diff x y := by rw [ht]; exact Finset.mem_singleton_self t
          have := (Finset.mem_filter.mp this).2
          revert this
          cases x t <;> cases y t <;> simp
        · rw [Function.update_of_ne hk]
          by_contra h'
          have : k ∈ diff x y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h'⟩
          rw [ht, Finset.mem_singleton] at this
          exact hk this
      rw [swap_eq_tl x y h, hy]
      exact (adj_impl f x t Xm Xm_unitary).mono (by norm_num)
  | succ d ih =>
      intro x y h hd
      obtain ⟨t, ht⟩ : (diff x y).Nonempty := Finset.card_pos.mp (by omega)
      have htne : x t ≠ y t := (Finset.mem_filter.mp ht).2
      set w := Function.update x t (!x t) with hw
      have hwt : w t = y t := by
        rw [hw, Function.update_self]
        revert htne
        cases x t <;> cases y t <;> simp
      have hxw : x ≠ w := fun e => by
        have := congrFun e t
        rw [hwt] at this
        exact htne this
      have hdw : diff w y = (diff x y).erase t := by
        ext k
        simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hk : k = t
        · subst hk
          simp [hwt]
        · simp [hk, hw, Function.update_of_ne hk]
      have hcard : (diff w y).card = d + 1 := by
        rw [hdw, Finset.card_erase_of_mem ht, hd]
        omega
      have hwy : w ≠ y := fun e => by
        have : diff w y = ∅ := by
          ext k
          simp [diff, e]
        rw [this] at hcard
        simp at hcard
      have hyx : y ≠ x := h.symm
      have hsw : Equiv.swap x y = Equiv.swap x w * Equiv.swap w y * Equiv.swap x w := by
        have h1 := Equiv.swap_mul_swap_mul_swap (x := y) (y := w) (z := x) hwy.symm hyx
        rw [← h1, Equiv.swap_comm w x, Equiv.swap_comm y w]
      have ha : Impl 5 (emb f ((Equiv.swap x w).permMatrix ℂ)) := by
        rw [swap_eq_tl x w hxw]
        exact adj_impl f x t Xm Xm_unitary
      have hb := ih w y hwy hcard
      rw [hsw, permMatrix_mul3, emb_mul, emb_mul]
      refine ((ha.mul hb).mul ha).mono ?_
      have e1 : 5 * (2 * (d + 1) + 1) = 5 * (2 * d + 1) + 10 := by ring
      have e2 : 5 * (d + 1) * (d + 1) = 5 * d * d + 10 * d + 5 := by ring
      omega

lemma swap_impl' (x y : J) (h : x ≠ y) : Impl 45 (emb f ((Equiv.swap x y).permMatrix ℂ)) := by
  have h1 : 0 < (diff x y).card := by
    apply Finset.card_pos.mpr
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have h2 : (diff x y).card ≤ 3 := by
    refine (Finset.card_le_univ _).trans (by simp)
  have := swap_impl f ((diff x y).card - 1) x y h (by omega)
  refine this.mono ?_
  have : (diff x y).card - 1 ≤ 2 := by omega
  have e : 5 * ((diff x y).card - 1) * ((diff x y).card - 1) ≤ 5 * 2 * 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl this) this
  omega

lemma tl_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (x y : ι)
    (M : Matrix Bool Bool ℂ) :
    σ.permMatrix ℂ * tl x y M * (σ⁻¹).permMatrix ℂ = tl (σ.symm x) (σ.symm y) M := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp only [Matrix.submatrix_apply, id_eq, tl, Matrix.of_apply, Equiv.Perm.inv_def,
    Equiv.symm_symm]
  have h1 : ∀ c z : ι, σ c = z ↔ c = σ.symm z := fun c z => by
    rw [Equiv.eq_symm_apply]
  simp only [h1, σ.symm_apply_apply]

lemma tl_impl (x y : J) (h : x ≠ y) (M : Matrix Bool Bool ℂ)
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) : Impl 95 (emb f (tl x y M)) := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h
  set z := Function.update x t (!x t) with hz
  by_cases hzy : z = y
  · rw [← hzy]
    exact (adj_impl f x t M hM).mono (by norm_num)
  have hxz : x ≠ z := fun e => by
    have := congrFun e t
    rw [hz, Function.update_self] at this
    revert this
    cases x t <;> simp
  set σ : Equiv.Perm J := Equiv.swap z y with hσ
  have h1 : σ.symm x = x := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxz h]
  have h2 : σ.symm z = y := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_left]
  have heq : tl x y M = σ.permMatrix ℂ * tl x z M * (σ⁻¹).permMatrix ℂ := by
    rw [tl_perm, h1, h2]
  have hs : Impl 45 (emb f (σ.permMatrix ℂ)) := swap_impl' f z y hzy
  have hs' : Impl 45 (emb f ((σ⁻¹).permMatrix ℂ)) := by
    rw [show σ⁻¹ = σ from Equiv.swap_inv z y]
    exact hs
  rw [heq, emb_mul, emb_mul]
  exact ((hs.mul (adj_impl f x t M hM)).mul hs').mono (by norm_num)

end Emb

/-! ### Reduction of a unitary to two-level unitaries -/

section QR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma tl_mul_apply (x y : ι) (hxy : x ≠ y) (M : Matrix Bool Bool ℂ) (U : Matrix ι ι ℂ) (a b : ι) :
    (tl x y M * U) a b =
      if a = x then M false false * U x b + M false true * U y b
      else if a = y then M true false * U x b + M true true * U y b
      else U a b := by
  have key : ∀ (p q : ℂ), (∑ c, (if c = x then p else if c = y then q else 0) * U c b) =
      p * U x b + q * U y b := by
    intro p q
    rw [Finset.sum_eq_add_of_mem x y (Finset.mem_univ x) (Finset.mem_univ y) hxy]
    · rw [if_pos rfl, if_neg hxy.symm, if_pos rfl]
    · intro c _ hc
      rw [if_neg hc.1, if_neg hc.2, zero_mul]
  rw [Matrix.mul_apply]
  simp only [tl, Matrix.of_apply]
  split_ifs with h1 h2
  · exact key _ _
  · exact key _ _
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ, if_pos (Finset.mem_univ _)]

lemma tl_one (x y : ι) (hxy : x ≠ y) : tl x y (1 : Matrix Bool Bool ℂ) = 1 := by
  ext a b
  simp only [tl, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : a = x
  · subst ha
    by_cases hb : b = a
    · simp [hb]
    · simp [hb, Ne.symm hb]
  · by_cases ha' : a = y
    · subst ha'
      by_cases hb : b = x
      · subst hb
        simp [ha]
      · by_cases hb' : b = a
        · simp [ha, hb']
        · simp [ha, hb, hb', Ne.symm hb']
    · simp [ha, ha']

lemma tl_mul_tl (x y : ι) (hxy : x ≠ y) (M N : Matrix Bool Bool ℂ) :
    tl x y M * tl x y N = tl x y (M * N) := by
  ext a b
  rw [tl_mul_apply x y hxy]
  have hyx := hxy.symm
  simp only [tl, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_bool, if_true, if_neg hyx]
  by_cases ha : a = x
  · simp only [if_pos ha]
    by_cases hb : b = x
    · simp only [if_pos hb]; ring
    · by_cases hb' : b = y
      · simp only [if_neg hb, if_pos hb']; ring
      · simp only [if_neg hb, if_neg hb']; ring
  · by_cases ha' : a = y
    · simp only [if_neg ha, if_pos ha']
      by_cases hb : b = x
      · simp only [if_pos hb]; ring
      · by_cases hb' : b = y
        · simp only [if_neg hb, if_pos hb']; ring
        · simp only [if_neg hb, if_neg hb']; ring
    · simp only [if_neg ha, if_neg ha']

lemma tl_star (x y : ι) (hxy : x ≠ y) (M : Matrix Bool Bool ℂ) :
    star (tl x y M) = tl x y (star M) := by
  ext a b
  rw [Matrix.star_apply]
  have hyx := hxy.symm
  simp only [tl, Matrix.of_apply, Matrix.star_apply]
  by_cases ha : a = x
  · by_cases hb : b = x
    · simp [ha, hb]
    · by_cases hb' : b = y
      · simp [ha, hb', hyx]
      · simp [ha, hb, hb', Ne.symm hb, hxy]
  · by_cases ha' : a = y
    · by_cases hb : b = x
      · simp [ha', hb, hyx]
      · by_cases hb' : b = y
        · simp [ha', hb', hyx]
        · simp [ha', hb, hb', Ne.symm hb', hyx]
    · by_cases hb : b = x
      · simp [ha, ha', hb, Ne.symm ha]
      · by_cases hb' : b = y
        · simp [ha, ha', hb', hyx, Ne.symm ha']
        · by_cases hab : a = b
          · subst hab
            simp [ha, ha']
          · simp [ha, ha', hb, hb', hab, Ne.symm hab]

lemma tl_unitary (x y : ι) (hxy : x ≠ y) (M : Matrix Bool Bool ℂ)
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) : tl x y M ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, tl_star x y hxy, tl_mul_tl x y hxy,
    Matrix.mem_unitaryGroup_iff.mp hM, tl_one x y hxy]

/-- A Givens rotation mapping `(p, q)` to `(√(|p|²+|q|²), 0)`. -/
lemma givens (p q : ℂ) : ∃ M ∈ Matrix.unitaryGroup Bool ℂ, M true false * p + M true true * q = 0 := by
  by_cases h : q = 0
  · exact ⟨1, one_mem _, by simp [h]⟩
  set r : ℝ := Real.sqrt (‖p‖ ^ 2 + ‖q‖ ^ 2) with hr
  have hr0 : 0 < r := by
    apply Real.sqrt_pos.mpr
    have : 0 < ‖q‖ := norm_pos_iff.mpr h
    positivity
  have hrr : (r : ℂ) * (r : ℂ) = p * conj p + q * conj q := by
    rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_mul, hr,
      Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨Matrix.of fun a b => (r : ℂ)⁻¹ *
    (match a, b with
      | false, false => conj p
      | false, true => conj q
      | true, false => -q
      | true, true => p), ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool]
    have hci : conj ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by simp
    cases a <;> cases b <;>
      simp only [Matrix.star_apply, Matrix.of_apply, RCLike.star_def, map_mul, map_neg,
        Complex.conj_conj, hci, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false,
        if_true, if_false]
    · field_simp
      linear_combination -hrr
    · ring
    · ring
    · field_simp
      linear_combination -hrr
  · simp only [Matrix.of_apply]
    ring

variable (P : ℕ → Matrix ι ι ℂ → Prop)

lemma qr (D : ℕ) (hP1 : P 0 1) (hPm : ∀ d e U V, P d U → P e V → P (e + d) (U * V))
    (hPmono : ∀ d e U, P d U → d ≤ e → P e U)
    (hPtl : ∀ (x y : ι), x ≠ y → ∀ M ∈ Matrix.unitaryGroup Bool ℂ, P D (tl x y M))
    (h2 : 1 < Fintype.card ι) :
    ∀ (R : Finset ι) (U : Matrix ι ι ℂ), U ∈ Matrix.unitaryGroup ι ℂ →
      (∀ j, j ∉ R → ∀ a, U a j = if a = j then 1 else 0) →
      P (R.card * ((Fintype.card ι + 1) * D)) U := by
  intro R
  induction hR : R.card generalizing R with
  | zero =>
      intro U _ hfix
      have : U = 1 := by
        ext a j
        rw [Finset.card_eq_zero] at hR
        rw [hfix j (by simp [hR]) a, Matrix.one_apply]
      rw [this, Nat.zero_mul]
      exact hP1
  | succ k ih =>
      intro U hU hfix
      obtain ⟨j0, hj0⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
      -- clear the column `j0` below the entry `j0`
      have clear : ∀ (S : Finset ι), S ⊆ R.erase j0 → ∃ G : Matrix ι ι ℂ,
          G ∈ Matrix.unitaryGroup ι ℂ ∧ P (S.card * D) (star G) ∧
          (∀ j, j ∉ R → ∀ a, (G * U) a j = if a = j then 1 else 0) ∧
          (∀ a, a ∈ S → (G * U) a j0 = 0) ∧
          (∀ a, a ∉ R → (G * U) a j0 = 0) := by
        have hrow : ∀ a, a ∉ R → U a j0 = 0 := by
          intro a ha
          have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) a) j0
          rw [Matrix.mul_apply] at h1
          simp only [Matrix.star_apply, hfix a ha, apply_ite star, star_one, star_zero, ite_mul,
            one_mul, zero_mul] at h1
          rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)] at h1
          rw [h1, Matrix.one_apply_ne]
          intro e
          exact ha (e ▸ hj0)
        intro S
        induction S using Finset.induction with
        | empty =>
            intro _
            refine ⟨1, one_mem _, ?_, ?_, by simp, ?_⟩
            · rw [star_one, Finset.card_empty, Nat.zero_mul]
              exact hP1
            · simpa using hfix
            · simpa using hrow
        | insert i S hi ihS =>
            intro hS
            obtain ⟨G, hG, hPG, hfx, hz, hout⟩ :=
              ihS (fun a ha => hS (Finset.mem_insert_of_mem ha))
            have hiR := Finset.mem_erase.mp (hS (Finset.mem_insert_self i S))
            have hne : j0 ≠ i := hiR.1.symm
            obtain ⟨M, hM, hMz⟩ := givens ((G * U) j0 j0) ((G * U) i j0)
            have hT := tl_unitary j0 i hne M hM
            refine ⟨tl j0 i M * G, mul_mem hT hG, ?_, ?_, ?_, ?_⟩
            · rw [star_mul, tl_star j0 i hne]
              have := hPm _ _ _ _ hPG (hPtl j0 i hne (star M) (Unitary.star_mem hM))
              refine hPmono _ _ _ this ?_
              rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
              omega
            · intro j hj a
              rw [Matrix.mul_assoc, tl_mul_apply j0 i hne]
              have hj0j : j0 ≠ j := fun e => hj (e ▸ hj0)
              have hij : i ≠ j := fun e => hj (e ▸ hiR.2)
              rw [hfx j hj j0, hfx j hj i, if_neg hj0j, if_neg hij]
              split_ifs with h1 h2' h3 h4
              all_goals first
                | (exfalso; subst_vars; contradiction)
                | simp [hfx j hj a, *]
            · intro a ha
              rw [Matrix.mul_assoc, tl_mul_apply j0 i hne]
              rcases Finset.mem_insert.mp ha with h | h
              · rw [h, if_neg hne.symm, if_pos rfl]
                exact hMz
              · have haj : a ≠ j0 := (Finset.mem_erase.mp (hS ha)).1
                have hai : a ≠ i := fun e => hi (e ▸ h)
                rw [if_neg haj, if_neg hai]
                exact hz a h
            · intro a ha
              rw [Matrix.mul_assoc, tl_mul_apply j0 i hne]
              have haj : a ≠ j0 := fun e => ha (e ▸ hj0)
              have hai : a ≠ i := fun e => ha (e ▸ hiR.2)
              rw [if_neg haj, if_neg hai]
              exact hout a ha
      obtain ⟨G, hG, hPG, hfx, hz, hout⟩ := clear (R.erase j0) subset_rfl
      set U1 := G * U with hU1
      have hU1u : U1 ∈ Matrix.unitaryGroup ι ℂ := mul_mem hG hU
      have hcol : ∀ a, a ≠ j0 → U1 a j0 = 0 := by
        intro a ha
        by_cases h : a ∈ R
        · exact hz a (Finset.mem_erase.mpr ⟨ha, h⟩)
        · exact hout a h
      set lam := U1 j0 j0 with hlam
      have hlam1 : star lam * lam = 1 := by
        have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU1u) j0) j0
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j0] at h1
        · exact h1
        · intro c _ hc
          rw [hcol c hc, mul_zero]
        · simp
      -- a phase on `j0`
      obtain ⟨i1, hi1⟩ := Fintype.exists_ne_of_one_lt_card h2 j0
      have hne : j0 ≠ i1 := hi1.symm
      set Ph : Matrix Bool Bool ℂ := Matrix.diagonal fun b => if b then 1 else star lam with hPh
      have hPhu : Ph ∈ Matrix.unitaryGroup Bool ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, hPh, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext b
        cases b
        · simpa using hlam1
        · simp
      set T := tl j0 i1 Ph with hT
      have hTu : T ∈ Matrix.unitaryGroup ι ℂ := tl_unitary j0 i1 hne Ph hPhu
      set U2 := T * U1 with hU2
      have hU2u : U2 ∈ Matrix.unitaryGroup ι ℂ := mul_mem hTu hU1u
      have hPh00 : Ph false false = star lam := by simp [hPh]
      have hPh01 : Ph false true = 0 := by simp [hPh]
      have hPh10 : Ph true false = 0 := by simp [hPh]
      have hPh11 : Ph true true = 1 := by simp [hPh]
      have hU2fix : ∀ j, j ∉ R.erase j0 → ∀ a, U2 a j = if a = j then 1 else 0 := by
        intro j hj a
        rw [hU2, hT, tl_mul_apply j0 i1 hne, hPh00, hPh01, hPh10, hPh11]
        by_cases hjj : j = j0
        · subst hjj
          rw [← hlam, hcol i1 hi1]
          by_cases ha : a = j
          · rw [if_pos ha, if_pos ha, mul_zero, add_zero, hlam1]
          · rw [if_neg ha, if_neg ha]
            split_ifs with h
            · ring
            · exact hcol a ha
        · have hjR : j ∉ R := fun h => hj (Finset.mem_erase.mpr ⟨hjj, h⟩)
          have hj0j : j0 ≠ j := Ne.symm hjj
          rw [hfx j hjR j0, hfx j hjR i1, hfx j hjR a, if_neg hj0j]
          by_cases ha : a = j0
          · have haj : a ≠ j := ha ▸ hj0j
            rw [if_pos ha, if_neg haj, mul_zero, zero_mul, add_zero]
          · rw [if_neg ha]
            by_cases ha1 : a = i1
            · rw [if_pos ha1, ha1, zero_mul, one_mul, zero_add]
            · rw [if_neg ha1]
      have hrec := ih (R.erase j0) (by rw [Finset.card_erase_of_mem hj0]; omega) U2 hU2u hU2fix
      have hUe : U = star G * (star T * U2) := by
        rw [hU2, hU1, ← Matrix.mul_assoc (star T), Matrix.mem_unitaryGroup_iff'.mp hTu,
          Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hG, Matrix.one_mul]
      have hPT : P D (star T) := by
        rw [hT, tl_star j0 i1 hne]
        exact hPtl j0 i1 hne _ (Unitary.star_mem hPhu)
      rw [hUe]
      refine hPmono _ _ _ (hPm _ _ _ _ hPG (hPm _ _ _ _ hPT hrec)) ?_
      have hSc : (R.erase j0).card ≤ Fintype.card ι := Finset.card_le_univ _
      have h1 : (R.erase j0).card * D + D ≤ (Fintype.card ι + 1) * D := by
        rw [Nat.succ_mul]
        exact Nat.add_le_add (Nat.mul_le_mul hSc le_rfl) le_rfl
      have e2 : (k + 1) * ((Fintype.card ι + 1) * D) =
          k * ((Fintype.card ι + 1) * D) + (Fintype.card ι + 1) * D := Nat.succ_mul _ _
      omega

end QR

/-! ### Assembly -/

lemma emb_impl (f : Fin 3 ↪ W) (u : Matrix J J ℂ) (hu : u ∈ Matrix.unitaryGroup J ℂ) :
    Impl (8 * (9 * 95)) (emb f u) := by
  have hJ : Fintype.card J = 8 := by simp
  have h := qr (fun d (U : Matrix J J ℂ) => Impl d (emb f U)) 95
    (by rw [emb_one]; exact Impl.one)
    (fun d e U V hU hV => by rw [emb_mul]; exact hU.mul hV)
    (fun d e U hU h => hU.mono h)
    (fun x y hxy M hM => tl_impl f x y hxy M hM) (by rw [hJ]; norm_num) Finset.univ u hu
    (fun j hj => absurd (Finset.mem_univ j) hj)
  rwa [Finset.card_univ, hJ] at h

/-- Exact synthesis of a 3-local unitary by a constant-depth circuit of one- and two-qubit gates,
without extra ancillas. -/
theorem three_qubit_synthesis :
    ∃ c : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (S : Finset W), S.card ≤ 3 →
      ∀ U : Matrix (W → Bool) (W → Bool) ℂ, U ∈ Matrix.unitaryGroup (W → Bool) ℂ →
      (∀ x y : W → Bool, (∃ i, i ∉ S ∧ x i ≠ y i) → U x y = 0) →
      (∀ x y x' y' : W → Bool, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
        (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → U x y = U x' y') →
      ∃ C : ConstDepthUnitary.Circuit W, C.IsStandard ∧ C.depth ≤ c ∧ C.matrix = U := by
  refine ⟨8 * (9 * 95), ?_⟩
  intro W _ _ _ S hS U hU h1 h2
  show Impl (8 * (9 * 95)) U
  by_cases hW : 3 ≤ Fintype.card W
  · obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hS hW
    let eT : Fin 3 ≃ T := (finCongr hT.symm).trans T.equivFin.symm
    let f : Fin 3 ↪ W := eT.toEmbedding.trans (Function.Embedding.subtype _)
    have hrange : Set.range f = (T : Set W) := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact (eT k).2
      · intro hw
        refine ⟨eT.symm ⟨w, hw⟩, ?_⟩
        show ((eT (eT.symm ⟨w, hw⟩)) : W) = w
        rw [Equiv.apply_symm_apply]
    have hnot : ∀ w, w ∉ Set.range f → w ∉ S := fun w hw hwS =>
      hw (by rw [hrange]; exact hST hwS)
    let ext0 : J → (W → Bool) := fun a => (split f).symm (a, fun _ => false)
    have hext_f : ∀ a k, ext0 a (f k) = a k := by
      intro a k
      have := split_fst f (ext0 a) k
      simp only [ext0, Equiv.apply_symm_apply] at this
      exact this.symm
    have hext_n : ∀ a w, w ∉ Set.range f → ext0 a w = false := by
      intro a w hw
      have := split_snd f (ext0 a) ⟨w, hw⟩
      simp only [ext0, Equiv.apply_symm_apply] at this
      exact this.symm
    have hext_inj : Function.Injective ext0 := fun a b h => by
      funext k
      rw [← hext_f a k, ← hext_f b k, h]
    have hext_surj : ∀ z : W → Bool, (∀ w, w ∉ Set.range f → z w = false) → ∃ a, ext0 a = z := by
      intro z hz
      refine ⟨fun k => z (f k), funext fun w => ?_⟩
      by_cases hw : w ∈ Set.range f
      · obtain ⟨k, rfl⟩ := hw
        rw [hext_f]
      · rw [hext_n _ _ hw, hz w hw]
    set u : Matrix J J ℂ := Matrix.of fun a b => U (ext0 a) (ext0 b) with hu
    have hUe : U = emb f u := by
      ext x y
      rw [emb_apply]
      split_ifs with h
      · show U x y = U (ext0 fun k => x (f k)) (ext0 fun k => y (f k))
        set x' := ext0 fun k => x (f k) with hx'
        set y' := ext0 fun k => y (f k) with hy'
        have hin : ∀ i, i ∈ Set.range f → x i = x' i ∧ y i = y' i := by
          rintro i ⟨k, rfl⟩
          rw [hx', hy', hext_f, hext_f]
          exact ⟨rfl, rfl⟩
        by_cases hxy : ∀ i, i ∉ S → x i = y i
        · refine h2 _ _ _ _ (fun i hi => hin i (by rw [hrange]; exact hST hi)) hxy (fun i hi => ?_)
          by_cases hir : i ∈ Set.range f
          · rw [← (hin i hir).1, ← (hin i hir).2, hxy i hi]
          · rw [hx', hy', hext_n _ i hir, hext_n _ i hir]
        · push Not at hxy
          obtain ⟨i, hi, hne⟩ := hxy
          have hir : i ∈ Set.range f := by
            by_contra hc
            exact hne (h i hc)
          rw [h1 x y ⟨i, hi, hne⟩, h1 x' y' ⟨i, hi, ?_⟩]
          rwa [← (hin i hir).1, ← (hin i hir).2]
      · push Not at h
        obtain ⟨i, hi, hne⟩ := h
        exact h1 x y ⟨i, hnot i hi, hne⟩
    have huu : u ∈ Matrix.unitaryGroup J ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext a b
      have h3 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) (ext0 a)) (ext0 b)
      rw [Matrix.mul_apply] at h3 ⊢
      have h4 : (1 : Matrix J J ℂ) a b = (1 : Matrix (W → Bool) (W → Bool) ℂ) (ext0 a) (ext0 b) := by
        simp only [Matrix.one_apply, hext_inj.eq_iff]
      rw [h4, ← h3]
      refine Finset.sum_of_injOn ext0 hext_inj.injOn (fun _ _ => Finset.mem_univ _)
        (fun z _ hz => ?_) (fun _ _ => rfl)
      have : U (ext0 a) z = 0 := by
        apply h1
        by_contra hc
        push Not at hc
        obtain ⟨c, hc'⟩ := hext_surj z (fun w hw => by
          rw [← hc w (hnot w hw), hext_n _ _ hw])
        exact hz ⟨c, Finset.mem_coe.mpr (Finset.mem_univ _), hc'⟩
      rw [this, zero_mul]
    rw [hUe]
    exact emb_impl f u huu
  · have hpos : 0 < Fintype.card W := Fintype.card_pos
    have h12 : Fintype.card W = 1 ∨ Fintype.card W = 2 := by omega
    refine Impl.mono (d := 1) ?_ (by norm_num)
    rcases h12 with h | h
    · obtain ⟨q, hq⟩ := Fintype.card_eq_one_iff.mp h
      let E : (W → Bool) ≃ Bool :=
        { toFun := fun x => x q
          invFun := fun b _ => b
          left_inv := fun x => funext fun w => by rw [hq w]
          right_inv := fun _ => rfl }
      have hv : U.submatrix E.symm E.symm ∈ Matrix.unitaryGroup Bool ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
          ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU,
          Matrix.submatrix_one_equiv]
      have : U = (Gate.one q ⟨_, hv⟩).matrix := by
        ext x y
        show U x y = if (∀ w, w ≠ q → x w = y w) then
          U (E.symm (x q)) (E.symm (y q)) else 0
        rw [if_pos (fun w hw => absurd (hq w) hw)]
        have e1 : E.symm (x q) = x := E.symm_apply_apply x
        have e2 : E.symm (y q) = y := E.symm_apply_apply y
        rw [e1, e2]
      rw [this]
      exact Impl.gate _ trivial
    · obtain ⟨p, q, hpq, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans h)
      have hw : ∀ w : W, w = p ∨ w = q := fun w => by
        have : w ∈ ({p, q} : Finset W) := huniv ▸ Finset.mem_univ w
        simpa using this
      let E : (W → Bool) ≃ Bool × Bool :=
        { toFun := fun x => (x p, x q)
          invFun := fun b w => if w = p then b.1 else b.2
          left_inv := fun x => funext fun w => by
            show (if w = p then x p else x q) = x w
            rcases hw w with h | h
            · rw [if_pos h, h]
            · rw [if_neg (h ▸ hpq.symm), h]
          right_inv := fun b => by
            show ((if p = p then b.1 else b.2), (if q = p then b.1 else b.2)) = b
            rw [if_pos rfl, if_neg hpq.symm] }
      have hv : U.submatrix E.symm E.symm ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
          ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU,
          Matrix.submatrix_one_equiv]
      have : U = (Gate.two p q hpq ⟨_, hv⟩).matrix := by
        ext x y
        show U x y = if (∀ w, w ≠ p → w ≠ q → x w = y w) then
          U (E.symm (x p, x q)) (E.symm (y p, y q)) else 0
        rw [if_pos (fun w h1 h2 => absurd (hw w) (by tauto))]
        have e1 : E.symm (x p, x q) = x := E.symm_apply_apply x
        have e2 : E.symm (y p, y q) = y := E.symm_apply_apply y
        rw [e1, e2]
      rw [this]
      exact Impl.gate _ trivial

end QuantumHMMR.Dev.T14Y
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory Polynomial
open scoped Matrix ENNReal ComplexConjugate ComplexOrder

namespace QuantumHMMR.Dev.T14

/-- A finite left-invariant measure on a compact group is right invariant. -/
lemma map_mul_right_of_compact {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (g : G) : Measure.map (· * g) μ = μ := by
  have : IsProbabilityMeasure (Measure.map (· * g) μ) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace (Measure.map (· * g) μ) μ
  have h1 := congrArg (fun m : Measure G => m Set.univ) h
  simp only [Measure.smul_apply, measure_univ] at h1
  have hc : Measure.haarScalarFactor (Measure.map (· * g) μ) μ = 1 := by
    have : ((Measure.haarScalarFactor (Measure.map (· * g) μ) μ : NNReal) : ℝ≥0∞) = 1 := by
      rw [h1]
      simp [ENNReal.smul_def]
    exact_mod_cast this
  rw [h, hc, one_smul]

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable

local instance qmatBorel (n : ℕ) : BorelSpace (QMat n) := ⟨rfl⟩

variable {n : ℕ}

noncomputable abbrev plus (n : ℕ) : EuclideanSpace ℂ (Qubits n) := uniformState (Qubits n)

lemma act_one' (ψ : EuclideanSpace ℂ (Qubits n)) : act (1 : QMat n) ψ = ψ := by
  simp [act]

lemma act_mul' (A B : QMat n) (ψ : EuclideanSpace ℂ (Qubits n)) :
    act (A * B) ψ = act A (act B ψ) := by
  simp [act, Matrix.mulVec_mulVec]

/-! ### The Haar law of the stabilizer of `|+ⁿ⟩` -/

lemma unitary_isCompact (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Qubits n) ℂ : Set (QMat n)) := by
  open scoped Matrix.Norms.Elementwise in
  have hc : IsClosed (Matrix.unitaryGroup (Qubits n) ℂ : Set (QMat n)) := isClosed_unitary
  open scoped Matrix.Norms.Elementwise in
  refine (isCompact_closedBall (0 : QMat n) 1).of_isClosed_subset hc ?_
  intro U hU
  simpa [Metric.mem_closedBall, dist_zero_right] using entrywise_sup_norm_bound_of_unitary hU

instance unitaryCompactQ (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Qubits n) ℂ) :=
  isCompact_iff_compactSpace.mp (unitary_isCompact n)

def Stab (n : ℕ) : Subgroup (Matrix.unitaryGroup (Qubits n) ℂ) where
  carrier := {u | act (u : QMat n) (plus n) = plus n}
  one_mem' := act_one' _
  mul_mem' := by
    intro a b ha hb
    show act ((a : QMat n) * (b : QMat n)) (plus n) = plus n
    rw [act_mul', show act (b : QMat n) (plus n) = plus n from hb]
    exact ha
  inv_mem' := by
    intro a ha
    show act ((a⁻¹ : Matrix.unitaryGroup (Qubits n) ℂ) : QMat n) (plus n) = plus n
    conv_lhs => rw [← show act (a : QMat n) (plus n) = plus n from ha]
    rw [← act_mul', show ((a⁻¹ : Matrix.unitaryGroup (Qubits n) ℂ) : QMat n) * (a : QMat n) = 1 from
      congrArg Subtype.val (inv_mul_cancel a), act_one']

lemma continuous_act (ψ : EuclideanSpace ℂ (Qubits n)) :
    Continuous (fun A : QMat n => act A ψ) := by
  unfold act
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact Continuous.matrix_mulVec continuous_id continuous_const

lemma Stab_isClosed (n : ℕ) : IsClosed (Stab n : Set (Matrix.unitaryGroup (Qubits n) ℂ)) :=
  isClosed_eq ((continuous_act (plus n)).comp continuous_subtype_val) continuous_const

lemma exists_stab_haar (n : ℕ) : ∃ β : Measure (QMat n), IsProbabilityMeasure β ∧
    (∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧ act B (plus n) = plus n) ∧
    (∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ → act V (plus n) = plus n →
      Measure.map (fun B => V * B) β = β) ∧
    (∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ → act V (plus n) = plus n →
      Measure.map (fun B => B * V) β = β) := by
  haveI : CompactSpace (Stab n) :=
    isCompact_iff_compactSpace.mp (Stab_isClosed n).isCompact
  letI : MeasurableSpace (Stab n) := borel _
  haveI : BorelSpace (Stab n) := ⟨rfl⟩
  let μ : Measure (Stab n) :=
    Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have hμ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let f : Stab n → QMat n := fun u => ((u : Matrix.unitaryGroup (Qubits n) ℂ) : QMat n)
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  refine ⟨μ.map f, Measure.isProbabilityMeasure_map hf.measurable.aemeasurable, ?_, ?_, ?_⟩
  · have hS : IsClosed {B : QMat n | B ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
        act B (plus n) = plus n} :=
      IsClosed.inter (unitary_isCompact n).isClosed
        (isClosed_eq (continuous_act (plus n)) continuous_const)
    rw [ae_map_iff hf.measurable.aemeasurable]
    · exact Filter.Eventually.of_forall fun u => ⟨(u : Matrix.unitaryGroup (Qubits n) ℂ).2, u.2⟩
    · exact hS.measurableSet
  · intro V hV hVp
    let v : Stab n := ⟨⟨V, hV⟩, hVp⟩
    have hmulV : Measurable (fun B : QMat n => V * B) :=
      (continuous_const.matrix_mul continuous_id).measurable
    rw [Measure.map_map hmulV hf.measurable]
    have h : (fun B : QMat n => V * B) ∘ f = f ∘ (fun u => v * u) := rfl
    rw [h, ← Measure.map_map hf.measurable (measurable_const_mul v), map_mul_left_eq_self μ v]
  · intro V hV hVp
    let v : Stab n := ⟨⟨V, hV⟩, hVp⟩
    have hmulV : Measurable (fun B : QMat n => B * V) :=
      (continuous_id.matrix_mul continuous_const).measurable
    rw [Measure.map_map hmulV hf.measurable]
    have h : (fun B : QMat n => B * V) ∘ f = f ∘ (fun u => u * v) := rfl
    rw [h, ← Measure.map_map hf.measurable (measurable_mul_const v)]
    have : μ.IsHaarMeasure := by
      dsimp only [μ]
      infer_instance
    rw [map_mul_right_of_compact μ v]

/-! ### Integrability on the unitary group -/

lemma integrable_of_unitary (μ : Measure (QMat n)) [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (g : QMat n → ℝ) (hg : Continuous g) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := (unitary_isCompact n).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (h.mono fun U hU => hC U hU)

lemma continuous_accept (C : CopyTest n) :
    Continuous (fun U : QMat n => C.accept (act U (plus n))) := by
  have h1 : Continuous (fun ψ : EuclideanSpace ℂ (Qubits n) =>
      copiesInputState n C.K C.w ψ) := by
    unfold copiesInputState
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun z => ?_)
    split_ifs
    · exact continuous_finsetProd _ fun i _ => PiLp.continuous_apply 2 _ _
    · exact continuous_const
  have h2 : Continuous (fun U : QMat n =>
      act C.unitary (copiesInputState n C.K C.w (act U (plus n)))) := by
    have hb := h1.comp (continuous_act (plus n))
    unfold act at hb ⊢
    refine (PiLp.continuous_toLp 2 _).comp ?_
    exact Continuous.matrix_mulVec continuous_const ((PiLp.continuous_ofLp 2 _).comp hb)
  unfold CopyTest.accept probEvent prob
  refine continuous_finsetSum _ fun z _ => ?_
  exact ((Continuous.inner continuous_const h2).norm).pow 2

/-! ### Averages of left translates -/

noncomputable def mix {ι : Type} [Fintype ι] (F : ι → QMat n) (β : Measure (QMat n)) :
    Measure (QMat n) :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ a, Measure.map (fun B => F a * B) β

variable {ι : Type} [Fintype ι] [Nonempty ι]

lemma meas_mul (V : QMat n) : Measurable (fun B : QMat n => V * B) :=
  (continuous_const.matrix_mul continuous_id).measurable

lemma mix_prob (F : ι → QMat n) (β : Measure (QMat n)) [IsProbabilityMeasure β] :
    IsProbabilityMeasure (mix F β) := by
  constructor
  have h : ∀ a, Measure.map (fun B => F a * B) β Set.univ = 1 := fun a => by
    rw [Measure.map_apply (meas_mul (F a)) MeasurableSet.univ]
    simp
  simp only [mix, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, h,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _)

lemma mix_ae (F : ι → QMat n) (hF : ∀ a, F a * F a = 1) (β : Measure (QMat n))
    (p : QMat n → Prop) (h : ∀ a, ∀ᵐ B ∂β, p (F a * B)) : ∀ᵐ U ∂mix F β, p U := by
  have hemb : ∀ a, MeasurableEmbedding (fun B : QMat n => F a * B) := by
    intro a
    let e : QMat n ≃ₜ QMat n :=
      { toFun := fun B => F a * B
        invFun := fun B => F a * B
        left_inv := fun B => by simp [← mul_assoc, hF a]
        right_inv := fun B => by simp [← mul_assoc, hF a]
        continuous_toFun := continuous_const.matrix_mul continuous_id
        continuous_invFun := continuous_const.matrix_mul continuous_id }
    exact e.measurableEmbedding
  unfold mix
  apply Measure.ae_smul_measure
  have h' : ∀ a, ∀ᵐ U ∂Measure.map (fun B => F a * B) β, p U :=
    fun a => (hemb a).ae_map_iff.mpr (h a)
  rw [ae_iff, Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun a _ => ae_iff.mp (h' a)

lemma mix_ae_unitary (F : ι → QMat n) (hF : ∀ a, F a * F a = 1)
    (hFu : ∀ a, F a ∈ Matrix.unitaryGroup (Qubits n) ℂ) (β : Measure (QMat n))
    (hβ : ∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    ∀ᵐ U ∂mix F β, U ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
  mix_ae F hF β _ fun a => hβ.mono fun _ hB => mul_mem (hFu a) hB

lemma mix_integral (F : ι → QMat n) (hFu : ∀ a, F a ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (β : Measure (QMat n)) [IsProbabilityMeasure β]
    (hβ : ∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (g : QMat n → ℝ) (hg : Continuous g) :
    ∫ U, g U ∂mix F β = (Fintype.card ι : ℝ)⁻¹ * ∑ a, ∫ B, g (F a * B) ∂β := by
  unfold mix
  rw [integral_smul_measure, integral_finsetSum_measure]
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_map (meas_mul (F a)).aemeasurable hg.aestronglyMeasurable]
  · intro a _
    rw [integrable_map_measure hg.aestronglyMeasurable (meas_mul (F a)).aemeasurable]
    exact integrable_of_unitary β hβ _ (hg.comp (continuous_const.matrix_mul continuous_id))

/-! ### From moment closeness to acceptance closeness -/

lemma entry_le_traceNorm {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℂ) (x y : κ) :
    ‖L x y‖ ≤ traceNorm L := by
  have hH : (Lᴴ * L).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self L
  have hP : (Lᴴ * L).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self L
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hP.eigenvalues_nonneg i
  have htr : (cfc Real.sqrt (Lᴴ * L)).trace.re = ∑ i, Real.sqrt (hH.eigenvalues i) := by
    rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
    simp
  have hsq : ∑ i, hH.eigenvalues i = ∑ a, ∑ b, ‖L a b‖ ^ 2 := by
    have h1 := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    have h2 : (Lᴴ * L).trace.re = ∑ b, ∑ a, ‖L a b‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [h2, Finset.sum_comm] at h1
    rw [h1]
    simp
  have hT : 0 ≤ ∑ i, Real.sqrt (hH.eigenvalues i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hle : ‖L x y‖ ^ 2 ≤ (∑ i, Real.sqrt (hH.eigenvalues i)) ^ 2 := by
    calc ‖L x y‖ ^ 2 ≤ ∑ b, ‖L x b‖ ^ 2 :=
          Finset.single_le_sum (f := fun b => ‖L x b‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ y)
      _ ≤ ∑ a, ∑ b, ‖L a b‖ ^ 2 :=
          Finset.single_le_sum (f := fun a => ∑ b, ‖L a b‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x)
      _ = ∑ i, (Real.sqrt (hH.eigenvalues i)) ^ 2 := by
          rw [← hsq]
          exact Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (hnn i)).symm
      _ ≤ (∑ i, Real.sqrt (hH.eigenvalues i)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _
  unfold traceNorm
  rw [htr]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT two_ne_zero).mp hle

lemma card_index (n t : ℕ) :
    Fintype.card ((Fin t → Qubits n) × (Fin t → Qubits n)) = 2 ^ (2 * n * t) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

lemma accept_close {t : ℕ} (alg : AdaptiveAlg n t)
    (M : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ) (hM : IsEffect M)
    (ν₁ ν₂ : Measure (QMat n)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h1 : ∀ᵐ U ∂ν₁, U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (h2 : ∀ᵐ U ∂ν₂, U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (η : ℝ) (hη : 0 ≤ η)
    (hd : ∀ i j, ‖balancedUnitaryMoment ν₁ t i j - balancedUnitaryMoment ν₂ t i j‖ ≤ η) :
    |∫ U, acceptProb alg M U ∂ν₁ - ∫ U, acceptProb alg M U ∂ν₂| ≤ 2 ^ (6 * n * t) * η := by
  obtain ⟨Λ, hΛ, htn⟩ := QuantumHMMR.lemma_4_1 n t alg M hM
  have e1 := hΛ ν₁ inferInstance h1
  have e2 := hΛ ν₂ inferInstance h2
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, e1, e2,
    ← Matrix.trace_sub, ← Matrix.mul_sub]
  set Δ := balancedUnitaryMoment ν₁ t - balancedUnitaryMoment ν₂ t with hΔ
  have hΔle : ∀ i j, ‖Δ i j‖ ≤ η := fun i j => hd i j
  have hΛle : ∀ i j, ‖Λ i j‖ ≤ ((2 : ℝ) ^ n) ^ (2 * t) := fun i j =>
    (entry_le_traceNorm Λ i j).trans htn
  have hb : ‖(Λᴴ * Δ).trace‖ ≤ ∑ _x : (Fin t → Qubits n) × (Fin t → Qubits n),
      ∑ _y : (Fin t → Qubits n) × (Fin t → Qubits n), ((2 : ℝ) ^ n) ^ (2 * t) * η := by
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
    exact mul_le_mul (hΛle _ _) (hΔle _ _) (norm_nonneg _) (by positivity)
  refine hb.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, card_index, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [← pow_mul]
  rw [show 6 * n * t = 2 * n * t + 2 * n * t + n * (2 * t) by ring, pow_add, pow_add]
  ring

lemma moment_mix (d : ι → Qubits n → ℂ) (hd : ∀ a x, ‖d a x‖ = 1)
    (hFu : ∀ a, Matrix.diagonal (d a) ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (β : Measure (QMat n)) [IsProbabilityMeasure β]
    (hβ : ∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ) (t : ℕ)
    (x y : (Fin t → Qubits n) × (Fin t → Qubits n)) :
    balancedUnitaryMoment (mix (fun a => Matrix.diagonal (d a)) β) t x y =
      ((Fintype.card ι : ℂ)⁻¹ * ∑ a, (∏ j, d a (x.1 j)) * conj (∏ j, d a (x.2 j))) *
        balancedUnitaryMoment β t x y := by
  set g : QMat n → ℂ := fun U =>
    qubitTensorPower t U x.1 y.1 * conj (qubitTensorPower t U x.2 y.2) with hg
  have hc : Continuous g := by
    have hq : ∀ a b : Fin t → Qubits n, Continuous (fun U : QMat n => qubitTensorPower t U a b) :=
      fun a b => continuous_finsetProd _ fun j _ => (continuous_apply _).comp (continuous_apply _)
    exact (hq _ _).mul (Complex.continuous_conj.comp (hq _ _))
  have hint : ∀ μ : Measure (QMat n), IsFiniteMeasure μ →
      (∀ᵐ U ∂μ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ) → Integrable g μ := by
    intro μ _ h
    obtain ⟨C, hC⟩ := (unitary_isCompact n).exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable C (h.mono fun U hU => hC U hU)
  have hmul : ∀ (a : ι) (B : QMat n), g (Matrix.diagonal (d a) * B) =
      ((∏ j, d a (x.1 j)) * conj (∏ j, d a (x.2 j))) * g B := by
    intro a B
    simp only [hg, qubitTensorPower, Matrix.diagonal_mul, Finset.prod_mul_distrib, map_mul]
    ring
  show ∫ U, g U ∂mix (fun a => Matrix.diagonal (d a)) β = _ * ∫ U, g U ∂β
  unfold mix
  rw [integral_smul_measure, integral_finsetSum_measure]
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_map (meas_mul _).aemeasurable hc.aestronglyMeasurable]
    simp only [hmul]
    rw [integral_const_mul]
  · intro a _
    rw [integrable_map_measure hc.aestronglyMeasurable (meas_mul _).aemeasurable]
    have : g ∘ (fun B => Matrix.diagonal (d a) * B) =
        fun B => ((∏ j, d a (x.1 j)) * conj (∏ j, d a (x.2 j))) * g B := funext (hmul a)
    rw [this]
    exact (hint β inferInstance hβ).const_mul _

lemma moment_mix_close (d : ι → Qubits n → ℂ) (hd : ∀ a x, ‖d a x‖ = 1)
    (hFu : ∀ a, Matrix.diagonal (d a) ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (β β' : Measure (QMat n)) [IsProbabilityMeasure β] [IsProbabilityMeasure β']
    (hβ : ∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (hβ' : ∀ᵐ B ∂β', B ∈ Matrix.unitaryGroup (Qubits n) ℂ) (t : ℕ) (η : ℝ)
    (hc : ∀ i j, ‖balancedUnitaryMoment β' t i j - balancedUnitaryMoment β t i j‖ ≤ η)
    (x y : (Fin t → Qubits n) × (Fin t → Qubits n)) :
    ‖balancedUnitaryMoment (mix (fun a => Matrix.diagonal (d a)) β') t x y -
      balancedUnitaryMoment (mix (fun a => Matrix.diagonal (d a)) β) t x y‖ ≤ η := by
  rw [moment_mix d hd hFu β' hβ', moment_mix d hd hFu β hβ, ← mul_sub, norm_mul]
  have h1 : ‖(Fintype.card ι : ℂ)⁻¹ * ∑ a, (∏ j, d a (x.1 j)) * conj (∏ j, d a (x.2 j))‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have : ‖∑ a, (∏ j, d a (x.1 j)) * conj (∏ j, d a (x.2 j))‖ ≤ (Fintype.card ι : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_prod, hd]
    have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact this
  calc _ ≤ 1 * η := mul_le_mul h1 (hc x y) (norm_nonneg _) zero_le_one
    _ = η := one_mul _

/-! ### Circuits -/

open ConstDepthUnitary

lemma circuit_matrix_append {W : Type} [Fintype W] [DecidableEq W] (C1 C2 : Circuit W) :
    Circuit.matrix (C1 ++ C2) = Circuit.matrix C2 * Circuit.matrix C1 := by
  induction C1 with
  | nil => simp [Circuit.matrix]
  | cons l ls ih => simp [Circuit.matrix, ih, mul_assoc]

noncomputable def lift (w : ℕ) (G : QMat n) :
    Matrix (Fin n ⊕ Fin w → Bool) (Fin n ⊕ Fin w → Bool) ℂ :=
  Matrix.of fun x y =>
    if (fun a => x (Sum.inr a)) = (fun a => y (Sum.inr a)) then
      G (fun s => x (Sum.inl s)) (fun s => y (Sum.inl s)) else 0

lemma lift_unitary (w : ℕ) (G : QMat n) (hG : G ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    lift w G ∈ Matrix.unitaryGroup (Fin n ⊕ Fin w → Bool) ℂ := by
  let e : (Fin n ⊕ Fin w → Bool) ≃ (Fin n → Bool) × (Fin w → Bool) :=
    Equiv.sumArrowEquivProdArrow _ _ _
  have h : lift w G = (Matrix.kroneckerMap (· * ·) G (1 : Matrix (Fin w → Bool) (Fin w → Bool) ℂ)).submatrix e e := by
    ext x y
    simp only [lift, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rfl
  rw [Matrix.mem_unitaryGroup_iff] at hG ⊢
  rw [h, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.star_eq_conjTranspose, hG,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma sum_inl_inr_ext {w : ℕ} (z : Fin n ⊕ Fin w → Bool) (x : Fin n → Bool) :
    ((fun s => z (Sum.inl s)) = x ∧ ∀ a, z (Sum.inr a) = false) ↔
      z = Sum.elim x (fun _ => false) := by
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    cases i with
    | inl s => exact congrFun h1 s
    | inr a => exact h2 a
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

lemma lift_ancEmbed (w : ℕ) (G : QMat n) :
    lift w G * ancEmbed (Fin n) (Fin w) = ancEmbed (Fin n) (Fin w) * G := by
  ext y x
  have hL : (lift w G * ancEmbed (Fin n) (Fin w)) y x = lift w G y (Sum.elim x fun _ => false) := by
    simp only [Matrix.mul_apply, ancEmbed, Matrix.of_apply, sum_inl_inr_ext, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ]
    simp
  rw [hL]
  simp only [Matrix.mul_apply, ancEmbed, Matrix.of_apply, ite_mul, one_mul, zero_mul, lift,
    Sum.elim_inl, Sum.elim_inr]
  by_cases h : ∀ a, y (Sum.inr a) = false
  · have h' : (fun a => y (Sum.inr a)) = (fun _ => false) := funext h
    simp only [eq_true h, and_true]
    rw [Finset.sum_ite_eq Finset.univ, if_pos (Finset.mem_univ _)]
    exact if_pos h'
  · have h' : ¬ (fun a => y (Sum.inr a)) = (fun _ => false) := fun e => h (fun a => congrFun e a)
    simp [h, h']

/-- The 3-locality predicate of the leaves. -/
def Local {W : Type} (S : Finset W) (U : Matrix (W → Bool) (W → Bool) ℂ) : Prop :=
  (∀ x y : W → Bool, (∃ i, i ∉ S ∧ x i ≠ y i) → U x y = 0) ∧
  (∀ x y x' y' : W → Bool, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
    (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → U x y = U x' y')

lemma lift_local (w : ℕ) (G : QMat n) (S : Finset (Fin n)) (h : Local S G) :
    Local (S.map Function.Embedding.inl) (lift w G) := by
  have hl : ∀ i : Fin n, (Sum.inl i : Fin n ⊕ Fin w) ∈ S.map Function.Embedding.inl ↔ i ∈ S :=
    fun i => by simp
  have hr : ∀ a : Fin w, (Sum.inr a : Fin n ⊕ Fin w) ∉ S.map Function.Embedding.inl :=
    fun a => by simp
  constructor
  · rintro x y ⟨i, hi, hne⟩
    simp only [lift, Matrix.of_apply]
    split_ifs with he
    · cases i with
      | inl s => exact h.1 _ _ ⟨s, fun hs => hi ((hl s).2 hs), hne⟩
      | inr a => exact absurd (congrFun he a) hne
    · rfl
  · intro x y x' y' h1 h2 h3
    have e1 : (fun a => x (Sum.inr a)) = (fun a => y (Sum.inr a)) :=
      funext fun a => h2 _ (hr a)
    have e2 : (fun a => x' (Sum.inr a)) = (fun a => y' (Sum.inr a)) :=
      funext fun a => h3 _ (hr a)
    simp only [lift, Matrix.of_apply, if_pos e1, if_pos e2]
    exact h.2 _ _ _ _ (fun i hi => h1 _ ((hl i).2 hi))
      (fun i hi => h2 _ (fun hc => hi ((hl i).1 hc)))
      (fun i hi => h3 _ (fun hc => hi ((hl i).1 hc)))

lemma word_circuit (c : ℕ)
    (hsyn : ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (S : Finset W), S.card ≤ 3 →
      ∀ U : Matrix (W → Bool) (W → Bool) ℂ, U ∈ Matrix.unitaryGroup (W → Bool) ℂ →
      (∀ x y : W → Bool, (∃ i, i ∉ S ∧ x i ≠ y i) → U x y = 0) →
      (∀ x y x' y' : W → Bool, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
        (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → U x y = U x' y') →
      ∃ C : ConstDepthUnitary.Circuit W, C.IsStandard ∧ C.depth ≤ c ∧ C.matrix = U)
    [Nonempty (Fin n)] (w : ℕ) (l : List (QMat n))
    (hl : ∀ G ∈ l, G ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
      ∃ S : Finset (Fin n), S.card ≤ 3 ∧ Local S G) :
    ∃ C : Circuit (Fin n ⊕ Fin w), C.IsStandard ∧ C.depth ≤ c * l.length ∧
      C.matrix * ancEmbed (Fin n) (Fin w) = ancEmbed (Fin n) (Fin w) * l.prod := by
  induction l with
  | nil =>
      exact ⟨[], by simp [Circuit.IsStandard], by simp [Circuit.depth],
        by simp [Circuit.matrix]⟩
  | cons G rest ih =>
      obtain ⟨C, hs, hdp, hm⟩ := ih (fun H hH => hl H (List.mem_cons_of_mem _ hH))
      obtain ⟨hGu, S, hS, hloc⟩ := hl G List.mem_cons_self
      have hloc' := lift_local w G S hloc
      obtain ⟨CG, hsG, hdG, hmG⟩ := hsyn (Fin n ⊕ Fin w) (S.map Function.Embedding.inl)
        (by simpa using hS) (lift w G) (lift_unitary w G hGu) hloc'.1 hloc'.2
      refine ⟨C ++ CG, ?_, ?_, ?_⟩
      · intro L hL g hg
        rcases List.mem_append.mp hL with h | h
        · exact hs L h g hg
        · exact hsG L h g hg
      · simp only [Circuit.depth, List.length_append, List.length_cons] at *
        rw [Nat.mul_succ]
        omega
      · rw [circuit_matrix_append, hmG, List.prod_cons, Matrix.mul_assoc, hm, ← Matrix.mul_assoc,
          lift_ancEmbed, Matrix.mul_assoc]

/-! ### Arithmetic -/

lemma two_t_le {n t : ℕ} (hn : 64 ≤ n) (ht : (t : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4 - 4)) :
    2 * t ≤ 2 ^ n := by
  have h1 : (2 : ℝ) ^ ((n : ℝ) / 4 - 4) ≤ (2 : ℝ) ^ (((n - 1 : ℕ)) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_sub (by omega)]
    have : (64 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  rw [Real.rpow_natCast] at h1
  have h2 : t ≤ 2 ^ (n - 1) := by exact_mod_cast ht.trans h1
  calc 2 * t ≤ 2 * 2 ^ (n - 1) := by omega
    _ = 2 ^ n := by rw [← pow_succ']; congr 1; omega

lemma walk_error (n t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (2 : ℝ) ^ (6 * n * t) * Real.exp (-((⌈Real.log (1 / ε)⌉₊ + 6 * n * t : ℕ) : ℝ)) ≤ ε := by
  have h2 : (2 : ℝ) ^ (6 * n * t) ≤ Real.exp ((6 * n * t : ℕ) : ℝ) := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (6 * n * t) ≤ (Real.exp 1) ^ (6 * n * t) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  have h3 : Real.exp (-((⌈Real.log (1 / ε)⌉₊ + 6 * n * t : ℕ) : ℝ)) ≤
      ε * Real.exp (-((6 * n * t : ℕ) : ℝ)) := by
    conv_rhs => rw [← Real.exp_log hε, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := Nat.le_ceil (Real.log (1 / ε))
    rw [one_div, Real.log_inv] at this
    rw [one_div, Real.log_inv]
    push_cast
    linarith
  calc _ ≤ Real.exp ((6 * n * t : ℕ) : ℝ) * (ε * Real.exp (-((6 * n * t : ℕ) : ℝ))) :=
        mul_le_mul h2 h3 (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = ε := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end QuantumHMMR.Dev.T14
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 Polynomial ConstDepthUnitary
open scoped Matrix

namespace QuantumHMMR.Dev.T14P

/-! ### Monomial matrices of reversible gates -/

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A reversible gate: flip wire `t` according to a function of two other wires. -/
structure XG (W : Type) where
  t : W
  c1 : W
  c2 : W
  h1 : c1 ≠ t
  h2 : c2 ≠ t
  φ : Bool → Bool → Bool

def XG.run (g : XG W) (y : W → Bool) : W → Bool :=
  Function.update y g.t (xor (y g.t) (g.φ (y g.c1) (y g.c2)))

lemma XG.run_run (g : XG W) (y : W → Bool) : g.run (g.run y) = y := by
  funext w
  unfold XG.run
  by_cases h : w = g.t
  · subst h
    simp [Function.update_of_ne g.h1, Function.update_of_ne g.h2]
  · simp [Function.update_of_ne h]

def run (l : List (XG W)) (y : W → Bool) : W → Bool := l.foldl (fun y g => g.run y) y

lemma run_cons (g : XG W) (l : List (XG W)) (y : W → Bool) : run (g :: l) y = run l (g.run y) :=
  rfl

lemma run_append (l1 l2 : List (XG W)) (y : W → Bool) : run (l1 ++ l2) y = run l2 (run l1 y) := by
  simp [run, List.foldl_append]

lemma run_reverse_run (l : List (XG W)) (y : W → Bool) : run l.reverse (run l y) = y := by
  induction l generalizing y with
  | nil => rfl
  | cons g l ih =>
      rw [List.reverse_cons, run_append, run_cons g l, ih]
      exact g.run_run y

/-- The permutation matrix of a map of basis states. -/
noncomputable def perm (f : (W → Bool) → (W → Bool)) : Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.of fun x y => if x = f y then 1 else 0

lemma perm_mul (f g : (W → Bool) → (W → Bool)) : perm f * perm g = perm (f ∘ g) := by
  ext x y
  simp only [perm, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Function.comp_apply]
  rw [Finset.sum_ite_eq' Finset.univ]
  simp

lemma perm_id : perm (id : (W → Bool) → (W → Bool)) = 1 := by
  ext x y
  simp [perm, Matrix.one_apply]

/-- The 3-locality predicate of the leaves. -/
def Local (S : Finset W) (U : Matrix (W → Bool) (W → Bool) ℂ) : Prop :=
  (∀ x y : W → Bool, (∃ i, i ∉ S ∧ x i ≠ y i) → U x y = 0) ∧
  (∀ x y x' y' : W → Bool, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
    (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → U x y = U x' y')

lemma eq_run_iff (g : XG W) (x y : W → Bool) :
    x = g.run y ↔ (∀ i, i ≠ g.t → x i = y i) ∧ x g.t = xor (y g.t) (g.φ (y g.c1) (y g.c2)) := by
  unfold XG.run
  rw [Function.eq_update_iff, and_comm]

lemma perm_local (g : XG W) : Local {g.t, g.c1, g.c2} (perm g.run) := by
  constructor
  · rintro x y ⟨i, hi, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [perm, Matrix.of_apply]
    rw [if_neg]
    intro h
    exact hne (((eq_run_iff g x y).mp h).1 i hi.1)
  · intro x y x' y' h1 h2 h3
    have key : x = g.run y ↔ x' = g.run y' := by
      rw [eq_run_iff, eq_run_iff]
      have ht := h1 g.t (by simp)
      have hc1 := h1 g.c1 (by simp)
      have hc2 := h1 g.c2 (by simp)
      rw [ht.1, ht.2, hc1.2, hc2.2]
      apply and_congr_left'
      constructor
      · intro _ i hi
        by_cases hs : i ∈ ({g.t, g.c1, g.c2} : Finset W)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with h | h | h
          · exact absurd h hi
          · rename_i hx
            have := hx i (by rw [h]; exact g.h1)
            rw [← (h1 i (by simp [h])).1, ← (h1 i (by simp [h])).2]
            exact this
          · rename_i hx
            have := hx i (by rw [h]; exact g.h2)
            rw [← (h1 i (by simp [h])).1, ← (h1 i (by simp [h])).2]
            exact this
        · exact h3 i hs
      · intro _ i hi
        by_cases hs : i ∈ ({g.t, g.c1, g.c2} : Finset W)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with h | h | h
          · exact absurd h hi
          · rename_i hx
            have := hx i (by rw [h]; exact g.h1)
            rw [(h1 i (by simp [h])).1, (h1 i (by simp [h])).2]
            exact this
          · rename_i hx
            have := hx i (by rw [h]; exact g.h2)
            rw [(h1 i (by simp [h])).1, (h1 i (by simp [h])).2]
            exact this
        · exact h2 i hs
    simp only [perm, Matrix.of_apply, key]

lemma perm_unitary (g : XG W) : perm g.run ∈ Matrix.unitaryGroup (W → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hs : star (perm g.run) = perm g.run := by
    ext x y
    rw [Matrix.star_apply]
    have : (y = g.run x) ↔ (x = g.run y) := by
      constructor
      · intro h; rw [h, g.run_run]
      · intro h; rw [h, g.run_run]
    simp only [perm, Matrix.of_apply, this]
    split_ifs <;> simp
  rw [hs, perm_mul, show g.run ∘ g.run = id from funext g.run_run, perm_id]

/-- The sign gate on wire `z`. -/
noncomputable def zgate (z : W) : Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.diagonal fun y => if y z then -1 else 1

lemma zgate_local (z : W) : Local {z} (zgate z) := by
  constructor
  · rintro x y ⟨i, _, hne⟩
    exact Matrix.diagonal_apply_ne _ fun h => hne (congrFun h i)
  · intro x y x' y' h1 h2 h3
    have hz := h1 z (by simp)
    have key : x = y ↔ x' = y' := by
      constructor
      · intro h
        funext i
        by_cases hi : i ∈ ({z} : Finset W)
        · rw [← (h1 i hi).1, ← (h1 i hi).2, h]
        · exact h3 i hi
      · intro h
        funext i
        by_cases hi : i ∈ ({z} : Finset W)
        · rw [(h1 i hi).1, (h1 i hi).2, h]
        · exact h2 i hi
    simp only [zgate, Matrix.diagonal_apply, key, hz.1]

lemma zgate_unitary (z : W) : zgate z ∈ Matrix.unitaryGroup (W → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, zgate, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma circuit_matrix_append (C1 C2 : Circuit W) :
    Circuit.matrix (C1 ++ C2) = Circuit.matrix C2 * Circuit.matrix C1 := by
  induction C1 with
  | nil => simp [Circuit.matrix]
  | cons l ls ih => simp [Circuit.matrix, ih, mul_assoc]

/-- The conclusion of the synthesis leaf, for one wire set. -/
def Synth (c : ℕ) (W : Type) [Fintype W] [DecidableEq W] : Prop :=
  ∀ S : Finset W, S.card ≤ 3 → ∀ U : Matrix (W → Bool) (W → Bool) ℂ,
    U ∈ Matrix.unitaryGroup (W → Bool) ℂ → Local S U →
    ∃ C : Circuit W, C.IsStandard ∧ C.depth ≤ c ∧ C.matrix = U

def Impl (d : ℕ) (U : Matrix (W → Bool) (W → Bool) ℂ) : Prop :=
  ∃ C : Circuit W, C.IsStandard ∧ C.depth ≤ d ∧ C.matrix = U

lemma Impl.mul {d e : ℕ} {U V : Matrix (W → Bool) (W → Bool) ℂ} (hU : Impl d U) (hV : Impl e V) :
    Impl (e + d) (U * V) := by
  obtain ⟨C, hs, hd, hm⟩ := hU
  obtain ⟨C', hs', hd', hm'⟩ := hV
  refine ⟨C' ++ C, ?_, ?_, ?_⟩
  · intro L hL g hg
    rcases List.mem_append.mp hL with h | h
    · exact hs' L h g hg
    · exact hs L h g hg
  · simp only [Circuit.depth, List.length_append] at *
    omega
  · rw [circuit_matrix_append, hm, hm']

lemma impl_run (c : ℕ) (hc : Synth c W) (l : List (XG W)) : Impl (c * l.length) (perm (run l)) := by
  induction l with
  | nil =>
      refine ⟨[], by simp [Circuit.IsStandard], by simp [Circuit.depth], ?_⟩
      rw [show (run ([] : List (XG W))) = id from rfl, perm_id]
      rfl
  | cons g l ih =>
      have hg : Impl c (perm g.run) :=
        hc _ Finset.card_le_three _ (perm_unitary g) (perm_local g)
      have h := ih.mul hg
      rw [perm_mul] at h
      have e : run (g :: l) = run l ∘ g.run := funext fun y => rfl
      rw [e, List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact h

lemma compute_phase (c : ℕ) (hc : Synth c W) (l : List (XG W)) (z : W) :
    ∃ C : Circuit W, C.IsStandard ∧ C.depth ≤ c * l.length + c + c * l.length ∧
      C.matrix = Matrix.diagonal fun y => if run l y z then (-1 : ℂ) else 1 := by
  have h1 := impl_run c hc l
  have h2 : Impl c (zgate z) := hc {z} (by simp) _ (zgate_unitary z) (zgate_local z)
  have h3 := impl_run c hc l.reverse
  have h := (h3.mul h2).mul h1
  rw [List.length_reverse] at h
  obtain ⟨C, hs, hd, hm⟩ := h
  refine ⟨C, hs, by omega, ?_⟩
  rw [hm]
  ext x y
  have e : (perm (run l.reverse) * zgate z) = Matrix.of fun x w =>
      if x = run l.reverse w then (if w z then (-1 : ℂ) else 1) else 0 := by
    ext a b
    rw [zgate, Matrix.mul_diagonal]
    simp only [perm, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [e, Matrix.mul_apply]
  simp only [perm, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), Matrix.diagonal_apply,
    run_reverse_run]
  by_cases h : x = y
  · rw [h]
  · rw [if_neg h, if_neg h]

/-! ### The XOR of a block of gates whose controls are not targets -/

def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

lemma b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

lemma run_block (l : List (XG W)) (y : W → Bool) (T : W → Prop)
    (ht : ∀ g ∈ l, T g.t ∧ ¬ T g.c1 ∧ ¬ T g.c2) :
    (∀ w, ¬ T w → run l y w = y w) ∧
    ∀ w, b2z (run l y w) = b2z (y w) +
      (l.map fun g => if g.t = w then b2z (g.φ (y g.c1) (y g.c2)) else 0).sum := by
  induction l generalizing y with
  | nil => exact ⟨fun _ _ => rfl, fun w => by simp [run]⟩
  | cons g l ih =>
      have hg := ht g List.mem_cons_self
      have hl : ∀ h ∈ l, T h.t ∧ ¬ T h.c1 ∧ ¬ T h.c2 := fun h hh => ht h (List.mem_cons_of_mem _ hh)
      obtain ⟨ih1, ih2⟩ := ih (g.run y) hl
      have hkeep : ∀ w, ¬ T w → g.run y w = y w := fun w hw => by
        unfold XG.run
        rw [Function.update_of_ne]
        intro h
        exact hw (h ▸ hg.1)
      refine ⟨fun w hw => ?_, fun w => ?_⟩
      · rw [run_cons, ih1 w hw, hkeep w hw]
      · rw [run_cons, ih2 w]
        have hsum : (l.map fun h => if h.t = w then b2z (h.φ (g.run y h.c1) (g.run y h.c2)) else 0)
            = (l.map fun h => if h.t = w then b2z (h.φ (y h.c1) (y h.c2)) else 0) := by
          apply List.map_congr_left
          intro h hh
          rw [hkeep _ (hl h hh).2.1, hkeep _ (hl h hh).2.2]
        rw [hsum, List.map_cons, List.sum_cons, ← add_assoc]
        congr 1
        by_cases h : g.t = w
        · subst h
          simp [XG.run, b2z_xor]
        · simp [XG.run, Function.update_of_ne (Ne.symm h), h]

/-! ### Horner's rule over `F₂[X]/(T)` -/

section Horner

variable (n m L : ℕ) (hn : 0 < n)
variable (κ : Fin m → ℕ → Bool) (α : Fin L → Fin m → Bool)

abbrev Wire := Fin n ⊕ Fin ((L + 1) * m)

def reg (k : Fin (L + 1)) (i : Fin m) : Wire n m L := Sum.inr (finProdFinEquiv (k, i))

lemma reg_inj {k k' : Fin (L + 1)} {i i' : Fin m} :
    reg n m L k i = reg n m L k' i' ↔ k = k' ∧ i = i' := by
  unfold reg
  rw [Sum.inr.injEq, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma succ_ne_cast (k : Fin L) : k.succ ≠ k.castSucc := by
  intro h
  have := congrArg Fin.val h
  simp at this

def tof (k : Fin L) (i p : Fin m) (q : Fin n) : XG (Wire n m L) where
  t := reg n m L k.succ i
  c1 := reg n m L k.castSucc p
  c2 := Sum.inl q
  h1 := fun h => succ_ne_cast L k ((reg_inj n m L).mp h).1.symm
  h2 := by simp [reg]
  φ := fun a b => a && b && κ i (p.val + q.val)

def xg (k : Fin L) (i : Fin m) : XG (Wire n m L) where
  t := reg n m L k.succ i
  c1 := Sum.inl ⟨0, hn⟩
  c2 := Sum.inl ⟨0, hn⟩
  h1 := by simp [reg]
  h2 := by simp [reg]
  φ := fun _ _ => α k i

def step (k : Fin L) : List (XG (Wire n m L)) :=
  ((List.finRange m).flatMap fun i => (List.finRange m).flatMap fun p =>
      (List.finRange n).map fun q => tof n m L κ k i p q) ++
    (List.finRange m).map fun i => xg n m L hn α k i

lemma step_length (k : Fin L) : (step n m L hn κ α k).length = m * (m * n) + m := by
  simp [step, List.length_flatMap]

def hval (x : Fin n → Bool) : (k : ℕ) → Fin m → ZMod 2
  | 0 => fun _ => 0
  | k + 1 => fun i =>
      if h : k < L then
        (∑ p : Fin m, ∑ q : Fin n, hval x k p * b2z (x q) * b2z (κ i (p.val + q.val))) +
          b2z (α ⟨k, h⟩ i)
      else 0

def prog (K : ℕ) : List (XG (Wire n m L)) :=
  ((List.finRange L).take K).flatMap (step n m L hn κ α)

lemma list_sum_finRange {M : Type*} [AddCommMonoid M] (k : ℕ) (f : Fin k → M) :
    ((List.finRange k).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

lemma sum_flatMap_map {β γ : Type*} (l : List β) (f : β → List γ) (g : γ → ZMod 2) :
    ((l.flatMap f).map g).sum = (l.map fun b => ((f b).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma prog_spec (x : Fin n → Bool) (K : ℕ) (hK : K ≤ L) :
    let y := run (prog n m L hn κ α K) (Sum.elim x fun _ => false)
    (∀ q, y (Sum.inl q) = x q) ∧
    ∀ (k : Fin (L + 1)) (i : Fin m),
      b2z (y (reg n m L k i)) = if k.val ≤ K then hval n m L κ α x k.val i else 0 := by
  induction K with
  | zero =>
      intro y
      refine ⟨fun q => rfl, fun k i => ?_⟩
      have : y (reg n m L k i) = false := rfl
      rw [this]
      split_ifs with h
      · rw [Nat.le_zero.mp h]
        rfl
      · rfl
  | succ K ih =>
      intro y
      have hKL : K < L := hK
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hKL)
      set y0 := run (prog n m L hn κ α K) (Sum.elim x fun _ => false) with hy0
      set k0 : Fin L := ⟨K, hKL⟩ with hk0
      have hy : y = run (step n m L hn κ α k0) y0 := by
        have : prog n m L hn κ α (K + 1) = prog n m L hn κ α K ++ step n m L hn κ α k0 := by
          unfold prog
          rw [List.take_succ_eq_append_getElem (by simpa using hKL), List.flatMap_append]
          simp [hk0]
        show run (prog n m L hn κ α (K + 1)) _ = _
        rw [this, run_append]
      let T : Wire n m L → Prop := fun w => ∃ i, w = reg n m L k0.succ i
      have hT : ∀ g ∈ step n m L hn κ α k0, T g.t ∧ ¬ T g.c1 ∧ ¬ T g.c2 := by
        intro g hg
        unfold step at hg
        rcases List.mem_append.mp hg with h | h
        · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
          obtain ⟨i, p, q, rfl⟩ := h
          refine ⟨⟨i, rfl⟩, ?_, ?_⟩
          · rintro ⟨i', h'⟩
            exact succ_ne_cast L k0 ((reg_inj n m L).mp h').1.symm
          · rintro ⟨i', h'⟩
            simp [tof, reg] at h'
        · simp only [List.mem_map, List.mem_finRange, true_and] at h
          obtain ⟨i, rfl⟩ := h
          refine ⟨⟨i, rfl⟩, ?_, ?_⟩ <;>
          · rintro ⟨i', h'⟩
            simp [xg, reg] at h'
      obtain ⟨b1, b2⟩ := run_block (step n m L hn κ α k0) y0 T hT
      refine ⟨fun q => ?_, fun k i => ?_⟩
      · rw [hy, b1, ih1]
        rintro ⟨i, h⟩
        simp [reg] at h
      · rw [hy, b2, ih2]
        by_cases hk : k = k0.succ
        · subst hk
          have hv : (k0.succ : Fin (L + 1)).val = K + 1 := by simp [hk0]
          rw [hv, if_neg (by omega), if_pos le_rfl, zero_add]
          show _ = hval n m L κ α x (K + 1) i
          simp only [hval, dif_pos hKL]
          unfold step
          rw [List.map_append, List.sum_append]
          congr 1
          · rw [sum_flatMap_map, list_sum_finRange]
            simp only [sum_flatMap_map, List.map_map, list_sum_finRange, Function.comp_def]
            rw [Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              have hp : b2z (y0 (reg n m L k0.castSucc p)) = hval n m L κ α x K p := by
                rw [ih2]
                simp [hk0]
              simp only [tof, if_true, b2z_and, ih1, hp]
            · intro i' _ hne
              refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
              rw [if_neg]
              intro h
              exact hne ((reg_inj n m L).mp h).2
            · exact fun h => absurd (Finset.mem_univ i) h
          · rw [List.map_map, list_sum_finRange]
            simp only [Function.comp_def]
            rw [Finset.sum_eq_single i]
            · simp [xg, hk0]
            · intro i' _ hne
              rw [if_neg]
              intro h
              exact hne ((reg_inj n m L).mp h).2
            · exact fun h => absurd (Finset.mem_univ i) h
        · have h0 : ((step n m L hn κ α k0).map fun g =>
              if g.t = reg n m L k i then b2z (g.φ (y0 g.c1) (y0 g.c2)) else 0).sum = 0 := by
            apply List.sum_eq_zero
            intro z hz
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
            rw [if_neg]
            intro h
            obtain ⟨i', hi'⟩ := (hT g hg).1
            rw [hi'] at h
            exact hk ((reg_inj n m L).mp h).1.symm
          rw [h0, add_zero]
          have : k.val ≠ K + 1 := fun h => hk (Fin.ext (by simp [hk0, h]))
          by_cases h : k.val ≤ K
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]

lemma prog_length : (prog n m L hn κ α L).length = L * (m * (m * n) + m) := by
  unfold prog
  rw [List.take_of_length_le (by simp), List.length_flatMap]
  simp only [step_length]
  simp

end Horner

/-! ### The polynomial side -/

noncomputable def val {k : ℕ} (v : Fin k → ZMod 2) : (ZMod 2)[X] := ∑ i, C (v i) * X ^ (i : ℕ)

lemma val_coeff (m : ℕ) (P : (ZMod 2)[X]) (hP : P.degree < m) :
    val (fun i : Fin m => P.coeff i) = P := by
  unfold val
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i)]
  ext j
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range m)]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast (by simpa using h : m ≤ j)))]

lemma val_bits {k : ℕ} (v : Fin k → Bool) :
    (∑ i : Fin k, if v i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) = val (fun i => b2z (v i)) := by
  unfold val b2z
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h <;> simp [h]

lemma val_degree {k : ℕ} (v : Fin k → ZMod 2) : (val v).degree < k :=
  degree_sum_fin_lt v

lemma zmod2_b2z (z : ZMod 2) : b2z (decide (z = 1)) = z := by
  revert z
  decide

/-- The multiplication table: coefficient `i` of `X^e mod T`. -/
noncomputable def κof (T : (ZMod 2)[X]) (m : ℕ) (i : Fin m) (e : ℕ) : Bool :=
  decide (((X ^ e : (ZMod 2)[X]) %ₘ T).coeff i = 1)

lemma mul_mod (T : (ZMod 2)[X]) (hT : T.Monic) (m n : ℕ) (hdeg : T.degree = m)
    (h : Fin m → ZMod 2) (x : Fin n → ZMod 2) (i : Fin m) :
    ((val h * val x) %ₘ T).coeff i =
      ∑ p : Fin m, ∑ q : Fin n, h p * x q * b2z (κof T m i (p.val + q.val)) := by
  have e : val h * val x = ∑ p : Fin m, ∑ q : Fin n, (h p * x q) • (X ^ (p.val + q.val)) := by
    unfold val
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [smul_eq_C_mul, C_mul, pow_add]
    ring
  have l : ∀ P : (ZMod 2)[X], P %ₘ T = modByMonicHom T P := fun P => rfl
  rw [e, l, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, κof, zmod2_b2z]
  rfl

lemma hval_spec (T : (ZMod 2)[X]) (hT : T.Monic) (n m L : ℕ) (hdeg : T.degree = m)
    (α : Fin L → Fin m → Bool) (x : Fin n → Bool) (k : ℕ) (hk : k ≤ L) (P : ℕ → (ZMod 2)[X])
    (hP0 : P 0 = 0)
    (hPs : ∀ j, (h : j < L) → P (j + 1) =
      P j * val (fun q => b2z (x q)) + val (fun i => b2z (α ⟨j, h⟩ i))) :
    ∀ i : Fin m, hval n m L (κof T m) α x k i = (P k %ₘ T).coeff i := by
  induction k with
  | zero =>
      intro i
      simp [hval, hP0]
  | succ k ih =>
      intro i
      have hkL : k < L := hk
      have ih' := ih (le_of_lt hkL)
      have l : ∀ Q : (ZMod 2)[X], Q %ₘ T = modByMonicHom T Q := fun Q => rfl
      have hA : (val (fun i => b2z (α ⟨k, hkL⟩ i))) %ₘ T = val (fun i => b2z (α ⟨k, hkL⟩ i)) := by
        rw [modByMonic_eq_self_iff hT, hdeg]
        exact val_degree _
      have hred : val (hval n m L (κof T m) α x k) = P k %ₘ T := by
        have hd : (P k %ₘ T).degree < m := hdeg ▸ degree_modByMonic_lt _ hT
        rw [show hval n m L (κof T m) α x k = fun i : Fin m => (P k %ₘ T).coeff i from
          funext ih']
        exact val_coeff m _ hd
      have hprod : (P k * val (fun q => b2z (x q))) %ₘ T =
          ((P k %ₘ T) * val (fun q => b2z (x q))) %ₘ T := by
        apply modByMonic_eq_of_dvd_sub hT
        have : T ∣ P k - P k %ₘ T := by
          rw [modByMonic_eq_sub_mul_div]
          simp
        rw [← sub_mul]
        exact dvd_mul_of_dvd_left this _
      have hco : ∀ j : Fin m, (val (fun i => b2z (α ⟨k, hkL⟩ i))).coeff j =
          b2z (α ⟨k, hkL⟩ j) := by
        intro j
        unfold val
        rw [finsetSum_coeff]
        simp only [coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          rw [if_neg]
          exact fun h => hb (Fin.ext h.symm)
        · exact fun h => absurd (Finset.mem_univ j) h
      simp only [hval, dif_pos hkL]
      rw [hPs k hkL, l, map_add, ← l, ← l, coeff_add, hA, hco, hprod, ← hred,
        mul_mod T hT m n hdeg]

theorem phase_circuit_of_synth (c : ℕ) (n t : ℕ) (hn : 64 ≤ n) (ht : 1 ≤ t)
    (m : ℕ) (T : (ZMod 2)[X]) (hT : T.Monic) (hdeg : T.degree = m) (hm0 : 0 < m) (hm : m ≤ 6 * n)
    (a : Fin (2 * t) → Fin m → Bool)
    (hc : Synth c (Fin n ⊕ Fin ((2 * t + 1) * m))) :
    ∃ w : ℕ, ∃ C : ConstDepthUnitary.Circuit (Fin n ⊕ Fin w), C.IsStandard ∧
      ConstDepthUnitary.CleanlyImplements C
        (Matrix.diagonal fun x : Qubits n => (-1 : ℂ) ^
          ((((∑ j : Fin (2 * t),
                (∑ i : Fin m, if a j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                  (∑ i : Fin n, if x i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
              T).coeff 0).val)) ∧
      (C.depth : ℝ) ≤ (200 * c + 200) * ((n : ℝ) + t) ^ 4 ∧
      (w : ℝ) ≤ (200 * c + 200) * ((n : ℝ) + t) ^ 4 := by
  have hn0 : 0 < n := by omega
  set α : Fin (2 * t) → Fin m → Bool := fun k i => a (Fin.rev k) i with hα
  set z : Wire n m (2 * t) := reg n m (2 * t) (Fin.last (2 * t)) ⟨0, hm0⟩ with hz
  set l := prog n m (2 * t) hn0 (κof T m) α (2 * t) with hl
  obtain ⟨C, hs, hd, hmat⟩ := compute_phase c hc l z
  have hlen : l.length = (2 * t) * (m * (m * n) + m) := prog_length n m (2 * t) hn0 (κof T m) α
  refine ⟨((2 * t) + 1) * m, C, hs, ?_, ?_, ?_⟩
  · unfold CleanlyImplements
    rw [hmat]
    ext y x
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    unfold ancEmbed
    simp only [Matrix.of_apply]
    by_cases h : (fun s => y (Sum.inl s)) = x ∧ ∀ a, y (Sum.inr a) = false
    swap
    · rw [if_neg h, mul_zero, zero_mul]
    rw [if_pos h, mul_one, one_mul]
    have hy : y = Sum.elim x (fun _ => false) := by
      funext w
      cases w with
      | inl s => exact congrFun h.1 s
      | inr b => exact h.2 b
    rw [hy]
    -- the value of the output wire
    set A : ℕ → (ZMod 2)[X] := fun j =>
      if hj : j < (2 * t) then val (fun i => b2z (α ⟨j, hj⟩ i)) else 0 with hA
    set xv : (ZMod 2)[X] := val (fun q => b2z (x q)) with hxv
    set P : ℕ → (ZMod 2)[X] := fun k => ∑ j ∈ Finset.range k, A j * xv ^ (k - 1 - j) with hP
    have hP0 : P 0 = 0 := by simp [hP]
    have hPs : ∀ j, (h : j < (2 * t)) → P (j + 1) = P j * xv + val (fun i => b2z (α ⟨j, h⟩ i)) := by
      intro j hj
      simp only [hP]
      rw [Finset.sum_range_succ, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have : i < j := Finset.mem_range.mp hi
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      · rw [show j + 1 - 1 - j = 0 by omega, pow_zero, mul_one]
        simp only [hA, dif_pos hj]
    have hout := (prog_spec n m (2 * t) hn0 (κof T m) α x (2 * t) le_rfl).2 (Fin.last (2 * t)) ⟨0, hm0⟩
    rw [Fin.val_last, if_pos le_rfl,
      hval_spec T hT n m (2 * t) hdeg α x (2 * t) le_rfl P hP0 hPs] at hout
    have hsum : P (2 * t) = ∑ j : Fin (2 * t),
        (∑ i : Fin m, if a j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
          (∑ i : Fin n, if x i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ) := by
      simp only [val_bits]
      rw [← Equiv.sum_comp Fin.revPerm]
      simp only [hP]
      rw [← Fin.sum_univ_eq_sum_range (fun j => A j * xv ^ ((2 * t) - 1 - j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : A j.val = val (fun i => b2z (a (Fin.revPerm j) i)) := by
        simp only [hA, dif_pos j.isLt, hα, Fin.revPerm_apply]
      have e2 : (2 * t) - 1 - j.val = (Fin.revPerm j).val := by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
      rw [e1, e2]
    rw [← hsum]
    have hz2 : ∀ (b : Bool) (v : ZMod 2), b2z b = v →
        (if b then (-1 : ℂ) else 1) = (-1) ^ v.val := by
      intro b v hbv
      subst hbv
      cases b
      · simp [b2z]
      · simp [b2z, ZMod.val_one]
    exact hz2 _ _ hout
  · have hnat : C.depth ≤ (200 * c + 200) * (n + t) ^ 4 := by
      have h1 : m * (m * n) + m ≤ 42 * n ^ 3 := by
        have h2 : m * (m * n) ≤ 6 * n * (6 * n * n) :=
          Nat.mul_le_mul hm (Nat.mul_le_mul hm le_rfl)
        have h3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
        have h4 : 6 * n * (6 * n * n) = 36 * n ^ 3 := by ring
        omega
      have h5 : l.length ≤ 84 * (t * n ^ 3) := by
        rw [hlen]
        calc 2 * t * (m * (m * n) + m) ≤ 2 * t * (42 * n ^ 3) := Nat.mul_le_mul le_rfl h1
          _ = 84 * (t * n ^ 3) := by ring
      have h6 : t * n ^ 3 ≤ (n + t) ^ 4 := by
        calc t * n ^ 3 ≤ (n + t) * (n + t) ^ 3 :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
          _ = (n + t) ^ 4 := by ring
      have h7 : 1 ≤ (n + t) ^ 4 := Nat.one_le_pow _ _ (by omega)
      have h8 : c * l.length ≤ c * (84 * (n + t) ^ 4) :=
        Nat.mul_le_mul le_rfl (h5.trans (Nat.mul_le_mul le_rfl h6))
      have h9 : c ≤ c * (n + t) ^ 4 := Nat.le_mul_of_pos_right c h7
      have h10 : c * (84 * (n + t) ^ 4) = 84 * (c * (n + t) ^ 4) := by ring
      have h11 : (200 * c + 200) * (n + t) ^ 4 = 200 * (c * (n + t) ^ 4) + 200 * (n + t) ^ 4 := by
        ring
      omega
    exact_mod_cast hnat
  · have hnat : ((2 * t) + 1) * m ≤ (200 * c + 200) * (n + t) ^ 4 := by
      have h1 : ((2 * t) + 1) * m ≤ (3 * t) * (6 * n) := Nat.mul_le_mul (by omega) hm
      have h2 : t * n ≤ (n + t) ^ 4 := by
        calc t * n ≤ (n + t) ^ 2 := by
              rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (n + t) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : 3 * t * (6 * n) = 18 * (t * n) := by ring
      have h4 : 200 * (n + t) ^ 4 ≤ (200 * c + 200) * (n + t) ^ 4 :=
        Nat.mul_le_mul (by omega) le_rfl
      omega
    exact_mod_cast hnat

/-- Clean polynomial-size circuits for the phase unitaries. -/
theorem phase_circuit :
    ∃ A : ℝ, ∃ k : ℕ, ∀ n : ℕ, 64 ≤ n → ∀ t : ℕ, 1 ≤ t →
      ∀ a : Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool,
        ∃ w : ℕ, ∃ C : ConstDepthUnitary.Circuit (Fin n ⊕ Fin w), C.IsStandard ∧
          ConstDepthUnitary.CleanlyImplements C
            (Matrix.diagonal fun x : Qubits n => (-1 : ℂ) ^
              ((((∑ j : Fin (2 * t),
                    (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                        if a j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                      (∑ i : Fin n, if x i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
                  (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val)) ∧
          (C.depth : ℝ) ≤ A * ((n : ℝ) + t) ^ k ∧
          (w : ℝ) ≤ A * ((n : ℝ) + t) ^ k := by
  obtain ⟨c, hsyn⟩ := QuantumHMMR.Dev.T14Y.three_qubit_synthesis
  refine ⟨200 * c + 200, 4, fun n hn t ht => ?_⟩
  have h3 : 3 ^ Nat.clog 3 n ≤ 3 * n := by
    have h := Nat.pow_pred_clog_lt_self (b := 3) (by norm_num) (x := n) (by omega)
    have hp : 0 < Nat.clog 3 n := Nat.clog_pos (by norm_num) (by omega)
    have : 3 ^ Nat.clog 3 n = 3 ^ (Nat.clog 3 n).pred * 3 := by
      rw [← pow_succ]
      congr 1
      exact (Nat.succ_pred_eq_of_pos hp).symm
    omega
  have h1 : 0 < 3 ^ Nat.clog 3 n := pow_pos (by norm_num) _
  generalize 3 ^ Nat.clog 3 n = e at h1 h3 ⊢
  intro a
  have hlow : (X ^ e + 1 : (ZMod 2)[X]).degree < ((2 * e : ℕ) : WithBot ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_X_pow]
      exact_mod_cast (by omega : e < 2 * e)
    · rw [degree_one]
      exact_mod_cast (by omega : 0 < 2 * e)
  have hmonic : (X ^ (2 * e) + X ^ e + 1 : (ZMod 2)[X]).Monic := by
    rw [add_assoc]
    exact monic_X_pow_add hlow
  have hdeg : (X ^ (2 * e) + X ^ e + 1 : (ZMod 2)[X]).degree = ((2 * e : ℕ) : WithBot ℕ) := by
    rw [add_assoc, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  haveI : Nonempty (Fin n ⊕ Fin ((2 * t + 1) * (2 * e))) := ⟨Sum.inl ⟨0, by omega⟩⟩
  exact phase_circuit_of_synth c n t hn ht (2 * e) _ hmonic hdeg (by omega) (by omega) a
    (fun S hS U hU hloc => hsyn _ S hS U hU hloc.1 hloc.2)

end QuantumHMMR.Dev.T14P
end

section
noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexOrder ComplexConjugate

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

namespace QuantumHMMR.Dev.T14D

open QuantumHMMR.Dev.L41

variable {n t : ℕ}

abbrev Idx (n t : ℕ) := (Fin t → Qubits n) × (Fin t → Qubits n)

/-- `U^{⊗t}` at the (row tuple, column tuple) `w`. -/
def mono (U : QMat n) (w : Idx n t) : ℂ := ∏ k, U (w.1 k) (w.2 k)

lemma mono_cont (w : Idx n t) : Continuous (fun U : QMat n => mono U w) :=
  continuous_finsetProd _ fun _ _ => (continuous_apply _).comp (continuous_apply _)

/-- A continuous function is integrable for a finite law on unitaries. -/
lemma integ {E : Type*} [NormedAddCommGroup E] (ξ : Measure (QMat n)) [IsFiniteMeasure ξ]
    (hu : ∀ᵐ U ∂ξ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (g : QMat n → E) (hg : Continuous g) :
    Integrable g ξ := by
  haveI : SecondCountableTopology (QMat n) :=
    inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))
  have hK : IsCompact (Matrix.unitaryGroup (Qubits n) ℂ : Set (QMat n)) := by
    open scoped Matrix.Norms.Elementwise in
    have hc : IsClosed (Matrix.unitaryGroup (Qubits n) ℂ : Set (QMat n)) := isClosed_unitary
    open scoped Matrix.Norms.Elementwise in
    refine (isCompact_closedBall (0 : QMat n) 1).of_isClosed_subset hc ?_
    intro U hU
    simpa [Metric.mem_closedBall, dist_zero_right] using entrywise_sup_norm_bound_of_unitary hU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (hu.mono fun U hU => hC U hU)

/-- The moment (Choi) matrix `E[vec(U^{⊗t}) vec(U^{⊗t})†]`. -/
def Jm (ξ : Measure (QMat n)) : Matrix (Idx n t) (Idx n t) ℂ :=
  Matrix.of fun w w' => ∫ U, mono U w * conj (mono U w') ∂ξ

lemma gram_form {κ : Type*} [Fintype κ] (f v : κ → ℂ) :
    ∑ a, ∑ b, conj (v a) * (f a * conj (f b)) * v b =
      ((‖∑ a, conj (v a) * f a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, Complex.conj_conj]
  ring

lemma psd_of_form {κ : Type*} [Fintype κ] (K : Matrix κ κ ℂ)
    (h : ∀ v : κ → ℂ, 0 ≤ ∑ a, ∑ b, conj (v a) * K a b * v b) : K.PosSemidef := by
  classical
  have h' : ∀ v : κ → ℂ, 0 ≤ star v ⬝ᵥ (K *ᵥ v) := by
    intro v
    have e : star v ⬝ᵥ (K *ᵥ v) = ∑ a, ∑ b, conj (v a) * K a b * v b := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def,
        mul_assoc]
    rw [e]
    exact h v
  have hl : (Matrix.toEuclideanLin K).IsPositive := by
    rw [LinearMap.isPositive_iff_complex]
    intro x
    have e : inner ℂ (Matrix.toEuclideanLin K x) x =
        conj (star (WithLp.ofLp x) ⬝ᵥ (K *ᵥ WithLp.ofLp x)) := by
      rw [← inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    have hx := h' (WithLp.ofLp x)
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hx
    rw [e]
    constructor
    · apply Complex.ext <;> simp [← him]
    · simpa using hre
  exact Matrix.isPositive_toEuclideanLin_iff.mp hl

lemma integral_form {κ : Type*} [Fintype κ] (ξ : Measure (QMat n)) [IsFiniteMeasure ξ]
    (hu : ∀ᵐ U ∂ξ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (F : κ → κ → QMat n → ℂ)
    (hF : ∀ a b, Continuous (F a b)) (v : κ → ℂ) :
    ∑ a, ∑ b, conj (v a) * (∫ U, F a b U ∂ξ) * v b =
      ∫ U, ∑ a, ∑ b, conj (v a) * F a b U * v b ∂ξ := by
  have hi : ∀ a b, Integrable (fun U => conj (v a) * F a b U * v b) ξ := fun a b =>
    integ ξ hu _ ((continuous_const.mul (hF a b)).mul continuous_const)
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, integral_const_mul]

/-- Block-restriction of the moment matrix to the row tuples satisfying `p`. -/
def Jblock (ξ : Measure (QMat n)) (p : (Fin t → Qubits n) → Prop) [DecidablePred p] :
    Matrix (Idx n t) (Idx n t) ℂ :=
  Matrix.of fun w w' => if p w.1 ∧ p w'.1 then Jm ξ w w' else 0

lemma Jblock_psd (ξ : Measure (QMat n)) [IsFiniteMeasure ξ]
    (hu : ∀ᵐ U ∂ξ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (p : (Fin t → Qubits n) → Prop) [DecidablePred p] : (Jblock (t := t) ξ p).PosSemidef := by
  apply psd_of_form
  intro v
  set F : Idx n t → Idx n t → QMat n → ℂ := fun w w' U =>
    (if p w.1 then mono U w else 0) * conj (if p w'.1 then mono U w' else 0) with hF
  have hc : ∀ w : Idx n t, Continuous (fun U : QMat n => if p w.1 then mono U w else 0) := by
    intro w
    split_ifs
    · exact mono_cont w
    · exact continuous_const
  have e : ∀ w w', Jblock ξ p w w' = ∫ U, F w w' U ∂ξ := by
    intro w w'
    simp only [Jblock, Matrix.of_apply, Jm, hF]
    by_cases h1 : p w.1
    · by_cases h2 : p w'.1
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  simp only [e]
  rw [integral_form ξ hu F (fun w w' => (hc w).mul (Complex.continuous_conj.comp (hc w'))) v]
  simp only [hF, gram_form]
  rw [integral_complex_ofReal]
  exact_mod_cast integral_nonneg fun U => sq_nonneg _

/-! ### The distinct-label weight -/

/-- `Q = E[C^{†⊗t} Π_dist C^{⊗t}]`. -/
def Qm (ν : Measure (QMat n)) : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ :=
  Matrix.of fun a b => ∫ C, ∑ z ∈ Finset.univ.filter Function.Injective,
    conj (mono C (z, a)) * mono C (z, b) ∂ν

/-- The collision hypothesis. -/
def Coll (ν : Measure (QMat n)) (η : ℝ) : Prop :=
  ∀ v : (Fin t → Qubits n) → ℂ, (1 - η) * ∑ a, ‖v a‖ ^ 2 ≤
    ∫ C, ∑ z ∈ Finset.univ.filter Function.Injective, ‖∑ a, mono C (z, a) * v a‖ ^ 2 ∂ν

lemma R_psd (ν : Measure (QMat n)) [IsFiniteMeasure ν]
    (hu : ∀ᵐ U ∂ν, U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (η : ℝ) (hc : Coll (t := t) ν η) :
    (Qm (t := t) ν - ((1 - η : ℝ) : ℂ) • 1).PosSemidef := by
  apply psd_of_form
  intro v
  have hQ : ∑ a, ∑ b, conj (v a) * Qm ν a b * v b =
      ((∫ C, ∑ z ∈ Finset.univ.filter Function.Injective,
        ‖∑ a, mono C (z, a) * v a‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    simp only [Qm, Matrix.of_apply]
    rw [integral_form ν hu (fun a b C => ∑ z ∈ Finset.univ.filter Function.Injective,
        conj (mono C (z, a)) * mono C (z, b))
      (fun a b => continuous_finsetSum _ fun z _ =>
        (Complex.continuous_conj.comp (mono_cont _)).mul (mono_cont _)) v,
      ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
    dsimp only
    have hz : ∀ z : Fin t → Qubits n, ((‖∑ a, mono C (z, a) * v a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ∑ b, conj (v a) * (conj (mono C (z, a)) * mono C (z, b)) * v b := by
      intro z
      have h := gram_form (fun a => conj (mono C (z, a))) v
      simp only [Complex.conj_conj] at h
      rw [h]
      have : ∑ a, conj (v a) * conj (mono C (z, a)) = conj (∑ a, mono C (z, a) * v a) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [map_mul, mul_comm]
      rw [this, RCLike.norm_conj]
    rw [Complex.ofReal_sum]
    simp only [hz, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  have h1 : ∑ a, ∑ b, conj (v a) *
      (((1 - η : ℝ) : ℂ) • (1 : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ)) a b * v b =
      (((1 - η) * ∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_pow,
        ← Complex.conj_mul']
      ring
    · intro b _ hb
      rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_zero, mul_zero, zero_mul]
    · simp
  have e : ∑ a, ∑ b, conj (v a) * (Qm (t := t) ν - ((1 - η : ℝ) : ℂ) • 1) a b * v b =
      ∑ a, ∑ b, conj (v a) * Qm ν a b * v b - ∑ a, ∑ b, conj (v a) *
      (((1 - η : ℝ) : ℂ) • (1 : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ)) a b * v b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.sub_apply]
    ring
  rw [e, hQ, h1, ← Complex.ofReal_sub]
  exact_mod_cast sub_nonneg.mpr (hc v)

/-- Matching form: `(1/N) Σ_σ [x distinct, x' = x∘σ] R(y'∘σ⁻¹, y)`. -/
def match_ (N : ℕ) (R : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ) :
    Matrix (Idx n t) (Idx n t) ℂ :=
  Matrix.of fun w w' => (N : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin t),
    if Function.Injective w.1 ∧ w'.1 = w.1 ∘ σ then R (w'.2 ∘ σ.symm) w.2 else 0

lemma match_sub (N : ℕ) (R R' : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ) (c : ℂ) :
    match_ N (R - c • R') = match_ N R - c • match_ N R' := by
  ext w w'
  simp only [match_, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm c, Finset.mul_sum (a := c), ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

lemma match_psd (N : ℕ) (R : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ) (hR : R.PosSemidef)
    (hinv : ∀ (τ : Equiv.Perm (Fin t)) a b, R (a ∘ τ) (b ∘ τ) = R a b) :
    (match_ N R).PosSemidef := by
  apply psd_of_form
  intro v
  set D : Finset (Fin t → Qubits n) := Finset.univ.filter Function.Injective with hD
  set V : (Fin t → Qubits n) → (Fin t → Qubits n) → ℂ := fun x b =>
    ∑ σ : Equiv.Perm (Fin t), v (x ∘ σ, b ∘ σ) with hV
  set S : ℂ := ∑ x ∈ D, ∑ y, ∑ b, conj (v (x, y)) * R b y * V x b with hS
  have h1 : ∑ w, ∑ w', conj (v w) * match_ N R w w' * v w' = (N : ℂ)⁻¹ * S := by
    have inner_eq : ∀ x y : Fin t → Qubits n,
        (∑ w' : Idx n t, conj (v (x, y)) * match_ N R (x, y) w' * v w') =
        (N : ℂ)⁻¹ * if x ∈ D then ∑ b, conj (v (x, y)) * R b y * V x b else 0 := by
      intro x y
      have step : ∀ σ : Equiv.Perm (Fin t),
          (∑ w' : Idx n t, if Function.Injective x ∧ w'.1 = x ∘ σ then
            R (w'.2 ∘ σ.symm) y * v w' else 0) =
          if x ∈ D then ∑ b, R b y * v (x ∘ σ, b ∘ σ) else 0 := by
        intro σ
        by_cases hx : Function.Injective x
        · rw [if_pos (by simpa [hD] using hx), Fintype.sum_prod_type,
            Finset.sum_eq_single (x ∘ σ)]
          · simp only [hx, true_and, if_true]
            let e : (Fin t → Qubits n) ≃ (Fin t → Qubits n) :=
              Equiv.arrowCongr σ.symm (Equiv.refl _)
            rw [← e.sum_comp]
            refine Finset.sum_congr rfl fun b _ => ?_
            have e1 : e b = b ∘ σ := by
              funext i
              simp [e, Equiv.arrowCongr]
            have e2 : (b ∘ σ) ∘ σ.symm = b := by
              funext i
              simp
            rw [e1, e2]
          · intro a _ ha
            exact Finset.sum_eq_zero fun b _ => if_neg fun h => ha h.2
          · simp
        · rw [if_neg (by simpa [hD] using hx)]
          exact Finset.sum_eq_zero fun w' _ => if_neg fun h => hx h.1
      have e0 : (∑ w' : Idx n t, conj (v (x, y)) * match_ N R (x, y) w' * v w') =
          (N : ℂ)⁻¹ * conj (v (x, y)) * ∑ σ : Equiv.Perm (Fin t), ∑ w' : Idx n t,
            if Function.Injective x ∧ w'.1 = x ∘ σ then R (w'.2 ∘ σ.symm) y * v w' else 0 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [match_, Matrix.of_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs
        · ring
        · ring
      rw [e0, Finset.sum_congr rfl fun σ _ => step σ]
      split_ifs with hx
      · rw [Finset.sum_comm, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hV]
        dsimp only
        rw [← Finset.mul_sum, mul_assoc]
      · simp
    rw [Fintype.sum_prod_type]
    simp only [inner_eq]
    rw [hS, Finset.mul_sum]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ D)]
    rw [Finset.filter_univ_mem]
    have z : ∑ x ∈ Finset.univ.filter (fun x => x ∉ D), ∑ y : Fin t → Qubits n,
        (if x ∈ D then (N : ℂ)⁻¹ * ∑ b, conj (v (x, y)) * R b y * V x b else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_
      rw [if_neg (Finset.mem_filter.mp hx).2]
    rw [z, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => if_pos hx
  -- symmetrise
  have hVinv : ∀ (τ : Equiv.Perm (Fin t)) x b, V (x ∘ τ) (b ∘ τ) = V x b := by
    intro τ x b
    simp only [hV]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
  have h2 : ∀ τ : Equiv.Perm (Fin t),
      S = ∑ x ∈ D, ∑ y, ∑ b, conj (v (x ∘ τ, y ∘ τ)) * R b y * V x b := by
    intro τ
    let e : (Fin t → Qubits n) ≃ (Fin t → Qubits n) := Equiv.arrowCongr τ.symm (Equiv.refl _)
    have ee : ∀ f, e f = f ∘ τ := by
      intro f
      funext i
      simp [e, Equiv.arrowCongr]
    rw [hS]
    symm
    refine Finset.sum_equiv e (fun x => ?_) (fun x _ => ?_)
    · simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and, ee]
      constructor
      · intro hx
        exact hx.comp τ.injective
      · intro hx a b hab
        have := hx (a₁ := τ.symm a) (a₂ := τ.symm b) (by simpa using hab)
        exact τ.symm.injective this
    · refine Finset.sum_equiv e (fun _ => by simp) fun y _ => ?_
      refine Finset.sum_equiv e (fun _ => by simp) fun b _ => ?_
      simp only [ee, hinv, hVinv]
  have h3 : (Fintype.card (Equiv.Perm (Fin t)) : ℂ) * S =
      ∑ x ∈ D, ∑ y, ∑ b, conj (V x y) * R b y * V x b := by
    have : (Fintype.card (Equiv.Perm (Fin t)) : ℂ) * S = ∑ _τ : Equiv.Perm (Fin t), S := by
      simp
    rw [this, Finset.sum_congr rfl fun τ _ => h2 τ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hV, map_sum, Finset.sum_mul]
  have h4 : 0 ≤ ∑ x ∈ D, ∑ y, ∑ b, conj (V x y) * R b y * V x b := by
    refine Finset.sum_nonneg fun x _ => ?_
    have := hR.dotProduct_mulVec_nonneg (fun a => conj (V x a))
    have e : star (fun a => conj (V x a)) ⬝ᵥ (R *ᵥ fun a => conj (V x a)) =
        ∑ y, ∑ b, conj (V x y) * R b y * V x b := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rwa [e] at this
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin t)) := by exact_mod_cast Fintype.card_pos
  have hSnn : 0 ≤ S := by
    have hc' : (Fintype.card (Equiv.Perm (Fin t)) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have e : S = (((Fintype.card (Equiv.Perm (Fin t)) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ x ∈ D, ∑ y, ∑ b, conj (V x y) * R b y * V x b := by
      rw [← h3, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ hc',
        one_mul]
    rw [e]
    exact mul_nonneg (by exact_mod_cast (inv_nonneg.mpr hc.le)) h4
  rw [h1]
  refine mul_nonneg ?_ hSnn
  have : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg N)

/-! ### Acceptance as a trace against the moment matrix -/

variable (alg : AdaptiveAlg n t) (M : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)

def Gmat : Matrix (Idx n t) (Idx n t) ℂ :=
  Matrix.of fun w w' => Gm alg M w.1 w.2 w'.1 w'.2

def Phi : Matrix (Qubits (n + alg.anc)) (Idx n t) ℂ :=
  Matrix.of fun c w => phi alg (fun i => (w.1 i, w.2 i)) c

lemma Gmat_eq : Gmat alg M = (Phi alg)ᴴ * M * Phi alg := by
  ext w w'
  rw [Matrix.mul_assoc]
  rfl

lemma Gmat_psd (hM : M.PosSemidef) : (Gmat alg M).PosSemidef := by
  rw [Gmat_eq]
  exact hM.conjTranspose_mul_mul_same _

lemma trace_psd_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  open scoped MatrixOrder in
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose] at hS
  rw [hS, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc]
  exact (hB.mul_mul_conjTranspose_same S).trace_nonneg

lemma accept_expand (hM : M.IsHermitian) (U : QMat n) :
    ((acceptProb alg M U : ℝ) : ℂ) =
      ∑ w : Idx n t, ∑ w' : Idx n t, Gmat alg M w w' * (mono U w' * conj (mono U w)) := by
  set ψ := WithLp.ofLp (adaptiveState alg U) with hψ
  have h1 : (M * pureDensity (adaptiveState alg U)).trace = star ψ ⬝ᵥ (M *ᵥ ψ) := by
    have : pureDensity (adaptiveState alg U) = Matrix.vecMulVec ψ (star ψ) := by
      ext a b; rfl
    rw [this, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have h2 : ((acceptProb alg M U : ℝ) : ℂ) = star ψ ⬝ᵥ (M *ᵥ ψ) := by
    unfold acceptProb effectProb
    rw [h1]
    have := hM.im_star_dotProduct_mulVec_self ψ
    exact Complex.ext (by simp) (by simpa using this.symm)
  rw [h2]
  have h3 : ψ = ∑ w : Idx n t, mono U w • phi alg (fun i => (w.1 i, w.2 i)) := by
    rw [hψ, state_expand,
      ← (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => Qubits n) (fun _ => Qubits n)).symm.sum_comp]
    rfl
  rw [h3, star_sum, Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  simp only [Gmat, Matrix.of_apply, Gm, RCLike.star_def]
  ring

lemma accept_integral (hM : M.IsHermitian) (ξ : Measure (QMat n)) [IsFiniteMeasure ξ]
    (hu : ∀ᵐ U ∂ξ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    ((∫ U, acceptProb alg M U ∂ξ : ℝ) : ℂ) = (Gmat alg M * Jm ξ).trace := by
  rw [← integral_complex_ofReal]
  simp only [accept_expand alg M hM]
  have hi : ∀ w w' : Idx n t,
      Integrable (fun U => Gmat alg M w w' * (mono U w' * conj (mono U w))) ξ := fun w w' =>
    integ ξ hu _ (continuous_const.mul ((mono_cont w').mul
      (Complex.continuous_conj.comp (mono_cont w))))
  rw [integral_finsetSum _ fun w _ => integrable_finsetSum _ fun w' _ => hi w w']
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_finsetSum _ fun w' _ => hi w w']
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [integral_const_mul]
  rfl

lemma accept_one {U : QMat n} (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    acceptProb alg 1 U = 1 := by
  have hemb : embedOp U (Fin.castAddEmb alg.anc) ∈
      Matrix.unitaryGroup (Qubits (n + alg.anc)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have h : ∀ (x x' : Qubits n) (r r' : Qubits alg.anc),
        embedOp U (Fin.castAddEmb alg.anc) ((splitEquiv n alg.anc).symm (x, r))
          ((splitEquiv n alg.anc).symm (x', r')) = if r = r' then U x x' else 0 := by
      intro x x' r r'
      simp only [embedOp, Matrix.of_apply, agree_iff, splitEquiv_symm_cast]
    ext a b
    obtain ⟨⟨x, r⟩, rfl⟩ := (splitEquiv n alg.anc).symm.surjective a
    obtain ⟨⟨x', r'⟩, rfl⟩ := (splitEquiv n alg.anc).symm.surjective b
    rw [Matrix.mul_apply, ← (splitEquiv n alg.anc).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.star_apply, h]
    have hUU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) x) x'
    rw [Matrix.mul_apply] at hUU
    simp only [Matrix.star_apply] at hUU
    have : ∀ y : Qubits n, ∑ s : Qubits alg.anc, star (if s = r then U y x else 0) *
        (if s = r' then U y x' else 0) = if r = r' then star (U y x) * U y x' else 0 := by
      intro y
      rw [Finset.sum_eq_single r]
      · simp only [if_true]
        split_ifs <;> simp
      · intro s _ hs
        simp [hs]
      · simp
    simp only [this]
    rw [Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hr : r = r'
    · simp only [hr, if_true, hUU, Matrix.one_apply, and_true]
    · simp [hr]
  have hord : ∀ (k : ℕ) (F : Fin k → Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ),
      (∀ i, F i ∈ Matrix.unitaryGroup (Qubits (n + alg.anc)) ℂ) →
      orderedProd F ∈ Matrix.unitaryGroup (Qubits (n + alg.anc)) ℂ := by
    intro k
    induction k with
    | zero => intro F _; simp [orderedProd, one_mem]
    | succ k ih =>
        intro F hF
        rw [ordProd_succ]
        exact mul_mem (hF _) (ih _ fun i => hF _)
  have hV := mul_mem (alg.A (Fin.last t)).2 (hord t
    (fun k : Fin t => embedOp U (Fin.castAddEmb alg.anc) *
      (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ))
    (fun k => mul_mem hemb (alg.A k.castSucc).2))
  have hn := nsq_unitary hV (WithLp.ofLp (zeroKet (n + alg.anc)))
  rw [nsq_zero] at hn
  have hs : WithLp.ofLp (adaptiveState alg U) =
      ((alg.A (Fin.last t) : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ) *
        orderedProd (fun k : Fin t => embedOp U (Fin.castAddEmb alg.anc) *
          (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ))) *ᵥ
        WithLp.ofLp (zeroKet (n + alg.anc)) := rfl
  rw [← hs] at hn
  unfold acceptProb effectProb
  rw [one_mul]
  have : (pureDensity (adaptiveState alg U)).trace =
      (nsq (WithLp.ofLp (adaptiveState alg U)) : ℂ) := by
    unfold Matrix.trace nsq pureDensity
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.of_apply, Complex.ofReal_pow]
    exact Complex.mul_conj' _
  rw [this, hn]
  simp

/-! ### The trace of the reference state -/

def ext_ {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr τ (Equiv.refl (Fin 1)))

lemma ext_castSucc {k : ℕ} (τ : Equiv.Perm (Fin k)) (i : Fin k) :
    ext_ τ i.castSucc = (τ i).castSucc := by
  have : i.castSucc = finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin 1) := rfl
  rw [this, ext_, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

lemma ext_last {k : ℕ} (τ : Equiv.Perm (Fin k)) : ext_ τ (Fin.last k) = Fin.last k := by
  have : Fin.last k = finSumFinEquiv (Sum.inr 0 : Fin k ⊕ Fin 1) := rfl
  conv_lhs => rw [this]
  rw [ext_, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

lemma sum_fix_last {k : ℕ} {A : Type*} [AddCommMonoid A] (g : Equiv.Perm (Fin (k + 1)) → A)
    (hg : ∀ σ, σ (Fin.last k) ≠ Fin.last k → g σ = 0) :
    ∑ σ, g σ = ∑ τ : Equiv.Perm (Fin k), g (ext_ τ) := by
  have hinj : Function.Injective (ext_ (k := k)) := by
    intro a b h
    ext i : 1
    have := congrArg (fun σ : Equiv.Perm (Fin (k + 1)) => σ i.castSucc) h
    simpa only [ext_castSucc, Fin.castSucc_inj] using this
  symm
  refine Finset.sum_of_injOn ext_ hinj.injOn (fun _ _ => Finset.mem_univ _) (fun σ _ hσ => ?_)
    (fun _ _ => rfl)
  apply hg
  intro hfix
  apply hσ
  have h1 : ∀ i : Fin k, σ i.castSucc ≠ Fin.last k := by
    intro i h
    exact Fin.castSucc_ne_last i (σ.injective (h.trans hfix.symm))
  let f : Fin k → Fin k := fun i => (σ i.castSucc).castPred (h1 i)
  have hf : Function.Injective f := by
    intro a b h
    have : σ a.castSucc = σ b.castSucc := Fin.castPred_inj.mp h
    exact Fin.castSucc_injective _ (σ.injective this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), by simp, ?_⟩
  refine Equiv.ext fun x => ?_
  induction x using Fin.lastCases with
  | last => rw [ext_last, hfix]
  | cast i =>
      rw [ext_castSucc]
      simp [f]

lemma ref_sum (m : ℕ) (z : Qubits (n + m) → ℂ) :
    ∀ (k : ℕ) (B : Fin k → Matrix (Qubits (n + m)) (Qubits (n + m)) ℂ),
      (∀ j, B j ∈ Matrix.unitaryGroup (Qubits (n + m)) ℂ) →
      (∑ f : Fin k → Qubits n × Qubits n,
        if Function.Injective (fun j => (f j).1) then
          ∑ σ : Equiv.Perm (Fin k),
            star (orderedProd (fun j => unit m (f (σ j)) * B j) *ᵥ z) ⬝ᵥ
              (orderedProd (fun j => unit m (f j) * B j) *ᵥ z)
        else 0) = ((2 ^ n).descFactorial k : ℂ) * (star z ⬝ᵥ z) := by
  intro k
  induction k with
  | zero =>
      intro B _
      simp [orderedProd, Function.injective_of_subsingleton]
  | succ k ih =>
      intro B hB
      set v : (Fin k → Qubits n × Qubits n) → Qubits (n + m) → ℂ := fun f =>
        orderedProd (fun j => unit m (f j) * B j.castSucc) *ᵥ z with hv
      set u : (Fin k → Qubits n × Qubits n) → Qubits (n + m) → ℂ := fun f =>
        B (Fin.last k) *ᵥ v f with hu
      have hstep : ∀ g : Fin (k + 1) → Qubits n × Qubits n,
          orderedProd (fun j => unit m (g j) * B j) *ᵥ z =
            unit m (g (Fin.last k)) *ᵥ u (fun j => g j.castSucc) := by
        intro g
        rw [ordProd_succ]
        simp only [hu, hv, Matrix.mulVec_mulVec]
        try rw [Matrix.mul_assoc]
      have hdot : ∀ (p : Qubits n × Qubits n) (a b : Qubits (n + m) → ℂ),
          star (unit m p *ᵥ a) ⬝ᵥ (unit m p *ᵥ b) =
            ∑ r : Qubits m, star (a ((splitEquiv n m).symm (p.2, r))) *
              b ((splitEquiv n m).symm (p.2, r)) := by
        intro p a b
        unfold dotProduct
        rw [← (splitEquiv n m).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [Pi.star_apply, unit_mulVec, unit_mulVec, if_pos rfl, if_pos rfl]
        · intro x _ hx
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [Pi.star_apply, unit_mulVec, if_neg (Ne.symm hx), star_zero, zero_mul]
        · simp
      -- split off the last query
      rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => Qubits n × Qubits n)).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      have hinj : ∀ (p : Qubits n × Qubits n) (f : Fin k → Qubits n × Qubits n),
          Function.Injective (fun j => ((Fin.snocEquiv fun _ => Qubits n × Qubits n) (p, f) j).1) ↔
            Function.Injective (fun j => (f j).1) ∧ p.1 ∉ Set.range (fun j => (f j).1) := by
        intro p f
        have : (fun j => ((Fin.snocEquiv fun _ => Qubits n × Qubits n) (p, f) j).1) =
            Fin.snoc (α := fun _ => Qubits n) (fun j => (f j).1) p.1 := by
          funext j
          induction j using Fin.lastCases with
          | last => simp [Fin.snocEquiv_apply]
          | cast i => simp [Fin.snocEquiv_apply]
        rw [this, Fin.snoc_injective_iff]
      have hterm : ∀ f : Fin k → Qubits n × Qubits n,
          (∑ p : Qubits n × Qubits n,
            if Function.Injective (fun j => ((Fin.snocEquiv fun _ => Qubits n × Qubits n) (p, f) j).1)
            then ∑ σ : Equiv.Perm (Fin (k + 1)),
              star (orderedProd (fun j => unit m
                ((Fin.snocEquiv fun _ => Qubits n × Qubits n) (p, f) (σ j)) * B j) *ᵥ z) ⬝ᵥ
              (orderedProd (fun j => unit m
                ((Fin.snocEquiv fun _ => Qubits n × Qubits n) (p, f) j) * B j) *ᵥ z)
            else 0) =
          ((2 ^ n - k : ℕ) : ℂ) * if Function.Injective (fun j => (f j).1) then
            ∑ τ : Equiv.Perm (Fin k), star (v (f ∘ τ)) ⬝ᵥ v f else 0 := by
        intro f
        by_cases hf : Function.Injective (fun j => (f j).1)
        swap
        · rw [if_neg hf, mul_zero]
          exact Finset.sum_eq_zero fun p _ => if_neg fun h => hf ((hinj p f).mp h).1
        rw [if_pos hf]
        set T : ℂ := ∑ τ : Equiv.Perm (Fin k), star (v (f ∘ τ)) ⬝ᵥ v f with hT
        have hp : ∀ p : Qubits n × Qubits n, p.1 ∉ Set.range (fun j => (f j).1) →
            (∑ σ : Equiv.Perm (Fin (k + 1)),
              star (orderedProd (fun j => unit m
                ((Fin.snocEquiv fun _ => Qubits n × Qubits n) (p, f) (σ j)) * B j) *ᵥ z) ⬝ᵥ
              (orderedProd (fun j => unit m
                ((Fin.snocEquiv fun _ => Qubits n × Qubits n) (p, f) j) * B j) *ᵥ z)) =
            ∑ τ : Equiv.Perm (Fin k), ∑ r : Qubits m,
              star (u (f ∘ τ) ((splitEquiv n m).symm (p.2, r))) *
                u f ((splitEquiv n m).symm (p.2, r)) := by
          intro p hpr
          set g : Fin (k + 1) → Qubits n × Qubits n :=
            (Fin.snocEquiv fun _ => Qubits n × Qubits n) (p, f) with hg
          have hglast : g (Fin.last k) = p := by simp [hg, Fin.snocEquiv_apply]
          have hgcast : ∀ i : Fin k, g i.castSucc = f i := fun i => by
            simp [hg, Fin.snocEquiv_apply]
          have hgi : Function.Injective (fun j => (g j).1) := (hinj p f).mpr ⟨hf, hpr⟩
          rw [sum_fix_last]
          · refine Finset.sum_congr rfl fun τ _ => ?_
            rw [hstep (fun j => g (ext_ τ j)), hstep g]
            simp only [ext_last, ext_castSucc, hglast, hgcast]
            rw [hdot]
            rfl
          · intro σ hσ
            rw [hstep (fun j => g (σ j)), hstep g, hglast]
            unfold dotProduct
            rw [← (splitEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun r _ => ?_
            rw [Pi.star_apply, unit_mulVec, unit_mulVec]
            by_cases h1 : p.1 = x
            · by_cases h2 : (g (σ (Fin.last k))).1 = x
              · refine absurd ?_ hσ
                apply hgi
                show (g (σ (Fin.last k))).1 = (g (Fin.last k)).1
                rw [hglast, h2, h1]
              · rw [if_neg h2, star_zero, zero_mul]
            · rw [if_neg h1, mul_zero]
        have hsum : ∀ τ : Equiv.Perm (Fin k), ∑ b : Qubits n, ∑ r : Qubits m,
            star (u (f ∘ τ) ((splitEquiv n m).symm (b, r))) * u f ((splitEquiv n m).symm (b, r)) =
              star (v (f ∘ τ)) ⬝ᵥ v f := by
          intro τ
          have e : star (u (f ∘ τ)) ⬝ᵥ u f = star (v (f ∘ τ)) ⬝ᵥ v f := by
            simp only [hu]
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              ← Matrix.star_eq_conjTranspose,
              Matrix.mem_unitaryGroup_iff'.mp (hB (Fin.last k)), Matrix.one_mulVec]
          rw [← e]
          unfold dotProduct
          rw [← (splitEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
          rfl
        have hcount : (Finset.univ.filter fun a : Qubits n =>
            a ∉ Set.range (fun j => (f j).1)).card = 2 ^ n - k := by
          have : (Finset.univ.filter fun a : Qubits n => a ∉ Set.range (fun j => (f j).1)) =
              (Finset.univ.image fun j => (f j).1)ᶜ := by
            ext a
            simp
          rw [this, Finset.card_compl, Finset.card_image_of_injective _ hf]
          simp
        rw [Fintype.sum_prod_type]
        have hrow : ∀ a : Qubits n, (∑ b : Qubits n,
            if Function.Injective
              (fun j => ((Fin.snocEquiv fun _ => Qubits n × Qubits n) ((a, b), f) j).1)
            then ∑ σ : Equiv.Perm (Fin (k + 1)),
              star (orderedProd (fun j => unit m
                ((Fin.snocEquiv fun _ => Qubits n × Qubits n) ((a, b), f) (σ j)) * B j) *ᵥ z) ⬝ᵥ
              (orderedProd (fun j => unit m
                ((Fin.snocEquiv fun _ => Qubits n × Qubits n) ((a, b), f) j) * B j) *ᵥ z)
            else 0) = if a ∉ Set.range (fun j => (f j).1) then T else 0 := by
          intro a
          by_cases ha : a ∉ Set.range (fun j => (f j).1)
          · rw [if_pos ha, hT, Finset.sum_congr rfl fun τ _ => (hsum τ).symm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [if_pos ((hinj (a, b) f).mpr ⟨hf, ha⟩), hp (a, b) ha]
          · rw [if_neg ha]
            exact Finset.sum_eq_zero fun b _ => if_neg fun h => ha ((hinj (a, b) f).mp h).2
        rw [Finset.sum_congr rfl fun a _ => hrow a, ← Finset.sum_filter, Finset.sum_const, hcount,
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun f _ => hterm f, ← Finset.mul_sum]
      have := ih (fun j => B j.castSucc) (fun j => hB _)
      have e : (∑ f : Fin k → Qubits n × Qubits n, if Function.Injective (fun j => (f j).1) then
            ∑ τ : Equiv.Perm (Fin k), star (v (f ∘ τ)) ⬝ᵥ v f else 0) =
          ((2 ^ n).descFactorial k : ℂ) * (star z ⬝ᵥ z) := this
      rw [e, Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]

def Jstar (n t : ℕ) : Matrix (Idx n t) (Idx n t) ℂ :=
  match_ ((2 ^ n).descFactorial t) 1

lemma Jstar_trace (htd : t ≤ 2 ^ n) : (Gmat alg 1 * Jstar n t).trace = 1 := by
  set N := (2 ^ n).descFactorial t with hN
  have hN0 : (N : ℂ) ≠ 0 := by
    have : N ≠ 0 := by
      rw [hN, Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    exact_mod_cast this
  have h0 := ref_sum (n := n) alg.anc (WithLp.ofLp (zeroKet (n + alg.anc))) t
    (fun k => (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ))
    (fun k => (alg.A k.castSucc).2)
  have hz : star (WithLp.ofLp (zeroKet (n + alg.anc))) ⬝ᵥ WithLp.ofLp (zeroKet (n + alg.anc))
      = 1 := by
    rw [star_dot_self, nsq_zero, Complex.ofReal_one]
  rw [hz, mul_one] at h0
  have hA : ∀ f g : Fin t → Qubits n × Qubits n,
      star (phi alg f) ⬝ᵥ ((1 : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ) *ᵥ phi alg g)
      = star (orderedProd (fun j => unit alg.anc (f j) *
          (alg.A j.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)) *ᵥ
          WithLp.ofLp (zeroKet (n + alg.anc))) ⬝ᵥ
        (orderedProd (fun j => unit alg.anc (g j) *
          (alg.A j.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)) *ᵥ
          WithLp.ofLp (zeroKet (n + alg.anc))) := by
    intro f g
    rw [Matrix.one_mulVec]
    unfold phi
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec _ _ (alg.A (Fin.last t) :
        Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ),
      ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp (alg.A (Fin.last t)).2, Matrix.one_mulVec]
  have htr : (Gmat alg 1 * Jstar n t).trace = (N : ℂ)⁻¹ * ∑ w' : Idx n t,
      ∑ σ : Equiv.Perm (Fin t), if Function.Injective w'.1 then
        Gmat alg 1 (w'.1 ∘ σ, w'.2 ∘ σ) w' else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    simp only [Jstar, match_, Matrix.of_apply, ← hN]
    have : ∀ w : Idx n t, Gmat alg 1 w w' * ((N : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin t),
          if Function.Injective w'.1 ∧ w.1 = w'.1 ∘ σ then
            (1 : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ) (w.2 ∘ σ.symm) w'.2 else 0) =
        (N : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin t),
          if w = (w'.1 ∘ σ, w'.2 ∘ σ) then
            (if Function.Injective w'.1 then Gmat alg 1 w w' else 0) else 0 := by
      intro w
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hiff : w.2 ∘ σ.symm = w'.2 ↔ w.2 = w'.2 ∘ σ := by
        constructor
        · intro h
          funext i
          have := congrFun h (σ i)
          simpa using this
        · intro h
          funext i
          simp [h]
      simp only [Matrix.one_apply, hiff, Prod.ext_iff]
      by_cases h1 : Function.Injective w'.1 <;> by_cases h2 : w.1 = w'.1 ∘ σ <;>
        by_cases h3 : w.2 = w'.2 ∘ σ <;> simp [h1, h2, h3]
    rw [Finset.sum_congr rfl fun w _ => this w, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  rw [htr]
  have hre : (∑ w' : Idx n t, ∑ σ : Equiv.Perm (Fin t), if Function.Injective w'.1 then
        Gmat alg 1 (w'.1 ∘ σ, w'.2 ∘ σ) w' else 0) = (N : ℂ) := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => Qubits n) (fun _ => Qubits n)).sum_comp,
      ← h0]
    refine Finset.sum_congr rfl fun f _ => ?_
    show (∑ σ : Equiv.Perm (Fin t), if Function.Injective (fun j => (f j).1) then
        Gmat alg 1 ((fun j => (f (σ j)).1), (fun j => (f (σ j)).2))
          ((fun j => (f j).1), (fun j => (f j).2)) else 0) = _
    by_cases h : Function.Injective (fun j => (f j).1)
    · simp only [if_pos h]
      exact Finset.sum_congr rfl fun σ _ => hA (fun j => f (σ j)) f
    · simp only [if_neg h, Finset.sum_const_zero]
  rw [hre, inv_mul_cancel₀ hN0]

/-! ### The criterion -/

def pm (π : Equiv.Perm (Qubits n)) : QMat n := Matrix.of fun x y => if π y = x then 1 else 0

lemma pm_mul (π : Equiv.Perm (Qubits n)) (C : QMat n) (x y : Qubits n) :
    (pm π * C) x y = C (π.symm x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm x)]
  · simp [pm]
  · intro z _ hz
    simp only [pm, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    exact hz (by rw [← h, π.symm_apply_apply])
  · simp

section Crit

variable (ν : Measure (QMat n)) [IsProbabilityMeasure ν]
variable (hu : ∀ᵐ U ∂ν, U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
variable (hperm : ∀ π : Equiv.Perm (Qubits n), Measure.map (fun C => pm π * C) ν = ν)
variable {ι : Type} [Fintype ι] [Nonempty ι] (s : ι → Qubits n → ℂ)
variable (hsreal : ∀ a x, conj (s a x) = s a x) (hsnorm : ∀ a x, ‖s a x‖ = 1)
variable (hsign : ∀ x x' : Fin t → Qubits n, Function.Injective x →
  (Fintype.card ι : ℂ)⁻¹ * ∑ a, (∏ k, s a (x k)) * ∏ k, s a (x' k) =
    if ∃ σ : Equiv.Perm (Fin t), x' = x ∘ σ then 1 else 0)
variable (ξ : Measure (QMat n)) [IsProbabilityMeasure ξ]
variable (hξu : ∀ᵐ U ∂ξ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
variable (hmom : ∀ w w' : Idx n t, Jm ξ w w' =
  ((Fintype.card ι : ℂ)⁻¹ * ∑ a, (∏ k, s a (w.1 k)) * ∏ k, s a (w'.1 k)) * Jm ν w w')

include hu hperm hsign hmom in
lemma Jblock_eq_match :
    Jblock (t := t) ξ Function.Injective = match_ ((2 ^ n).descFactorial t) (Qm ν) := by
  set N := (2 ^ n).descFactorial t with hN
  set D : Finset (Fin t → Qubits n) := Finset.univ.filter Function.Injective with hD
  have hDcard : D.card = N := by
    have e : Fintype.card {x : Fin t → Qubits n // Function.Injective x} = N := by
      rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
        Fintype.card_embedding_eq]
      simp [hN]
    rw [← e, Fintype.card_subtype]
  -- invariance of the `ν` moments under relabelling the outputs
  have hrel : ∀ (π : Equiv.Perm (Qubits n)) (x y x' y' : Fin t → Qubits n),
      Jm ν (π ∘ x, y) (π ∘ x', y') = Jm ν (x, y) (x', y') := by
    intro π x y x' y'
    simp only [Jm, Matrix.of_apply]
    have hc : Continuous (fun U : QMat n => mono U (π ∘ x, y) * conj (mono U (π ∘ x', y'))) :=
      (mono_cont _).mul (Complex.continuous_conj.comp (mono_cont _))
    conv_lhs => rw [← hperm π]
    have hm : Measurable (fun C : QMat n => pm π * C) :=
      (continuous_const.matrix_mul continuous_id).measurable
    haveI : SecondCountableTopology (QMat n) :=
      inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
    simp only [mono, pm_mul, Function.comp_apply, Equiv.symm_apply_apply]
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Jblock, match_, Matrix.of_apply]
  by_cases hx : Function.Injective x
  swap
  · rw [if_neg (fun h => hx h.1)]
    rw [Finset.sum_eq_zero fun σ _ => if_neg fun h => hx h.1, mul_zero]
  by_cases hperm' : ∃ σ : Equiv.Perm (Fin t), x' = x ∘ σ
  swap
  · rw [Finset.sum_eq_zero (s := Finset.univ) fun σ _ => if_neg fun h => hperm' ⟨σ, h.2⟩, mul_zero]
    split_ifs
    · rw [hmom, hsign x x' hx, if_neg hperm', zero_mul]
    · rfl
  obtain ⟨σ, hσ⟩ := hperm'
  have hx' : Function.Injective x' := hσ ▸ hx.comp σ.injective
  rw [if_pos ⟨hx, hx'⟩, hmom, hsign x x' hx, if_pos ⟨σ, hσ⟩, one_mul]
  rw [Finset.sum_eq_single σ]
  rotate_left
  · intro τ _ hτ
    refine if_neg fun h => hτ ?_
    ext i : 1
    have := congrFun (h.2.symm.trans hσ) i
    exact hx this
  · simp
  rw [if_pos ⟨hx, hσ⟩]
  -- `Jm ν` along the orbit
  have horb : ∀ z ∈ D, Jm ν (x, y) (x', y') = Jm ν (z, y) (z ∘ σ, y') := by
    intro z hz
    have hz' : Function.Injective z := (Finset.mem_filter.mp hz).2
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Qubits n), π ∘ x = z := by
      let e : Set.range x ≃ Set.range z :=
        (Equiv.ofInjective x hx).symm.trans (Equiv.ofInjective z hz')
      refine ⟨e.extendSubtype, funext fun i => ?_⟩
      rw [Function.comp_apply, Equiv.extendSubtype_apply_of_mem e (x i) ⟨i, rfl⟩]
      simp only [e, Equiv.trans_apply]
      rw [show (⟨x i, _⟩ : Set.range x) = Equiv.ofInjective x hx i from rfl,
        Equiv.symm_apply_apply]
      rfl
    rw [← hrel π x y x' y', hσ]
    have : π ∘ (x ∘ σ) = z ∘ σ := by rw [← Function.comp_assoc, hπ]
    rw [this, hπ]
  have hsum : (N : ℂ) * Jm ν (x, y) (x', y') = Qm ν (y' ∘ σ.symm) y := by
    have h1 : (N : ℂ) * Jm ν (x, y) (x', y') = ∑ z ∈ D, Jm ν (z, y) (z ∘ σ, y') := by
      rw [← Finset.sum_congr rfl horb, Finset.sum_const, hDcard, nsmul_eq_mul]
    rw [h1]
    simp only [Jm, Qm, Matrix.of_apply, ← hD]
    rw [integral_finsetSum]
    swap
    · intro z _
      exact integ ν hu _ ((Complex.continuous_conj.comp (mono_cont _)).mul (mono_cont _))
    refine Finset.sum_congr rfl fun z _ =>
      integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
    have : mono C (z ∘ σ, y') = mono C (z, y' ∘ σ.symm) := by
      unfold mono
      rw [← Equiv.prod_comp σ (fun k => C (z k) ((y' ∘ σ.symm) k))]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp
    dsimp only
    rw [this, mul_comm]
  have hN0 : (N : ℂ) ≠ 0 := by
    have : 0 < D.card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    rw [hDcard] at this
    exact_mod_cast this.ne'
  rw [← hsum, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

lemma Qm_inv (π : Equiv.Perm (Fin t)) (a b : Fin t → Qubits n) :
    Qm ν (a ∘ π) (b ∘ π) = Qm ν a b := by
  simp only [Qm, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
  dsimp only
  let e : (Fin t → Qubits n) ≃ (Fin t → Qubits n) := Equiv.arrowCongr π.symm (Equiv.refl _)
  have ee : ∀ f, e f = f ∘ π := by
    intro f
    funext i
    simp [e, Equiv.arrowCongr]
  symm
  refine Finset.sum_equiv e (fun z => ?_) (fun z _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ee]
    constructor
    · intro h
      exact h.comp π.injective
    · intro h i j hij
      have := h (a₁ := π.symm i) (a₂ := π.symm j) (by simpa using hij)
      exact π.symm.injective this
  · have : ∀ f g : Fin t → Qubits n, mono C (f ∘ π, g ∘ π) = mono C (f, g) := by
      intro f g
      exact Equiv.prod_comp π (fun k => C (f k) (g k))
    rw [ee, this, this]

include hu hperm hsign hξu hmom in
lemma criterion (htd : t ≤ 2 ^ n) (η : ℝ) (hη : 0 ≤ η) (hc : Coll (t := t) ν η)
    (hM : IsEffect M) :
    |∫ U, acceptProb alg M U ∂ξ - ((Gmat alg M * Jstar n t).trace).re| ≤ η := by
  set N := (2 ^ n).descFactorial t with hN
  -- block diagonality
  have hoff : ∀ w w' : Idx n t, Function.Injective w.1 → ¬ Function.Injective w'.1 →
      Jm ξ w w' = 0 ∧ Jm ξ w' w = 0 := by
    intro w w' h1 h2
    have hs0 : (Fintype.card ι : ℂ)⁻¹ * ∑ a, (∏ k, s a (w.1 k)) * ∏ k, s a (w'.1 k) = 0 := by
      rw [hsign _ _ h1, if_neg]
      rintro ⟨σ, hσ⟩
      exact h2 (hσ ▸ h1.comp σ.injective)
    constructor
    · rw [hmom, hs0, zero_mul]
    · rw [hmom]
      have : (∑ a, (∏ k, s a (w'.1 k)) * ∏ k, s a (w.1 k)) =
          ∑ a, (∏ k, s a (w.1 k)) * ∏ k, s a (w'.1 k) :=
        Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [this, hs0, zero_mul]
  have hsplit : Jm (t := t) ξ = Jblock ξ Function.Injective +
      Jblock ξ (fun x => ¬ Function.Injective x) := by
    ext w w'
    rw [Matrix.add_apply]
    simp only [Jblock, Matrix.of_apply]
    by_cases h1 : Function.Injective w.1 <;> by_cases h2 : Function.Injective w'.1
    · simp [h1, h2]
    · simp [h1, h2, (hoff w w' h1 h2).1]
    · simp [h1, h2, (hoff w' w h2 h1).2]
    · simp [h1, h2]
  have hpsd : (Jm (t := t) ξ - ((1 - η : ℝ) : ℂ) • Jstar n t).PosSemidef := by
    have h1 := match_psd N _ (R_psd (t := t) ν hu η hc) (fun τ a b => by
      have h1 : (1 : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ) (a ∘ τ) (b ∘ τ) =
          (1 : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ) a b := by
        have : a ∘ τ = b ∘ τ ↔ a = b := by
          constructor
          · intro h
            funext i
            simpa using congrFun h (τ.symm i)
          · intro h; rw [h]
        simp only [Matrix.one_apply, this]
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, h1,
        Qm_inv ν])
    rw [match_sub, ← Jblock_eq_match ν hu hperm s hsign ξ hmom] at h1
    have h2 := h1.add (Jblock_psd (t := t) ξ hξu (fun x => ¬ Function.Injective x))
    rw [hsplit]
    rw [Jstar, ← hN, add_sub_right_comm]
    exact h2
  have key : ∀ M' : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ, M'.PosSemidef →
      (1 - η) * ((Gmat alg M' * Jstar n t).trace).re ≤ ∫ U, acceptProb alg M' U ∂ξ ∧
        0 ≤ ((Gmat alg M' * Jstar n t).trace).re := by
    intro M' hM'
    have hG := Gmat_psd alg M' hM'
    have h1 := trace_psd_nonneg _ _ hG hpsd
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
      ← accept_integral alg M' hM'.1 ξ hξu] at h1
    have h2 := (Complex.nonneg_iff.mp h1).1
    rw [Complex.sub_re, Complex.ofReal_re, smul_eq_mul, Complex.re_ofReal_mul] at h2
    refine ⟨by linarith, ?_⟩
    have hJ : (Jstar n t).PosSemidef := by
      refine match_psd _ _ Matrix.PosSemidef.one (fun τ a b => ?_)
      have : a ∘ τ = b ∘ τ ↔ a = b := by
        constructor
        · intro h
          funext i
          simpa using congrFun h (τ.symm i)
        · intro h; rw [h]
      simp only [Matrix.one_apply, this]
    exact (Complex.nonneg_iff.mp (trace_psd_nonneg _ _ hG hJ)).1
  obtain ⟨a1, p1⟩ := key M hM.1
  obtain ⟨a2, p2⟩ := key (1 - M) hM.2
  have hGsub : Gmat alg (1 - M) = Gmat alg 1 - Gmat alg M := by
    rw [Gmat_eq, Gmat_eq, Gmat_eq, Matrix.mul_sub, Matrix.sub_mul]
  have hpsum : ((Gmat alg (1 - M) * Jstar n t).trace).re =
      1 - ((Gmat alg M * Jstar n t).trace).re := by
    rw [hGsub, Matrix.sub_mul, Matrix.trace_sub, Jstar_trace alg htd, Complex.sub_re,
      Complex.one_re]
  have hasum : ∫ U, acceptProb alg (1 - M) U ∂ξ = 1 - ∫ U, acceptProb alg M U ∂ξ := by
    have hH : (1 - M).IsHermitian := hM.2.1
    have e : ((∫ U, acceptProb alg (1 - M) U ∂ξ : ℝ) : ℂ) =
        ((∫ U, acceptProb alg 1 U ∂ξ : ℝ) : ℂ) - ((∫ U, acceptProb alg M U ∂ξ : ℝ) : ℂ) := by
      rw [accept_integral alg _ hH ξ hξu, accept_integral alg _ Matrix.isHermitian_one ξ hξu,
        accept_integral alg _ hM.1.1 ξ hξu, hGsub, Matrix.sub_mul, Matrix.trace_sub]
    have h1 : ∫ U, acceptProb alg 1 U ∂ξ = 1 := by
      have : ∀ᵐ U ∂ξ, acceptProb alg 1 U = 1 := hξu.mono fun U hU => accept_one alg hU
      rw [integral_congr_ae this]
      simp
    rw [h1] at e
    exact_mod_cast e
  rw [hpsum] at a2 p2
  rw [hasum] at a2
  rw [abs_le]
  constructor <;> nlinarith

end Crit

end QuantumHMMR.Dev.T14D
end
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexConjugate

namespace QuantumHMMR.Dev.T14M2

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

/-! ### Fourth moments of a unitarily invariant random vector -/

section Sphere

variable {J : Type*} [Fintype J] [DecidableEq J]
variable (μ : Measure (J → ℂ)) [IsProbabilityMeasure μ] (ρ : ℝ)
variable (hs : ∀ᵐ z ∂μ, ∑ j, ‖z j‖ ^ 2 = ρ)
variable (hinv : ∀ V : Matrix J J ℂ, V ∈ Matrix.unitaryGroup J ℂ →
  Measure.map (fun z => z ᵥ* V) μ = μ)

include hs in
lemma bdd (g : (J → ℂ) → ℂ) (hg : Continuous g) : Integrable g μ := by
  have hK : IsCompact (Metric.closedBall (0 : J → ℂ) (Real.sqrt ρ)) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C (hs.mono fun z hz => hC z ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro j
  apply Real.le_sqrt_of_sq_le
  rw [← hz]
  exact Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

include hinv in
lemma inv_int (V : Matrix J J ℂ) (hV : V ∈ Matrix.unitaryGroup J ℂ) (g : (J → ℂ) → ℂ)
    (hg : Continuous g) : ∫ z, g (z ᵥ* V) ∂μ = ∫ z, g z ∂μ := by
  have hm : Measurable (fun z : J → ℂ => z ᵥ* V) :=
    (Continuous.matrix_vecMul continuous_id continuous_const).measurable
  conv_rhs => rw [← hinv V hV]
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]

noncomputable def mom4 (a b c e : J) : ℂ := ∫ z, z a * z b * conj (z c) * conj (z e) ∂μ

noncomputable def mm (a b : J) : ℂ := mom4 μ a b a b

lemma cont4 (a b c e : J) :
    Continuous (fun z : J → ℂ => z a * z b * conj (z c) * conj (z e)) :=
  (((continuous_apply a).mul (continuous_apply b)).mul
    (Complex.continuous_conj.comp (continuous_apply c))).mul
    (Complex.continuous_conj.comp (continuous_apply e))

def phase (k : J) (ω : ℂ) : Matrix J J ℂ := Matrix.diagonal fun j => if j = k then ω else 1

lemma phase_unitary (k : J) (ω : ℂ) (hω : ω * conj ω = 1) :
    phase k ω ∈ Matrix.unitaryGroup J ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, phase, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  simp only [Pi.star_apply, RCLike.star_def]
  split_ifs
  · exact hω
  · simp

lemma vecMul_phase (z : J → ℂ) (k : J) (ω : ℂ) (j : J) :
    (z ᵥ* phase k ω) j = z j * if j = k then ω else 1 := by
  rw [phase, Matrix.vecMul_diagonal]

include hinv in
lemma mom4_zero (a b c e : J) (h : ¬((a = c ∧ b = e) ∨ (a = e ∧ b = c))) :
    mom4 μ a b c e = 0 := by
  have hI : Complex.I * conj Complex.I = 1 := by simp
  have key : ∀ k : J, mom4 μ a b c e =
      ((if a = k then Complex.I else 1) * (if b = k then Complex.I else 1) *
        conj (if c = k then Complex.I else 1) * conj (if e = k then Complex.I else 1)) *
        mom4 μ a b c e := by
    intro k
    unfold mom4
    conv_lhs => rw [← inv_int μ hinv (phase k Complex.I) (phase_unitary k _ hI) _ (cont4 a b c e)]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [vecMul_phase, map_mul]
    ring
  have hne : ∀ x : ℂ, x ≠ 1 → mom4 μ a b c e = x * mom4 μ a b c e → mom4 μ a b c e = 0 := by
    intro x hx hm
    have : (1 - x) * mom4 μ a b c e = 0 := by
      rw [sub_mul, one_mul, ← hm, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hx))
  have hI1 : Complex.I ≠ 1 := fun hh => by simpa using congrArg Complex.im hh
  have hI2 : -Complex.I ≠ 1 := fun hh => by simpa using congrArg Complex.im hh
  have hI3 : (-1 : ℂ) ≠ 1 := by norm_num
  have h11 : ∀ k : J, (a = k → b = k → c = k → e = k → False) → True := fun _ _ => trivial
  -- some label occurs a different number of times on the two sides
  by_cases hac : a = c
  · have hbe : b ≠ e := fun hh => h (Or.inl ⟨hac, hh⟩)
    subst hac
    by_cases hba : b = a
    · have hea : e ≠ a := fun hh => hbe (hba.trans hh.symm)
      refine hne _ ?_ (key a)
      simp [hba, hea, hI1]
    · refine hne _ ?_ (key b)
      have hab : a ≠ b := Ne.symm hba
      simp [hab, Ne.symm hbe, hI1]
  · by_cases hae : a = e
    · have hbc : b ≠ c := fun hh => h (Or.inr ⟨hae, hh⟩)
      subst hae
      have hca : c ≠ a := Ne.symm hac
      by_cases hba : b = a
      · refine hne _ ?_ (key a)
        simp [hba, hca, hI1]
      · refine hne _ ?_ (key b)
        have hab : a ≠ b := Ne.symm hba
        simp [hab, Ne.symm hbc, hI1]
    · refine hne _ ?_ (key a)
      have hca : c ≠ a := Ne.symm hac
      have hea : e ≠ a := Ne.symm hae
      by_cases hba : b = a
      · have : Complex.I * Complex.I = -1 := Complex.I_mul_I
        simp [hba, hca, hea, this, hI3]
      · simp [hba, hca, hea, hI1]

def pmat (σ : Equiv.Perm J) : Matrix J J ℂ := Matrix.of fun i j => if σ j = i then 1 else 0

lemma vecMul_pmat (z : J → ℂ) (σ : Equiv.Perm J) (j : J) : (z ᵥ* pmat σ) j = z (σ j) := by
  simp only [Matrix.vecMul, dotProduct, pmat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ]
  simp

lemma pmat_unitary (σ : Equiv.Perm J) : pmat σ ∈ Matrix.unitaryGroup J ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, pmat, Matrix.of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_ite_eq Finset.univ]
  simp [σ.injective.eq_iff, eq_comm]

include hinv in
lemma mm_perm (σ : Equiv.Perm J) (a b : J) : mm μ (σ a) (σ b) = mm μ a b := by
  unfold mm mom4
  conv_rhs => rw [← inv_int μ hinv (pmat σ) (pmat_unitary σ) _ (cont4 a b a b)]
  simp only [vecMul_pmat]

/-- The Hadamard rotation of the two coordinates `a ≠ b`. -/
noncomputable def rot (a b : J) : Matrix J J ℂ :=
  Matrix.of fun i j =>
    if i = a then (if j = a then ((Real.sqrt 2)⁻¹ : ℂ) else if j = b then ((Real.sqrt 2)⁻¹ : ℂ) else 0)
    else if i = b then
      (if j = a then ((Real.sqrt 2)⁻¹ : ℂ) else if j = b then -((Real.sqrt 2)⁻¹ : ℂ) else 0)
    else if i = j then 1 else 0

lemma half_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

lemma vecMul_rot_a (z : J → ℂ) (a b : J) (hab : a ≠ b) :
    (z ᵥ* rot a b) a = ((Real.sqrt 2)⁻¹ : ℂ) * (z a + z b) := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ a) (Finset.mem_univ b) hab]
  · simp only [rot, Matrix.of_apply, if_true, if_neg hab.symm]
    ring
  · intro i _ hi
    simp [rot, hi.1, hi.2]

lemma rot_unitary (a b : J) (hab : a ≠ b) : rot a b ∈ Matrix.unitaryGroup J ℂ := by
  have hherm : star (rot a b) = rot a b := by
    ext i j
    rw [Matrix.star_apply]
    simp only [rot, Matrix.of_apply]
    by_cases hia : i = a
    · subst hia
      by_cases hja : j = i
      · subst hja
        simp
      · by_cases hjb : j = b
        · subst hjb
          simp [hja]
        · simp [hja, hjb, Ne.symm hja]
    · by_cases hib : i = b
      · subst hib
        by_cases hja : j = a
        · subst hja
          simp [hia]
        · by_cases hjb : j = i
          · subst hjb
            simp [hia]
          · simp [hia, hja, hjb, Ne.symm hjb]
      · by_cases hja : j = a
        · subst hja
          simp [hia, hib, Ne.symm hia]
        · by_cases hjb : j = b
          · subst hjb
            simp [hia, hib, Ne.symm hib]
          · by_cases hij : i = j
            · subst hij
              simp [hia, hib]
            · simp [hia, hib, hja, hjb, hij, Ne.symm hij]
  rw [Matrix.mem_unitaryGroup_iff, hherm]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i = a ∨ i = b
  · have hsum : ∑ k, rot a b i k * rot a b k j =
        rot a b i a * rot a b a j + rot a b i b * rot a b b j := by
      refine Finset.sum_eq_add_of_mem a b (Finset.mem_univ a) (Finset.mem_univ b) hab
        fun k _ hk => ?_
      have : rot a b i k = 0 := by
        rcases hi with h | h
        · simp [rot, h, hk.1, hk.2]
        · simp [rot, h, hab.symm, hk.1, hk.2]
      rw [this, zero_mul]
    have h2 := half_sq
    rw [hsum]
    by_cases hja : j = a
    · subst hja
      rcases hi with h | h
      · subst h
        simp only [rot, Matrix.of_apply, if_true, if_neg hab, if_neg hab.symm, h2]
        norm_num
      · subst h
        simp only [rot, Matrix.of_apply, if_true, if_neg hab, if_neg hab.symm, mul_neg, neg_mul, h2]
        norm_num
    · by_cases hjb : j = b
      · subst hjb
        rcases hi with h | h
        · subst h
          simp only [rot, Matrix.of_apply, if_true, if_neg hab, if_neg hab.symm, mul_neg, neg_mul,
            h2]
          norm_num
        · subst h
          simp only [rot, Matrix.of_apply, if_true, if_neg hab, if_neg hab.symm, mul_neg, neg_mul,
            neg_neg, h2]
          norm_num
      · have e1 : rot a b a j = 0 := by simp [rot, hja, hjb]
        have e2 : rot a b b j = 0 := by simp [rot, hab.symm, hja, hjb]
        have : i ≠ j := by
          rcases hi with h | h
          · rw [h]; exact Ne.symm hja
          · rw [h]; exact Ne.symm hjb
        rw [e1, e2, if_neg this]
        ring
  · rw [not_or] at hi
    have hr : ∀ k, rot a b i k = if i = k then 1 else 0 := fun k => by
      simp [rot, hi.1, hi.2]
    simp only [hr, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ, if_pos (Finset.mem_univ _)]
    simp [rot, hi.1, hi.2]

include hs hinv in
lemma mm_diag (a b : J) (hab : a ≠ b) : mm μ a a = 2 * mm μ a b := by
  have hR := rot_unitary a b hab
  have h1 : mm μ a a = ∫ z, (1 / 4 : ℂ) *
      ((z a + z b) * (z a + z b) * conj (z a + z b) * conj (z a + z b)) ∂μ := by
    unfold mm mom4
    conv_lhs => rw [← inv_int μ hinv (rot a b) hR _ (cont4 a a a a)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [vecMul_rot_a z a b hab, map_mul]
    have : conj ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
    rw [this]
    have h2 := half_sq
    linear_combination ((z a + z b) * (z a + z b) * (conj (z a + z b)) * (conj (z a + z b)) *
      (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) + 1 / 2)) * h2
  have hi : ∀ p q r s : J, Integrable (fun z : J → ℂ => z p * z q * conj (z r) * conj (z s)) μ :=
    fun p q r s => bdd μ ρ hs _ (cont4 p q r s)
  have h2 : ∫ z, (z a + z b) * (z a + z b) * conj (z a + z b) * conj (z a + z b) ∂μ =
      ∑ p ∈ ({a, b} : Finset J), ∑ q ∈ ({a, b} : Finset J), ∑ r ∈ ({a, b} : Finset J),
        ∑ s ∈ ({a, b} : Finset J), mom4 μ p q r s := by
    have e : ∀ z : J → ℂ, (z a + z b) * (z a + z b) * conj (z a + z b) * conj (z a + z b) =
        ∑ p ∈ ({a, b} : Finset J), ∑ q ∈ ({a, b} : Finset J), ∑ r ∈ ({a, b} : Finset J),
          ∑ s ∈ ({a, b} : Finset J), z p * z q * conj (z r) * conj (z s) := by
      intro z
      simp only [Finset.sum_pair hab, map_add]
      ring
    simp only [e, mom4]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hi p q r s]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun s _ => hi p q r s]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hi p q r s]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => hi p q r s]
  rw [integral_const_mul, h2] at h1
  have hbb : mm μ b b = mm μ a a := by
    have := mm_perm μ hinv (Equiv.swap a b) a a
    rwa [Equiv.swap_apply_left] at this
  have hsw : ∀ p q : J, mom4 μ p q q p = mom4 μ p q p q ∧ mom4 μ q p p q = mom4 μ p q p q ∧
      mom4 μ q p q p = mom4 μ p q p q := by
    intro p q
    refine ⟨?_, ?_, ?_⟩ <;>
    · unfold mom4
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
  have z0 : ∀ p q r s : J, ¬((p = r ∧ q = s) ∨ (p = s ∧ q = r)) → mom4 μ p q r s = 0 :=
    mom4_zero μ hinv
  have hba := hab.symm
  simp only [Finset.sum_pair hab] at h1
  rw [z0 a a a b (by simp [hab, hba]), z0 a a b a (by simp [hab, hba]),
    z0 a a b b (by simp [hab, hba]), z0 a b a a (by simp [hab, hba]),
    z0 a b b b (by simp [hab, hba]), z0 b a a a (by simp [hab, hba]),
    z0 b a b b (by simp [hab, hba]), z0 b b a a (by simp [hab, hba]),
    z0 b b a b (by simp [hab, hba]), z0 b b b a (by simp [hab, hba]),
    (hsw a b).1, (hsw a b).2.1, (hsw a b).2.2] at h1
  have ea : mom4 μ a a a a = mm μ a a := rfl
  have eb : mom4 μ b b b b = mm μ a a := hbb
  have eab : mom4 μ a b a b = mm μ a b := rfl
  rw [ea, eb, eab] at h1
  linear_combination (2 : ℂ) * h1

include hs hinv in
/-- The fourth-moment bound. -/
lemma two_copy (hρ : 0 ≤ ρ) (w : J → J → ℂ) :
    ∫ z, ‖∑ a, ∑ b, z a * z b * w a b‖ ^ 2 ∂μ ≤
      2 * ρ ^ 2 / ((Fintype.card J : ℝ) * ((Fintype.card J : ℝ) + 1)) *
        ∑ a, ∑ b, ‖w a b‖ ^ 2 := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp
  obtain ⟨a0⟩ := hJ
  set N := Fintype.card J with hN
  have hN1 : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨a0⟩
  have hi : ∀ p q r s : J, Integrable (fun z : J → ℂ => z p * z q * conj (z r) * conj (z s)) μ :=
    fun p q r s => bdd μ ρ hs _ (cont4 p q r s)
  have hdiag : ∀ a, mm μ a a = mm μ a0 a0 := by
    intro a
    have := mm_perm μ hinv (Equiv.swap a0 a) a0 a0
    rwa [Equiv.swap_apply_left] at this
  -- the off-diagonal value
  obtain ⟨β, hoff, hα⟩ : ∃ β : ℂ, (∀ a b : J, a ≠ b → mm μ a b = β) ∧ mm μ a0 a0 = 2 * β := by
    by_cases h2 : ∃ b0 : J, b0 ≠ a0
    · obtain ⟨b0, hb0⟩ := h2
      have hconst : ∀ a b : J, a ≠ b → mm μ a b = mm μ a0 b0 := by
        intro a b hab
        have h1 := mm_perm μ hinv (Equiv.swap a0 a) a0 (Equiv.swap a0 a b)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
        rw [h1]
        set b' := Equiv.swap a0 a b with hb'
        have hb'0 : a0 ≠ b' := by
          intro h
          apply hab
          have := congrArg (Equiv.swap a0 a) h
          rwa [Equiv.swap_apply_left, hb', Equiv.swap_apply_self] at this
        have h2 := mm_perm μ hinv (Equiv.swap b0 b') a0 b0
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hb0) hb'0] at h2
        exact h2
      exact ⟨mm μ a0 b0, hconst, mm_diag μ ρ hs hinv a0 b0 (Ne.symm hb0)⟩
    · push Not at h2
      refine ⟨mm μ a0 a0 / 2, fun a b hab => ?_, by ring⟩
      exact absurd ((h2 a).trans (h2 b).symm) hab
  have hmm : ∀ a b : J, mm μ a b = β * (1 + if a = b then 1 else 0) := by
    intro a b
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, hdiag, hα]
      ring
    · rw [if_neg h, hoff a b h]
      ring
  -- normalisation
  have hnorm : (ρ : ℂ) ^ 2 = β * (N * (N + 1)) := by
    have h1 : ∫ z, ∑ a, ∑ b, z a * z b * conj (z a) * conj (z b) ∂μ = (ρ : ℂ) ^ 2 := by
      have : ∀ᵐ z ∂μ, ∑ a, ∑ b, z a * z b * conj (z a) * conj (z b) = (ρ : ℂ) ^ 2 := by
        refine hs.mono fun z hz => ?_
        have : (ρ : ℂ) = ∑ a, z a * conj (z a) := by
          rw [← hz]
          push_cast
          exact Finset.sum_congr rfl fun a _ => (Complex.mul_conj' _).symm
        rw [this, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [integral_congr_ae this]
      simp
    rw [← h1, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b a b]
    have : ∀ a : J, ∫ z, ∑ b, z a * z b * conj (z a) * conj (z b) ∂μ = β * (N + 1) := by
      intro a
      rw [integral_finsetSum _ fun b _ => hi a b a b]
      have : ∀ b, ∫ z, z a * z b * conj (z a) * conj (z b) ∂μ = mm μ a b := fun b => rfl
      simp only [this, hmm, mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, ← hN]
      ring
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    ring
  -- the form
  have hM : ∀ a b c e : J, mom4 μ a b c e =
      β * ((if a = c ∧ b = e then 1 else 0) + if a = e ∧ b = c then 1 else 0) := by
    intro a b c e
    by_cases h : (a = c ∧ b = e) ∨ (a = e ∧ b = c)
    · have hmom : mom4 μ a b c e = mm μ a b := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; rfl
        · rw [← h1, ← h2]
          unfold mm mom4
          exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
      rw [hmom, hmm]
      by_cases hab : a = b
      · subst hab
        have h' : a = c ∧ a = e := by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
        rw [← h'.1, ← h'.2]
        simp only [and_self, if_true]
      · have hba : b ≠ a := Ne.symm hab
        have e1 : ((if a = c ∧ b = e then (1 : ℂ) else 0) + if a = e ∧ b = c then 1 else 0) = 1 := by
          rcases h with h' | h'
          · have : ¬(a = e ∧ b = c) := fun h'' => hab (h'.1.trans h''.2.symm)
            rw [if_pos h', if_neg this, add_zero]
          · have : ¬(a = c ∧ b = e) := fun h'' => hab (h''.1.trans h'.2.symm)
            rw [if_neg this, if_pos h', zero_add]
        rw [e1, if_neg hab, add_zero]
    · rw [mom4_zero μ hinv a b c e h]
      rw [not_or] at h
      simp [h.1, h.2]
  have hform : ((∫ z, ‖∑ a, ∑ b, z a * z b * w a b‖ ^ 2 ∂μ : ℝ) : ℂ) =
      β * ∑ a, ∑ b, w a b * (conj (w a b) + conj (w b a)) := by
    have e : ∀ z : J → ℂ, ((‖∑ a, ∑ b, z a * z b * w a b‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ∑ b, ∑ c, ∑ e, (w a b * conj (w c e)) * (z a * z b * conj (z c) * conj (z e)) := by
      intro z
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      simp only [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [map_mul]
      ring
    have hi' : ∀ a b c e : J, Integrable (fun z : J → ℂ =>
        (w a b * conj (w c e)) * (z a * z b * conj (z c) * conj (z e))) μ :=
      fun a b c e => (hi a b c e).const_mul _
    rw [← integral_complex_ofReal]
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun e _ => hi' a b c e,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun e _ => hi' a b c e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun e _ => hi' a b c e]
    have : ∀ c, ∫ z, ∑ e, (w a b * conj (w c e)) * (z a * z b * conj (z c) * conj (z e)) ∂μ =
        ∑ e, (w a b * conj (w c e)) * mom4 μ a b c e := by
      intro c
      rw [integral_finsetSum _ fun e _ => hi' a b c e]
      exact Finset.sum_congr rfl fun e _ => integral_const_mul _ _
    simp only [this, hM, ite_and, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    have s1 : (∑ c, ∑ e, if a = c then (if b = e then w a b * conj (w c e) * β else 0) else 0) =
        w a b * conj (w a b) * β := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    have s2 : (∑ c, ∑ e, if a = e then (if b = c then w a b * conj (w c e) * β else 0) else 0) =
        w a b * conj (w b a) * β := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    rw [s1, s2]
    ring
  -- symmetrise and bound
  have hsym : (∑ a, ∑ b, w a b * (conj (w a b) + conj (w b a))) =
      (((∑ a, ∑ b, ‖w a b + w b a‖ ^ 2) / 2 : ℝ) : ℂ) := by
    have e1 : (∑ a, ∑ b, w b a * (conj (w b a) + conj (w a b))) =
        ∑ a, ∑ b, w a b * (conj (w a b) + conj (w b a)) :=
      Finset.sum_comm
    have e2 : (((∑ a, ∑ b, ‖w a b + w b a‖ ^ 2) : ℝ) : ℂ) =
        (∑ a, ∑ b, w a b * (conj (w a b) + conj (w b a))) +
          ∑ a, ∑ b, w b a * (conj (w b a) + conj (w a b)) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Complex.mul_conj', map_add]
      ring
    rw [Complex.ofReal_div, e2, e1]
    push_cast
    ring
  have hβ : β = ((ρ ^ 2 / (N * (N + 1)) : ℝ) : ℂ) := by
    have : ((N : ℂ) * (N + 1)) ≠ 0 := by
      have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have h2 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
      exact mul_ne_zero h1 h2
    push_cast
    rw [eq_div_iff this, hnorm]
  rw [hsym, hβ, ← Complex.ofReal_mul, Complex.ofReal_inj] at hform
  rw [hform]
  have hle : ∑ a, ∑ b, ‖w a b + w b a‖ ^ 2 ≤ 4 * ∑ a, ∑ b, ‖w a b‖ ^ 2 := by
    have h1 : ∀ a b, ‖w a b + w b a‖ ^ 2 ≤ 2 * ‖w a b‖ ^ 2 + 2 * ‖w b a‖ ^ 2 := by
      intro a b
      have := norm_add_le (w a b) (w b a)
      nlinarith [norm_nonneg (w a b + w b a), sq_nonneg (‖w a b‖ - ‖w b a‖)]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a b => ‖w b a‖ ^ 2)]
    ring
  have hc : 0 ≤ ρ ^ 2 / ((N : ℝ) * (N + 1)) := by positivity
  calc ρ ^ 2 / ((N : ℝ) * (N + 1)) * ((∑ a, ∑ b, ‖w a b + w b a‖ ^ 2) / 2)
      ≤ ρ ^ 2 / ((N : ℝ) * (N + 1)) * (2 * ∑ a, ∑ b, ‖w a b‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
    _ = _ := by ring

include hs hinv in
/-- The second-moment identity bound. -/
lemma one_copy (hρ : 0 ≤ ρ) (v : J → ℂ) :
    ∫ z, ‖∑ a, z a * v a‖ ^ 2 ∂μ = ρ / (Fintype.card J : ℝ) * ∑ a, ‖v a‖ ^ 2 := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp
  obtain ⟨a0⟩ := hJ
  set N := Fintype.card J with hN
  have hN1 : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨a0⟩
  have hc : ∀ a b : J, Continuous (fun z : J → ℂ => z a * conj (z b)) := fun a b =>
    (continuous_apply a).mul (Complex.continuous_conj.comp (continuous_apply b))
  have hi : ∀ a b : J, Integrable (fun z : J → ℂ => z a * conj (z b)) μ := fun a b =>
    bdd μ ρ hs _ (hc a b)
  set β : ℂ := ∫ z, z a0 * conj (z a0) ∂μ with hβ
  have hM : ∀ a b : J, ∫ z, z a * conj (z b) ∂μ = if a = b then β else 0 := by
    intro a b
    split_ifs with h
    · subst h
      rw [hβ]
      conv_rhs => rw [← inv_int μ hinv (pmat (Equiv.swap a0 a)) (pmat_unitary _) _ (hc a0 a0)]
      simp only [vecMul_pmat, Equiv.swap_apply_left]
    · have hI : Complex.I * conj Complex.I = 1 := by simp
      have h1 : ∫ z, z a * conj (z b) ∂μ = Complex.I * ∫ z, z a * conj (z b) ∂μ := by
        conv_lhs => rw [← inv_int μ hinv (phase a Complex.I) (phase_unitary a _ hI) _ (hc a b)]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [vecMul_phase, if_neg (Ne.symm h), mul_one, if_true]
        ring
      have h2 : (1 - Complex.I) * ∫ z, z a * conj (z b) ∂μ = 0 := by
        rw [sub_mul, one_mul, ← h1, sub_self]
      refine (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr fun hh => ?_)
      simpa using congrArg Complex.im hh
  have hnorm : (ρ : ℂ) = N * β := by
    have h1 : ∫ z, ∑ a, z a * conj (z a) ∂μ = (ρ : ℂ) := by
      have : ∀ᵐ z ∂μ, ∑ a, z a * conj (z a) = (ρ : ℂ) := by
        refine hs.mono fun z hz => ?_
        rw [← hz]
        push_cast
        exact Finset.sum_congr rfl fun a _ => Complex.mul_conj' _
      rw [integral_congr_ae this]
      simp
    rw [← h1, integral_finsetSum _ fun a _ => hi a a]
    simp only [hM, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
  have hβ' : β = ((ρ / N : ℝ) : ℂ) := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast
    rw [eq_div_iff this, hnorm, mul_comm]
  have hform : ((∫ z, ‖∑ a, z a * v a‖ ^ 2 ∂μ : ℝ) : ℂ) = β * ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    have e : ∀ z : J → ℂ, ((‖∑ a, z a * v a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ∑ b, (v a * conj (v b)) * (z a * conj (z b)) := by
      intro z
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]
      ring
    rw [← integral_complex_ofReal]
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).const_mul _,
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hi a b).const_mul _]
    simp only [integral_const_mul, hM, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Complex.mul_conj', Complex.ofReal_pow, mul_comm]
  rw [hβ', ← Complex.ofReal_mul, Complex.ofReal_inj] at hform
  exact hform

end Sphere

/-! ### The two-copy collision bounds -/

open QuantumHMMR.Dev.L41

variable {n : ℕ}

local instance qmatBorel2 (n : ℕ) : SecondCountableTopology (QMat n) :=
  inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))

lemma row_cont (x : Qubits n) : Continuous (fun B : QMat n => (B x : Qubits n → ℂ)) :=
  continuous_apply x

lemma row_norm {U : QMat n} (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (x : Qubits n) :
    ∑ a, ‖U x a‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have : ((∑ a, ‖U x a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.star_apply]
    exact (Complex.mul_conj' _).symm
  exact_mod_cast this

lemma amp_cont (x : Qubits n) (w : Qubits n → Qubits n → ℂ) :
    Continuous (fun B : QMat n => ‖∑ a, ∑ b, B x a * B x b * w a b‖ ^ 2) := by
  refine (Continuous.norm (continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => ?_)).pow 2
  exact ((continuous_apply_apply x a).mul (continuous_apply_apply x b)).mul continuous_const

lemma integ_unit (ξ : Measure (QMat n)) [IsProbabilityMeasure ξ]
    (hu : ∀ᵐ U ∂ξ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (g : QMat n → ℝ) (hg : Continuous g) :
    Integrable g ξ := by
  have hK : IsCompact (Matrix.unitaryGroup (Qubits n) ℂ : Set (QMat n)) := by
    open scoped Matrix.Norms.Elementwise in
    have hc : IsClosed (Matrix.unitaryGroup (Qubits n) ℂ : Set (QMat n)) := isClosed_unitary
    open scoped Matrix.Norms.Elementwise in
    refine (isCompact_closedBall (0 : QMat n) 1).of_isClosed_subset hc ?_
    intro U hU
    simpa [Metric.mem_closedBall, dist_zero_right] using entrywise_sup_norm_bound_of_unitary hU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (hu.mono fun U hU => hC U hU)

theorem two_copy_full (ξ : Measure (QMat n)) [IsProbabilityMeasure ξ]
    (hu : ∀ᵐ U ∂ξ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (hR : ∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
      Measure.map (fun B => B * V) ξ = ξ)
    (w : Qubits n → Qubits n → ℂ) :
    ∫ B, ∑ x : Qubits n, ‖∑ a, ∑ b, B x a * B x b * w a b‖ ^ 2 ∂ξ ≤
      2 / 2 ^ n * ∑ a, ∑ b, ‖w a b‖ ^ 2 := by
  set W : ℝ := ∑ a, ∑ b, ‖w a b‖ ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set d : ℝ := 2 ^ n with hd
  have hd0 : 0 < d := by positivity
  have hcard : (Fintype.card (Qubits n) : ℝ) = d := by simp [hd]
  have hx : ∀ x : Qubits n, ∫ B, ‖∑ a, ∑ b, B x a * B x b * w a b‖ ^ 2 ∂ξ ≤
      2 / (d * (d + 1)) * W := by
    intro x
    set μ : Measure (Qubits n → ℂ) := ξ.map (fun B => B x) with hμ
    have hm : Measurable (fun B : QMat n => (B x : Qubits n → ℂ)) := (row_cont x).measurable
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
    have hs : ∀ᵐ z ∂μ, ∑ j, ‖z j‖ ^ 2 = (1 : ℝ) := by
      rw [hμ, ae_map_iff hm.aemeasurable]
      · exact hu.mono fun U hU => row_norm hU x
      · exact (isClosed_eq (continuous_finsetSum _ fun j _ => (continuous_apply j).norm.pow 2)
          continuous_const).measurableSet
    have hinv : ∀ V : Matrix (Qubits n) (Qubits n) ℂ, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
        Measure.map (fun z => z ᵥ* V) μ = μ := by
      intro V hV
      have hmv : Measurable (fun z : Qubits n → ℂ => z ᵥ* V) :=
        (Continuous.matrix_vecMul continuous_id continuous_const).measurable
      have hmm' : Measurable (fun B : QMat n => B * V) :=
        (continuous_id.matrix_mul continuous_const).measurable
      rw [hμ, Measure.map_map hmv hm]
      have : (fun z : Qubits n → ℂ => z ᵥ* V) ∘ (fun B : QMat n => (B x : Qubits n → ℂ)) =
          (fun B : QMat n => (B x : Qubits n → ℂ)) ∘ (fun B => B * V) := by
        funext B
        rfl
      rw [this, ← Measure.map_map hm hmm', hR V hV]
    have h := two_copy μ 1 hs hinv zero_le_one w
    have hcont : Continuous (fun z : Qubits n → ℂ => ‖∑ a, ∑ b, z a * z b * w a b‖ ^ 2) :=
      (Continuous.norm (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        ((continuous_apply a).mul (continuous_apply b)).mul continuous_const)).pow 2
    rw [hμ, integral_map hm.aemeasurable hcont.aestronglyMeasurable] at h
    rw [hcard] at h
    simpa using h
  rw [integral_finsetSum _ fun x _ => integ_unit ξ hu _ (amp_cont x w)]
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have : d * (2 / (d * (d + 1)) * W) = 2 / (d + 1) * W := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left zero_le_two hd0 (by linarith)) hW0

/-! #### The stabilizer of `|+ⁿ⟩` -/

noncomputable def had (n : ℕ) : QMat n :=
  Matrix.of fun x y => ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ∏ i, if x i && y i then (-1 : ℂ) else 1

lemma had_symm (x y : Qubits n) : had n x y = had n y x := by
  simp only [had, Matrix.of_apply, Bool.and_comm]

lemma had_star : star (had n) = had n := by
  ext x y
  rw [Matrix.star_apply, had_symm]
  simp [had, apply_ite conj]

lemma sqrt_inv_sq (n : ℕ) :
    ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n))⁻¹ : ℂ) = (2 ^ n : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

lemma had_sq : had n * had n = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have e : ∀ z : Qubits n, had n x z * had n z y = (2 ^ n : ℂ)⁻¹ *
      ∏ i, ((if x i && z i then (-1 : ℂ) else 1) * if z i && y i then (-1 : ℂ) else 1) := by
    intro z
    simp only [had, Matrix.of_apply]
    rw [mul_mul_mul_comm, sqrt_inv_sq, Finset.prod_mul_distrib]
  simp only [e]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (if x i && b then (-1 : ℂ) else 1) * if b && y i then (-1 : ℂ) else 1)]
  have h1 : ∀ i : Fin n, (∑ b : Bool,
      (if x i && b then (-1 : ℂ) else 1) * if b && y i then (-1 : ℂ) else 1) =
      if x i = y i then 2 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases x i <;> cases y i <;> norm_num
  simp only [h1]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]

lemma had_unitary : had n ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, had_star, had_sq]

abbrev o (n : ℕ) : Qubits n := fun _ => false

lemma had_o (x : Qubits n) : had n x (o n) = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) := by
  simp [had]

lemma plus_ofLp (x : Qubits n) :
    WithLp.ofLp (uniformState (Qubits n)) x = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) := by
  unfold uniformState
  simp

lemma four_phase (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 + ‖a + Complex.I * b + Complex.I ^ 2 * c‖ ^ 2 +
      ‖a + (-1) * b + (-1) ^ 2 * c‖ ^ 2 + ‖a + (-Complex.I) * b + (-Complex.I) ^ 2 * c‖ ^ 2 =
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  simp only [Complex.sq_norm]
  simp only [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  ring

theorem two_copy_stab (β : Measure (QMat n)) [IsProbabilityMeasure β]
    (hsupp : ∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
      act B (uniformState (Qubits n)) = uniformState (Qubits n))
    (hR : ∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
      act V (uniformState (Qubits n)) = uniformState (Qubits n) →
      Measure.map (fun B => B * V) β = β)
    (w : Qubits n → Qubits n → ℂ) :
    ∫ B, ∑ x : Qubits n, ‖∑ a, ∑ b, B x a * B x b * w a b‖ ^ 2 ∂β ≤
      2 / 2 ^ n * ∑ a, ∑ b, ‖w a b‖ ^ 2 := by
  classical
  have hu : ∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ := hsupp.mono fun _ h => h.1
  set W : ℝ := ∑ a, ∑ b, ‖w a b‖ ^ 2 with hW
  set d : ℝ := 2 ^ n with hd
  have hd0 : 0 < d := by positivity
  have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num)
  set c : ℂ := ((Real.sqrt (2 ^ n))⁻¹ : ℂ) with hc
  have hcc : c * c = (d : ℂ)⁻¹ := by
    rw [hc, sqrt_inv_sq, hd]
    push_cast
    rfl
  have hcn : ‖c‖ ^ 2 = d⁻¹ := by
    rw [sq, ← norm_mul, hcc, norm_inv, Complex.norm_of_nonneg hd0.le]
  set H := had n with hH
  -- the transformed form
  set w' : Qubits n → Qubits n → ℂ := fun y z => ∑ a, ∑ b, H y a * H z b * w a b with hw'
  have hW' : ∑ y, ∑ z, ‖w' y z‖ ^ 2 = W := by
    have hK : Matrix.kroneckerMap (· * ·) H H ∈
        Matrix.unitaryGroup (Qubits n × Qubits n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, hH, had_star, had_sq,
        Matrix.one_kronecker_one]
    have h := nsq_unitary hK (fun p => w p.1 p.2)
    unfold nsq at h
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    rw [hW, ← h]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [hw', Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have hamp : ∀ (B : QMat n) (x : Qubits n), ∑ a, ∑ b, B x a * B x b * w a b =
      ∑ y, ∑ z, (B * H) x y * (B * H) x z * w' y z := by
    intro B x
    have hr : ∀ a, B x a = ∑ y, (B * H) x y * H y a := by
      intro a
      have : (B * H) * H = B := by rw [Matrix.mul_assoc, hH, had_sq, Matrix.mul_one]
      conv_lhs => rw [← this]
      rfl
    have e : ∀ a b, B x a * B x b * w a b =
        ∑ y, ∑ z, (B * H) x y * (B * H) x z * (H y a * H z b * w a b) := by
      intro a b
      rw [hr a, hr b, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    simp only [e, hw', Finset.mul_sum]
    calc ∑ a, ∑ b, ∑ y, ∑ z, (B * H) x y * (B * H) x z * (H y a * H z b * w a b)
        = ∑ a, ∑ y, ∑ b, ∑ z, (B * H) x y * (B * H) x z * (H y a * H z b * w a b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ y, ∑ a, ∑ b, ∑ z, (B * H) x y * (B * H) x z * (H y a * H z b * w a b) :=
          Finset.sum_comm
      _ = ∑ y, ∑ a, ∑ z, ∑ b, (B * H) x y * (B * H) x z * (H y a * H z b * w a b) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_comm
  set J := {j : Qubits n // j ≠ o n} with hJ
  have hJcard : (Fintype.card J : ℝ) = d - 1 := by
    have h1 : Fintype.card J = 2 ^ n - 1 := by
      show Fintype.card {j : Qubits n // j ≠ o n} = 2 ^ n - 1
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      simp
    rw [h1, Nat.cast_sub Nat.one_le_two_pow, hd]
    simp
  have hsplit : ∀ f : Qubits n → ℂ, ∑ y, f y = f (o n) + ∑ j : J, f j := by
    intro f
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (o n)), add_comm]
    congr 1
    exact Finset.sum_subtype _ (fun y => by simp) f
  have hsplitr : ∀ f : Qubits n → ℝ, ∑ y, f y = f (o n) + ∑ j : J, f j := by
    intro f
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (o n)), add_comm]
    congr 1
    exact Finset.sum_subtype _ (fun y => by simp) f
  set v1 : J → ℂ := fun j => w' (o n) j + w' j (o n) with hv1
  set w2 : J → J → ℂ := fun j k => w' j k with hw2
  set bound : ℝ := ‖w' (o n) (o n)‖ ^ 2 + (∑ j : J, (‖w' (o n) j‖ ^ 2 + ‖w' j (o n)‖ ^ 2)) +
    ∑ j : J, ∑ k : J, ‖w' j k‖ ^ 2 with hbound
  have hbW : bound = W := by
    have h2 : ∀ y : Qubits n, ∑ z, ‖w' y z‖ ^ 2 = ‖w' y (o n)‖ ^ 2 + ∑ k : J, ‖w' y k‖ ^ 2 :=
      fun y => hsplitr (fun z => ‖w' y z‖ ^ 2)
    have h1 : ∑ y, ∑ z, ‖w' y z‖ ^ 2 =
        (∑ z, ‖w' (o n) z‖ ^ 2) + ∑ j : J, ∑ z, ‖w' j z‖ ^ 2 :=
      hsplitr (fun y => ∑ z, ‖w' y z‖ ^ 2)
    rw [← hW', h1, h2 (o n), Finset.sum_congr rfl fun (j : J) _ => h2 j, hbound,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hx : ∀ x : Qubits n, ∫ B, ‖∑ a, ∑ b, B x a * B x b * w a b‖ ^ 2 ∂β ≤ 2 / d ^ 2 * W := by
    intro x
    set u : QMat n → (J → ℂ) := fun B j => (B * H) x j with hudef
    have hum : Continuous u := continuous_pi fun j => by
      have h : Continuous (fun B : QMat n => B * H) := continuous_id.matrix_mul continuous_const
      exact (continuous_apply (j : Qubits n)).comp ((continuous_apply x).comp h)
    set μ : Measure (J → ℂ) := β.map u with hμ
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hum.aemeasurable
    set ρ : ℝ := 1 - d⁻¹ with hρ
    have hρ0 : 0 ≤ ρ := by
      rw [hρ]
      have := inv_le_one_of_one_le₀ hd1
      linarith
    have ho : ∀ᵐ B ∂β, (B * H) x (o n) = c := by
      refine hsupp.mono fun B hB => ?_
      have h1 := congrFun (congrArg WithLp.ofLp hB.2) x
      rw [plus_ofLp] at h1
      have h2 : ∑ a, B x a * c = c := by
        refine Eq.trans ?_ h1
        show _ = (B.mulVec (WithLp.ofLp (uniformState (Qubits n)))) x
        exact Finset.sum_congr rfl fun a _ => by rw [plus_ofLp]
      rw [Matrix.mul_apply]
      refine Eq.trans ?_ h2
      exact Finset.sum_congr rfl fun a _ => by rw [hH, had_o]
    have hs : ∀ᵐ z ∂μ, ∑ j, ‖z j‖ ^ 2 = ρ := by
      rw [hμ, ae_map_iff hum.aemeasurable]
      · filter_upwards [hu, ho] with B hB hBo
        have h1 := row_norm (mul_mem hB (hH ▸ had_unitary)) x
        rw [hsplitr (fun a => ‖(B * H) x a‖ ^ 2), hBo, hcn] at h1
        rw [hρ]
        show ∑ j : J, ‖(B * H) x j‖ ^ 2 = 1 - d⁻¹
        linarith
      · exact (isClosed_eq (continuous_finsetSum _ fun j _ => (continuous_apply j).norm.pow 2)
          continuous_const).measurableSet
    have hinv : ∀ V : Matrix J J ℂ, V ∈ Matrix.unitaryGroup J ℂ →
        Measure.map (fun z => z ᵥ* V) μ = μ := by
      intro V hV
      set E : Qubits n → Qubits n → ℂ := fun a b =>
        if ha : a = o n then (if b = o n then 1 else 0)
        else if hb : b = o n then 0 else V ⟨a, ha⟩ ⟨b, hb⟩ with hE
      set Wm : QMat n := Matrix.of E with hWm
      have hWoo : Wm (o n) (o n) = 1 := by simp [hWm, hE]
      have hWoj : ∀ j : J, Wm (o n) j = 0 := fun j => by simp [hWm, hE, j.2]
      have hWjo : ∀ j : J, Wm j (o n) = 0 := fun j => by simp [hWm, hE, j.2]
      have hWjk : ∀ j k : J, Wm j k = V j k := fun j k => by simp [hWm, hE, j.2, k.2]
      have hWu : Wm ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        ext a b
        rw [Matrix.mul_apply, hsplit]
        simp only [Matrix.star_apply]
        by_cases ha : a = o n
        · by_cases hb : b = o n
          · subst ha hb
            simp [hWoo, hWoj]
          · subst ha
            have : Wm b (o n) = 0 := hWjo ⟨b, hb⟩
            rw [this, Matrix.one_apply_ne (Ne.symm hb)]
            simp [hWoj]
        · have hao : Wm a (o n) = 0 := hWjo ⟨a, ha⟩
          by_cases hb : b = o n
          · subst hb
            rw [hao, Matrix.one_apply_ne ha]
            simp [hWoj]
          · have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hV) ⟨a, ha⟩) ⟨b, hb⟩
            rw [Matrix.mul_apply] at h1
            simp only [Matrix.star_apply] at h1
            rw [hao, zero_mul, zero_add]
            have e1 : ∀ k : J, Wm a k = V ⟨a, ha⟩ k := fun k => hWjk ⟨a, ha⟩ k
            have e2 : ∀ k : J, Wm b k = V ⟨b, hb⟩ k := fun k => hWjk ⟨b, hb⟩ k
            simp only [e1, e2]
            rw [h1]
            simp [Matrix.one_apply, Subtype.ext_iff]
      set G : QMat n := H * Wm * H with hG
      have hHu : H ∈ Matrix.unitaryGroup (Qubits n) ℂ := hH ▸ had_unitary
      have hGu : G ∈ Matrix.unitaryGroup (Qubits n) ℂ := mul_mem (mul_mem hHu hWu) hHu
      have hHplus : H *ᵥ WithLp.ofLp (uniformState (Qubits n)) = Pi.single (o n) 1 := by
        have h1 : WithLp.ofLp (uniformState (Qubits n)) = H *ᵥ Pi.single (o n) 1 := by
          funext a
          rw [Matrix.mulVec_single_one, plus_ofLp]
          exact (had_o a).symm
        rw [h1, Matrix.mulVec_mulVec, hH, had_sq, Matrix.one_mulVec]
      have hWo : Wm *ᵥ Pi.single (o n) 1 = Pi.single (o n) 1 := by
        funext a
        rw [Matrix.mulVec_single_one]
        show Wm a (o n) = _
        by_cases ha : a = o n
        · subst ha
          rw [hWoo, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne ha]
          exact hWjo ⟨a, ha⟩
      have hGp : act G (uniformState (Qubits n)) = uniformState (Qubits n) := by
        unfold act
        have : G *ᵥ WithLp.ofLp (uniformState (Qubits n)) =
            WithLp.ofLp (uniformState (Qubits n)) := by
          rw [hG, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHplus, hWo, ← hHplus,
            Matrix.mulVec_mulVec, hH, had_sq, Matrix.one_mulVec]
        rw [this]
      have hmv : Measurable (fun z : J → ℂ => z ᵥ* V) :=
        (Continuous.matrix_vecMul continuous_id continuous_const).measurable
      have hmm' : Measurable (fun B : QMat n => B * G) :=
        (continuous_id.matrix_mul continuous_const).measurable
      rw [hμ, Measure.map_map hmv hum.measurable]
      have : (fun z : J → ℂ => z ᵥ* V) ∘ u = u ∘ (fun B => B * G) := by
        funext B k
        show ∑ j : J, (B * H) x j * V j k = (B * G * H) x k
        have e : B * G * H = (B * H) * Wm := by
          rw [hG]
          simp only [Matrix.mul_assoc]
          rw [hH, had_sq, Matrix.mul_one]
        rw [e, Matrix.mul_apply, hsplit]
        rw [hWoj k, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun j _ => by rw [hWjk]
      rw [this, ← Measure.map_map hum.measurable hmm', hR G hGu hGp]
    set T0 : ℂ := c * c * w' (o n) (o n) with hT0
    set T1 : (J → ℂ) → ℂ := fun z => c * ∑ j, z j * v1 j with hT1
    set T2 : (J → ℂ) → ℂ := fun z => ∑ j, ∑ k, z j * z k * w2 j k with hT2
    have hT1c : Continuous T1 := continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul continuous_const)
    have hT2c : Continuous T2 := continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ =>
        ((continuous_apply j).mul (continuous_apply k)).mul continuous_const
    have hae : ∀ᵐ B ∂β, ‖∑ a, ∑ b, B x a * B x b * w a b‖ ^ 2 =
        ‖T0 + T1 (u B) + T2 (u B)‖ ^ 2 := by
      refine ho.mono fun B hBo => ?_
      rw [hamp]
      congr 2
      rw [hsplit (fun y => ∑ z, (B * H) x y * (B * H) x z * w' y z),
        hsplit (fun z => (B * H) x (o n) * (B * H) x z * w' (o n) z),
        Finset.sum_congr rfl fun (j : J) _ =>
          hsplit (fun z => (B * H) x j * (B * H) x z * w' j z), hBo,
        Finset.sum_add_distrib]
      have e1 : T1 (u B) = (∑ j : J, c * (B * H) x j * w' (o n) j) +
          ∑ j : J, (B * H) x j * c * w' j (o n) := by
        simp only [hT1, hv1, hudef, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, hT0]
      simp only [hT2, hw2, hudef]
      ring
    have hcont : ∀ ω : ℂ, Continuous (fun z : J → ℂ => ‖T0 + ω * T1 z + ω ^ 2 * T2 z‖ ^ 2) :=
      fun ω => (Continuous.norm ((continuous_const.add (continuous_const.mul hT1c)).add
        (continuous_const.mul hT2c))).pow 2
    have hint : ∀ g : (J → ℂ) → ℝ, Continuous g → Integrable g μ := by
      intro g hg
      have h := bdd μ ρ hs (fun z => (g z : ℂ)) (Complex.continuous_ofReal.comp hg)
      exact h.re
    have hrot : ∀ ω : ℂ, ω * conj ω = 1 →
        ∫ z, ‖T0 + ω * T1 z + ω ^ 2 * T2 z‖ ^ 2 ∂μ = ∫ z, ‖T0 + T1 z + T2 z‖ ^ 2 ∂μ := by
      intro ω hω
      have hV : (ω • (1 : Matrix J J ℂ)) ∈ Matrix.unitaryGroup J ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
          RCLike.star_def, hω, one_smul]
      have hm : Measurable (fun z : J → ℂ => z ᵥ* (ω • (1 : Matrix J J ℂ))) :=
        (Continuous.matrix_vecMul continuous_id continuous_const).measurable
      have h1 : Continuous (fun z : J → ℂ => ‖T0 + T1 z + T2 z‖ ^ 2) :=
        (Continuous.norm ((continuous_const.add hT1c).add hT2c)).pow 2
      conv_rhs => rw [← hinv _ hV]
      rw [integral_map hm.aemeasurable h1.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      have e : z ᵥ* (ω • (1 : Matrix J J ℂ)) = fun j => ω * z j := by
        rw [Matrix.vecMul_smul, Matrix.vecMul_one]
        rfl
      dsimp only
      rw [e]
      have e1 : T1 (fun j => ω * z j) = ω * T1 z := by
        simp only [hT1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : T2 (fun j => ω * z j) = ω ^ 2 * T2 z := by
        simp only [hT2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [e1, e2]
    have hmain : ∫ z, ‖T0 + T1 z + T2 z‖ ^ 2 ∂μ =
        ‖T0‖ ^ 2 + ∫ z, ‖T1 z‖ ^ 2 ∂μ + ∫ z, ‖T2 z‖ ^ 2 ∂μ := by
      have h1 := hrot Complex.I (by simp)
      have h2 := hrot (-1) (by simp)
      have h3 := hrot (-Complex.I) (by simp)
      have h0 := hrot 1 (by simp)
      have hsum : ∫ z, (‖T0 + 1 * T1 z + 1 ^ 2 * T2 z‖ ^ 2 +
          ‖T0 + Complex.I * T1 z + Complex.I ^ 2 * T2 z‖ ^ 2 +
          ‖T0 + (-1) * T1 z + (-1) ^ 2 * T2 z‖ ^ 2 +
          ‖T0 + (-Complex.I) * T1 z + (-Complex.I) ^ 2 * T2 z‖ ^ 2) ∂μ =
          ∫ z, 4 * (‖T0‖ ^ 2 + ‖T1 z‖ ^ 2 + ‖T2 z‖ ^ 2) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        have := four_phase T0 (T1 z) (T2 z)
        simpa only [one_mul, one_pow] using this
      have i1 := hint _ (hcont 1)
      have i2 := hint _ (hcont Complex.I)
      have i3 := hint _ (hcont (-1))
      have i4 := hint _ (hcont (-Complex.I))
      have j1 : Integrable (fun z => ‖T1 z‖ ^ 2) μ := hint _ ((hT1c.norm).pow 2)
      have j2 : Integrable (fun z => ‖T2 z‖ ^ 2) μ := hint _ ((hT2c.norm).pow 2)
      have j3 : Integrable (fun z => ‖T0‖ ^ 2 + ‖T1 z‖ ^ 2) μ := (integrable_const _).add j1
      have i12 : Integrable (fun z => ‖T0 + 1 * T1 z + 1 ^ 2 * T2 z‖ ^ 2 +
          ‖T0 + Complex.I * T1 z + Complex.I ^ 2 * T2 z‖ ^ 2) μ := i1.add i2
      have i123 : Integrable (fun z => ‖T0 + 1 * T1 z + 1 ^ 2 * T2 z‖ ^ 2 +
          ‖T0 + Complex.I * T1 z + Complex.I ^ 2 * T2 z‖ ^ 2 +
          ‖T0 + (-1) * T1 z + (-1) ^ 2 * T2 z‖ ^ 2) μ := i12.add i3
      rw [integral_add i123 i4, integral_add i12 i3,
        integral_add i1 i2, h0, h1, h2, h3, integral_const_mul, integral_add j3 j2,
        integral_add (integrable_const _) j1, integral_const, probReal_univ, one_smul] at hsum
      linarith
    have hcontT : Continuous (fun z : J → ℂ => ‖T0 + T1 z + T2 z‖ ^ 2) :=
      (Continuous.norm ((continuous_const.add hT1c).add hT2c)).pow 2
    rw [integral_congr_ae hae, ← integral_map hum.aemeasurable hcontT.aestronglyMeasurable, ← hμ,
      hmain]
    have b0 : ‖T0‖ ^ 2 = d⁻¹ ^ 2 * ‖w' (o n) (o n)‖ ^ 2 := by
      rw [hT0, norm_mul, norm_mul, ← sq ‖c‖, hcn, mul_pow]
    have b1 : ∫ z, ‖T1 z‖ ^ 2 ∂μ ≤
        2 / d ^ 2 * ∑ j : J, (‖w' (o n) j‖ ^ 2 + ‖w' j (o n)‖ ^ 2) := by
      have e : ∀ z : J → ℂ, ‖T1 z‖ ^ 2 = d⁻¹ * ‖∑ j, z j * v1 j‖ ^ 2 := by
        intro z
        simp only [hT1]
        rw [norm_mul, mul_pow, hcn]
      simp only [e]
      rw [integral_const_mul, one_copy μ ρ hs hinv hρ0 v1, hJcard]
      have hρN : ρ / (d - 1) ≤ d⁻¹ := by
        rcases eq_or_lt_of_le hd1 with h | h
        · rw [← h]
          simp
        · apply le_of_eq
          have : d - 1 ≠ 0 := by linarith
          rw [hρ]
          field_simp
      have hv : ∑ j, ‖v1 j‖ ^ 2 ≤ 2 * ∑ j : J, (‖w' (o n) j‖ ^ 2 + ‖w' j (o n)‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have := norm_add_le (w' (o n) j) (w' j (o n))
        simp only [hv1]
        nlinarith [norm_nonneg (w' (o n) j + w' j (o n)),
          sq_nonneg (‖w' (o n) j‖ - ‖w' j (o n)‖)]
      have hv0 : 0 ≤ ∑ j, ‖v1 j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc d⁻¹ * (ρ / (d - 1) * ∑ j, ‖v1 j‖ ^ 2)
          ≤ d⁻¹ * (d⁻¹ * (2 * ∑ j : J, (‖w' (o n) j‖ ^ 2 + ‖w' j (o n)‖ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd0.le)
            exact mul_le_mul hρN hv hv0 (inv_nonneg.mpr hd0.le)
        _ = _ := by ring
    have b2 : ∫ z, ‖T2 z‖ ^ 2 ∂μ ≤ 2 / d ^ 2 * ∑ j : J, ∑ k : J, ‖w' j k‖ ^ 2 := by
      refine (two_copy μ ρ hs hinv hρ0 w2).trans ?_
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hJcard]
      rcases eq_or_lt_of_le hd1 with h | h
      · rw [← h]
        simp
      · have h1 : d - 1 ≠ 0 := by linarith
        have e : 2 * ρ ^ 2 / ((d - 1) * (d - 1 + 1)) = 2 * (d - 1) / d ^ 3 := by
          rw [hρ]
          field_simp
          ring
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hd0 2, pow_pos hd0 3]
    have h0le : d⁻¹ ^ 2 * ‖w' (o n) (o n)‖ ^ 2 ≤ 2 / d ^ 2 * ‖w' (o n) (o n)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [inv_pow, inv_eq_one_div]
      exact div_le_div_of_nonneg_right one_le_two (by positivity)
    rw [← hbW, hbound, mul_add, mul_add, b0]
    exact add_le_add (add_le_add h0le b1) b2
  rw [integral_finsetSum _ fun x _ => integ_unit β hu _ (amp_cont x w)]
  refine (Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (Qubits n) : ℝ) = d := by simp [hd]
  rw [this]
  field_simp

end QuantumHMMR.Dev.T14M2
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexConjugate Pointwise

namespace QuantumHMMR.Dev.T14W

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

variable {n t : ℕ}

local instance qmatSecondCountable (n : ℕ) : SecondCountableTopology (QMat n) :=
  inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))

abbrev Ix (n t : ℕ) := (Fin t → Qubits n) × (Fin t → Qubits n)

/-- The integrand of the balanced moment, as a matrix representation. -/
noncomputable def R (U : QMat n) : Matrix (Ix n t) (Ix n t) ℂ :=
  Matrix.of fun x y => qubitTensorPower t U x.1 y.1 * conj (qubitTensorPower t U x.2 y.2)

lemma moment_eq (μ : Measure (QMat n)) (x y : Ix n t) :
    balancedUnitaryMoment μ t x y = ∫ U, R U x y ∂μ := rfl

lemma qtp_mul (A B : QMat n) (x y : Fin t → Qubits n) :
    qubitTensorPower t (A * B) x y =
      ∑ f, qubitTensorPower t A x f * qubitTensorPower t B f y := by
  show ∏ j, (A * B) (x j) (y j) = ∑ f : Fin t → Qubits n, (∏ j, A (x j) (f j)) * ∏ j, B (f j) (y j)
  simp only [Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib

lemma R_mul (A B : QMat n) : (R (A * B) : Matrix (Ix n t) (Ix n t) ℂ) = R A * R B := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [R, Matrix.of_apply]
  rw [qtp_mul, qtp_mul, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul]
  ring

lemma R_one : (R (1 : QMat n) : Matrix (Ix n t) (Ix n t) ℂ) = 1 := by
  have h : ∀ a b : Fin t → Qubits n, qubitTensorPower t (1 : QMat n) a b = if a = b then 1 else 0 := by
    intro a b
    show ∏ j, (1 : QMat n) (a j) (b j) = _
    by_cases hab : a = b
    · subst hab
      simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      rw [if_neg hab]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [R, Matrix.of_apply, h, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]

lemma continuous_R (x y : Ix n t) : Continuous (fun U : QMat n => R U x y) := by
  have hq : ∀ a b : Fin t → Qubits n, Continuous (fun U : QMat n => qubitTensorPower t U a b) :=
    fun a b => continuous_finsetProd _ fun j _ => (continuous_apply _).comp (continuous_apply _)
  exact (hq _ _).mul (Complex.continuous_conj.comp (hq _ _))

def Uni (μ : Measure (QMat n)) : Prop := ∀ᵐ U ∂μ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ

lemma integrable_cont (μ : Measure (QMat n)) [IsFiniteMeasure μ] (h : Uni μ) (g : QMat n → ℂ)
    (hg : Continuous g) : Integrable g μ := by
  obtain ⟨C, hC⟩ := (QuantumHMMR.Dev.T14.unitary_isCompact n).exists_bound_of_continuousOn
    hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (h.mono fun U hU => hC U hU)

/-- The law of the product of independent samples. -/
noncomputable def conv (μ ν : Measure (QMat n)) : Measure (QMat n) :=
  Measure.map (fun p : QMat n × QMat n => p.1 * p.2) (μ.prod ν)

lemma meas_mul2 : Measurable (fun p : QMat n × QMat n => p.1 * p.2) :=
  (Continuous.matrix_mul continuous_fst continuous_snd).measurable

lemma conv_prob (μ ν : Measure (QMat n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (conv μ ν) :=
  Measure.isProbabilityMeasure_map meas_mul2.aemeasurable

lemma prod_integrable (μ ν : Measure (QMat n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Uni μ) (hν : Uni ν) (x y : Ix n t) :
    Integrable (fun p : QMat n × QMat n => R (p.1 * p.2) x y) (μ.prod ν) := by
  have : (fun p : QMat n × QMat n => R (p.1 * p.2) x y) =
      fun p => ∑ z, R p.1 x z * R p.2 z y := by
    funext p
    rw [R_mul, Matrix.mul_apply]
  rw [this]
  exact integrable_finsetSum _ fun z _ =>
    (integrable_cont μ hμ _ (continuous_R x z)).mul_prod (integrable_cont ν hν _ (continuous_R z y))

lemma moment_conv_iter (μ ν : Measure (QMat n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Uni μ) (hν : Uni ν) (x y : Ix n t) :
    balancedUnitaryMoment (conv μ ν) t x y = ∫ A, ∫ B, R (A * B) x y ∂ν ∂μ := by
  rw [moment_eq, conv, integral_map meas_mul2.aemeasurable (continuous_R x y).aestronglyMeasurable,
    integral_prod _ (prod_integrable μ ν hμ hν x y)]

lemma moment_conv (μ ν : Measure (QMat n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Uni μ) (hν : Uni ν) :
    (balancedUnitaryMoment (conv μ ν) t : Matrix (Ix n t) (Ix n t) ℂ) =
      (balancedUnitaryMoment μ t : Matrix (Ix n t) (Ix n t) ℂ) * balancedUnitaryMoment ν t := by
  ext x y
  rw [moment_conv_iter μ ν hμ hν, Matrix.mul_apply]
  have h1 : ∀ A : QMat n, ∫ B, R (A * B) x y ∂ν = ∑ z, R A x z * balancedUnitaryMoment ν t z y := by
    intro A
    simp only [R_mul, Matrix.mul_apply]
    rw [integral_finsetSum _ (fun z _ => (integrable_cont ν hν _ (continuous_R z y)).const_mul _)]
    exact Finset.sum_congr rfl fun z _ => by rw [integral_const_mul, moment_eq]
  simp only [h1]
  rw [integral_finsetSum _ (fun z _ => (integrable_cont μ hμ _ (continuous_R x z)).mul_const _)]
  exact Finset.sum_congr rfl fun z _ => by rw [integral_mul_const, moment_eq μ]

abbrev H (n t : ℕ) := EuclideanSpace ℂ (Ix n t)

/-- The representation on `H`. -/
noncomputable def rho (U : QMat n) (w : H n t) : H n t :=
  WithLp.toLp 2 (R U *ᵥ WithLp.ofLp w)

noncomputable def Mop (M : Matrix (Ix n t) (Ix n t) ℂ) (w : H n t) : H n t :=
  WithLp.toLp 2 (M *ᵥ WithLp.ofLp w)

lemma rho_eq (U : QMat n) (w : H n t) : rho U w = Mop (R U) w := rfl

lemma Mop_mul (M N : Matrix (Ix n t) (Ix n t) ℂ) (w : H n t) : Mop (M * N) w = Mop M (Mop N w) := by
  simp [Mop, Matrix.mulVec_mulVec]

lemma Mop_one (w : H n t) : Mop 1 w = w := by simp [Mop]

lemma Mop_sub (M : Matrix (Ix n t) (Ix n t) ℂ) (u v : H n t) : Mop M (u - v) = Mop M u - Mop M v := by
  simp [Mop, Matrix.mulVec_sub]

lemma Mop_add (M : Matrix (Ix n t) (Ix n t) ℂ) (u v : H n t) : Mop M (u + v) = Mop M u + Mop M v := by
  simp [Mop, Matrix.mulVec_add]

lemma Mop_smul (M : Matrix (Ix n t) (Ix n t) ℂ) (c : ℂ) (u : H n t) : Mop M (c • u) = c • Mop M u := by
  simp [Mop, Matrix.mulVec_smul]

lemma R_star (U : QMat n) : star (R U : Matrix (Ix n t) (Ix n t) ℂ) = R (star U) := by
  ext x y
  simp only [Matrix.star_apply, R, Matrix.of_apply, qubitTensorPower, star_mul', RCLike.star_def,
    map_prod]

lemma R_unitary (U : QMat n) (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    (R U : Matrix (Ix n t) (Ix n t) ℂ) ∈ Matrix.unitaryGroup (Ix n t) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, R_star, ← R_mul, Matrix.mem_unitaryGroup_iff.mp hU, R_one]

lemma norm_rho (U : QMat n) (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (w : H n t) :
    ‖rho U w‖ = ‖w‖ := by
  have h : ‖rho U w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact QuantumHMMR.Dev.L41.nsq_unitary (R_unitary U hU) (WithLp.ofLp w)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma continuous_rho (w : H n t) : Continuous (fun U : QMat n => rho U w) := by
  unfold rho
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  show Continuous fun U : QMat n => ∑ j, R U i j * WithLp.ofLp w j
  exact continuous_finsetSum _ fun j _ => (continuous_R i j).mul continuous_const

lemma integrable_rho (μ : Measure (QMat n)) [IsFiniteMeasure μ] (hμ : Uni μ) (w : H n t) :
    Integrable (fun U => rho U w) μ :=
  Integrable.of_bound (continuous_rho w).aestronglyMeasurable ‖w‖
    (hμ.mono fun U hU => (norm_rho U hU w).le)

lemma integral_rho (μ : Measure (QMat n)) [IsFiniteMeasure μ] (hμ : Uni μ) (w : H n t) :
    ∫ U, rho U w ∂μ = Mop (balancedUnitaryMoment μ t) w := by
  ext i
  have h1 := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm (integrable_rho μ hμ w)
  have h2 : (∫ U, rho U w ∂μ) i = ∫ U, (rho U w) i ∂μ := by
    simpa using h1.symm
  rw [h2]
  show ∫ U, ∑ j, R U i j * WithLp.ofLp w j ∂μ = ∑ j, balancedUnitaryMoment μ t i j * WithLp.ofLp w j
  rw [integral_finsetSum _ (fun j _ => (integrable_cont μ hμ _ (continuous_R i j)).mul_const _)]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const, moment_eq]

lemma Mop_moment_le (μ : Measure (QMat n)) [IsProbabilityMeasure μ] (hμ : Uni μ) (w : H n t) :
    ‖Mop (balancedUnitaryMoment μ t) w‖ ≤ ‖w‖ := by
  rw [← integral_rho μ hμ]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun U => rho U w) (C := ‖w‖)
    (hμ.mono fun U hU => (norm_rho U hU w).le)
  simpa using this

/-- The squared displacement. -/
noncomputable def Del (U : QMat n) (w : H n t) : ℝ := ‖rho U w - w‖ ^ 2

lemma Del_eq (U : QMat n) (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (w : H n t) :
    Del U w = 2 * ‖w‖ ^ 2 - 2 * (inner ℂ w (rho U w)).re := by
  unfold Del
  rw [@norm_sub_sq ℂ, norm_rho U hU, inner_re_symm]
  show _ = _
  simp only [RCLike.re_to_complex]
  ring

lemma integral_Del (μ : Measure (QMat n)) [IsProbabilityMeasure μ] (hμ : Uni μ) (w : H n t) :
    ∫ U, Del U w ∂μ =
      2 * ‖w‖ ^ 2 - 2 * (inner ℂ w (Mop (balancedUnitaryMoment μ t) w)).re := by
  have h1 : Integrable (fun U => inner ℂ w (rho U w)) μ := (integrable_rho μ hμ w).const_inner w
  have h2 : Integrable (fun U => (inner ℂ w (rho U w)).re) μ := h1.re
  rw [integral_congr_ae (hμ.mono fun U hU => Del_eq U hU w),
    integral_sub (integrable_const _) (h2.const_mul 2), integral_const, integral_const_mul]
  have h3 : ∫ U, (inner ℂ w (rho U w)).re ∂μ = (∫ U, inner ℂ w (rho U w) ∂μ).re := integral_re h1
  rw [h3, integral_inner (integrable_rho μ hμ w), integral_rho μ hμ]
  simp

lemma norm_rho_prod (l : List (QMat n)) (hl : ∀ g ∈ l, g ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (w : H n t) (δ : ℝ) (h : ∀ g ∈ l, ‖rho g w - w‖ ≤ δ) :
    ‖rho l.prod w - w‖ ≤ l.length * δ := by
  induction l with
  | nil => simp [rho_eq, R_one, Mop_one]
  | cons g rest ih =>
      have hg := hl g List.mem_cons_self
      have h1 := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
        (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have h2 := h g List.mem_cons_self
      have e : rho (g :: rest).prod w - w = rho g (rho rest.prod w - w) + (rho g w - w) := by
        rw [List.prod_cons]
        simp only [rho_eq, R_mul, Mop_mul, Mop_sub]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_rho g hg, List.length_cons]
      push_cast
      linarith

end QuantumHMMR.Dev.T14W
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45
open scoped Matrix ComplexConjugate

namespace QuantumHMMR.Dev.T14G

/-! ### Unitaries that are the identity outside a set of coordinates -/

section General

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- `U` fixes every basis vector outside `P`. -/
def Outside (P : J → Prop) (U : Matrix J J ℂ) : Prop :=
  ∀ j, ¬P j → ∀ i, U i j = (1 : Matrix J J ℂ) i j

lemma onb_matrix (b : OrthonormalBasis J ℂ (EuclideanSpace ℂ J)) :
    (Matrix.of fun i j => b j i) ∈ Matrix.unitaryGroup J ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [PiLp.inner_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.star_apply, Matrix.of_apply, Matrix.of_apply, RCLike.inner_apply, mul_comm]
  rfl

/-- An orthonormal family indexed by part of the coordinates, supported in `V`, is a set of columns
of a unitary which is the identity outside `V`. -/
lemma complete (V C : J → Prop) [DecidablePred V] [DecidablePred C] (hCV : ∀ j, C j → V j)
    (z : J → EuclideanSpace ℂ J) (hz : Orthonormal ℂ (fun c : {j // C j} => z c))
    (hsupp : ∀ c, C c → ∀ i, ¬V i → z c i = 0) :
    ∃ Z ∈ Matrix.unitaryGroup J ℂ, Outside V Z ∧ ∀ c, C c → ∀ i, Z i c = z c i := by
  set f : J → EuclideanSpace ℂ J := fun j => if C j then z j else EuclideanSpace.single j 1 with hf
  set s : Set J := {j | C j ∨ ¬V j} with hs
  have horth : Orthonormal ℂ (s.restrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hmix : ∀ c d, C c → ¬V d →
        inner ℂ (z c) (EuclideanSpace.single d (1 : ℂ)) = 0 ∧
        inner ℂ (EuclideanSpace.single d (1 : ℂ)) (z c) = 0 := by
      intro c d hc hd
      constructor
      · rw [EuclideanSpace.inner_single_right, hsupp c hc d hd]
        simp
      · rw [EuclideanSpace.inner_single_left, hsupp c hc d hd]
        simp
    simp only [Subtype.mk.injEq]
    change inner ℂ (f a) (f b) = _
    simp only [hf]
    by_cases hCa : C a
    · by_cases hCb : C b
      · rw [if_pos hCa, if_pos hCb]
        have := orthonormal_iff_ite.mp hz ⟨a, hCa⟩ ⟨b, hCb⟩
        simpa only [Subtype.mk.injEq] using this
      · have hVb : ¬V b := hb.resolve_left hCb
        rw [if_pos hCa, if_neg hCb, (hmix a b hCa hVb).1, if_neg]
        rintro rfl
        exact hCb hCa
    · have hVa : ¬V a := ha.resolve_left hCa
      by_cases hCb : C b
      · rw [if_neg hCa, if_pos hCb, (hmix b a hCb hVa).2, if_neg]
        rintro rfl
        exact hCa hCb
      · rw [if_neg hCa, if_neg hCb, EuclideanSpace.inner_single_left]
        simp [PiLp.single_apply, eq_comm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ J) finrank_euclideanSpace horth
  refine ⟨_, onb_matrix b, ?_, ?_⟩
  · intro j hj i
    have hCj : ¬C j := fun h => hj (hCV j h)
    rw [Matrix.of_apply, hb j (Or.inr hj), hf]
    simp only [if_neg hCj, PiLp.single_apply, Matrix.one_apply]
  · intro c hc i
    rw [Matrix.of_apply, hb c (Or.inl hc), hf]
    simp only [if_pos hc]

/-- The factorization step: if `U` is the identity outside `W ∪ V` and `W \ V` is not larger than
`W ∩ V`, then `U = X Y Z` with `X, Z` the identity outside `V` and `Y` outside `W`. -/
lemma factor (V W : J → Prop) [DecidablePred V] [DecidablePred W]
    (hcard : Fintype.card {j // W j ∧ ¬V j} ≤ Fintype.card {j // W j ∧ V j})
    (U : Matrix J J ℂ) (hU : U ∈ Matrix.unitaryGroup J ℂ) (hout : Outside (fun j => W j ∨ V j) U) :
    ∃ X Y Z : Matrix J J ℂ, X ∈ Matrix.unitaryGroup J ℂ ∧ Y ∈ Matrix.unitaryGroup J ℂ ∧
      Z ∈ Matrix.unitaryGroup J ℂ ∧ Outside V X ∧ Outside W Y ∧ Outside V Z ∧ U = X * Y * Z := by
  classical
  set A : J → Prop := fun j => W j ∧ ¬V j with hA
  set C : J → Prop := fun j => V j ∧ ¬W j with hC
  -- vectors on `V` whose image under `U` vanishes on `A`
  set L : EuclideanSpace ℂ {j // V j} →ₗ[ℂ] EuclideanSpace ℂ J :=
    { toFun := fun v => WithLp.toLp 2 fun i => if h : V i then v ⟨i, h⟩ else 0
      map_add' := fun u v => by
        ext i
        by_cases h : V i <;> simp [h]
      map_smul' := fun c v => by
        ext i
        by_cases h : V i <;> simp [h] } with hL
  have hLi : ∀ u v, inner ℂ (L u) (L v) = inner ℂ u v := by
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply]
    symm
    refine Finset.sum_of_injOn (fun j : {j // V j} => j.1) Subtype.val_injective.injOn
      (fun _ _ => Finset.mem_univ _) (fun i _ hi => ?_) (fun j _ => ?_)
    · have : ¬V i := fun h => hi ⟨⟨i, h⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      simp [hL, this]
    · simp [hL, j.2]
  set M : EuclideanSpace ℂ {j // V j} →ₗ[ℂ] ({j // A j} → ℂ) :=
    { toFun := fun v a => (U *ᵥ WithLp.ofLp (L v)) a
      map_add' := fun u v => by
        funext a
        rw [map_add, WithLp.ofLp_add, Matrix.mulVec_add]
        rfl
      map_smul' := fun c v => by
        funext a
        rw [map_smul, WithLp.ofLp_smul, Matrix.mulVec_smul]
        rfl } with hM
  have hker : Fintype.card {j // C j} ≤ Module.finrank ℂ (LinearMap.ker M) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker M
    have h2 : Module.finrank ℂ (LinearMap.range M) ≤ Fintype.card {j // A j} :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
    rw [finrank_euclideanSpace] at h1
    have h3 : Fintype.card {j // V j} =
        Fintype.card {j // W j ∧ V j} + Fintype.card {j // C j} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
        ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter V) W,
        Finset.filter_filter, Finset.filter_filter]
      congr 2
      ext j
      simp [and_comm]
    have h4 : Fintype.card {j // A j} ≤ Fintype.card {j // W j ∧ V j} := hcard
    omega
  set e := stdOrthonormalBasis ℂ (LinearMap.ker M) with he
  set ι : {j // C j} ↪ Fin (Module.finrank ℂ (LinearMap.ker M)) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hker) with hι
  set z : J → EuclideanSpace ℂ J := fun j => if h : C j then L (e (ι ⟨j, h⟩)).1 else 0 with hz
  have hzc : ∀ c : {j // C j}, z c = L (e (ι c)).1 := fun c => by
    simp only [hz, dif_pos c.2, Subtype.coe_eta]
  have hzo : Orthonormal ℂ (fun c : {j // C j} => z c) := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [hzc, hzc, hLi, ← Submodule.coe_inner, orthonormal_iff_ite.mp e.orthonormal]
    simp only [ι.injective.eq_iff]
  have hzsupp : ∀ c, C c → ∀ i, ¬V i → z c i = 0 := by
    intro c hc i hi
    rw [hzc ⟨c, hc⟩]
    simp [hL, hi]
  set y : J → EuclideanSpace ℂ J := fun j => WithLp.toLp 2 (U *ᵥ WithLp.ofLp (z j)) with hy
  have hyo : Orthonormal ℂ (fun c : {j // C j} => y c) := by
    have hiso : ∀ u v : J → ℂ, inner ℂ (WithLp.toLp 2 (U *ᵥ u)) (WithLp.toLp 2 (U *ᵥ v)) =
        inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
      intro u v
      rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, Matrix.star_mulVec,
        dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mulVec,
        dotProduct_comm]
    rw [orthonormal_iff_ite]
    intro a b
    rw [hy]
    simp only [hiso, WithLp.toLp_ofLp]
    exact orthonormal_iff_ite.mp hzo a b
  have hysupp : ∀ c, C c → ∀ i, ¬V i → y c i = 0 := by
    intro c hc i hi
    show (U *ᵥ WithLp.ofLp (z c)) i = 0
    by_cases hAi : A i
    · have h1 : M (e (ι ⟨c, hc⟩)).1 = 0 := LinearMap.mem_ker.mp (e (ι ⟨c, hc⟩)).2
      have h2 := congrFun h1 ⟨i, hAi⟩
      rw [hzc ⟨c, hc⟩]
      exact h2
    · have hWi : ¬W i := fun h => hAi ⟨h, hi⟩
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : V k
      · have hik : i ≠ k := fun h => hi (h ▸ hk)
        -- the row `i` of `U` is the identity row
        have hrow : U i k = 0 := by
          have hcol : ∀ j, U j i = (1 : Matrix J J ℂ) j i :=
            hout i (fun h => h.elim hWi hi)
          have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) i) k
          rw [Matrix.mul_apply, Matrix.one_apply_ne hik] at h1
          simp only [Matrix.star_apply, hcol, Matrix.one_apply, apply_ite star, star_one,
            star_zero, ite_mul, one_mul, zero_mul] at h1
          rwa [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)] at h1
        rw [hrow, zero_mul]
      · rw [hzsupp c hc k hk, mul_zero]
  obtain ⟨Z1, hZ1u, hZ1o, hZ1c⟩ := complete V C (fun _ h => h.1) z hzo hzsupp
  obtain ⟨X, hXu, hXo, hXc⟩ := complete V C (fun _ h => h.1) y hyo hysupp
  set Y := star X * U * Z1 with hY
  have hYu : Y ∈ Matrix.unitaryGroup J ℂ := mul_mem (mul_mem (Unitary.star_mem hXu) hU) hZ1u
  have hXX : star X * X = 1 := Matrix.mem_unitaryGroup_iff'.mp hXu
  have hcolmul : ∀ (P Q : Matrix J J ℂ) (j k : J), (∀ i, Q i j = (1 : Matrix J J ℂ) i k) →
      ∀ i, (P * Q) i j = P i k := by
    intro P Q j k h i
    rw [Matrix.mul_apply]
    simp only [h, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  have hYo : Outside W Y := by
    intro j hj i
    by_cases hVj : V j
    · have hCj : C j := ⟨hVj, hj⟩
      have h1 : ∀ k, (U * Z1) k j = X k j := by
        intro k
        rw [hXc j hCj k, Matrix.mul_apply]
        show _ = (U *ᵥ WithLp.ofLp (z j)) k
        exact Finset.sum_congr rfl fun l _ => by rw [hZ1c j hCj l]
      rw [hY, Matrix.mul_assoc, Matrix.mul_apply, ← hXX, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [h1]
    · have hUj : ∀ k, U k j = (1 : Matrix J J ℂ) k j := hout j (fun h => h.elim hj hVj)
      have hZj := hZ1o j hVj
      have hXj := hXo j hVj
      have h1 : ∀ k, (U * Z1) k j = (1 : Matrix J J ℂ) k j := fun k => by
        rw [hcolmul U Z1 j j hZj, hUj]
      rw [hY, Matrix.mul_assoc, hcolmul (star X) (U * Z1) j j h1, ← hXX]
      exact (hcolmul (star X) X j j hXj i).symm
  have hZo : Outside V (star Z1) := by
    intro j hj i
    have h1 : star Z1 * Z1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hZ1u
    rw [← h1]
    exact (hcolmul (star Z1) Z1 j j (hZ1o j hj) i).symm
  refine ⟨X, Y, star Z1, hXu, hYu, Unitary.star_mem hZ1u, hXo, hYo, hZo, ?_⟩
  have hX' : X * star X = 1 := Matrix.mem_unitaryGroup_iff.mp hXu
  have hZ' : Z1 * star Z1 = 1 := Matrix.mem_unitaryGroup_iff.mp hZ1u
  rw [hY]
  simp only [← Matrix.mul_assoc, hX', Matrix.one_mul]
  rw [Matrix.mul_assoc, hZ', Matrix.mul_one]

end General

/-! ### Bounded generation by controlled unitaries, in the Hadamard basis -/

variable {n : ℕ}

lemma gen (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∀ U : QMat n, U ∈ Matrix.unitaryGroup (Qubits n) ℂ →
      Outside (fun y : Qubits n => ∃ c ∈ s, y c = true) U →
      ∃ l : List (QMat n), l.length + 1 ≤ 2 * s.card ∧ (∀ W ∈ l,
        W ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧ ∃ c, Outside (fun y : Qubits n => y c = true) W) ∧
        U = l.prod := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton d =>
      intro U hU hout
      refine ⟨[U], by simp, fun W hW => ?_, by simp⟩
      rw [List.mem_singleton] at hW
      subst hW
      refine ⟨hU, d, fun j hj i => hout j ?_ i⟩
      rintro ⟨c, hc, h⟩
      rw [Finset.mem_singleton] at hc
      exact hj (hc ▸ h)
  | cons d s hd hs ih =>
      intro U hU hout
      set V : Qubits n → Prop := fun y => y d = true with hV
      set W : Qubits n → Prop := fun y => ∃ c ∈ s, y c = true with hW
      have hcard : Fintype.card {j // W j ∧ ¬V j} ≤ Fintype.card {j // W j ∧ V j} := by
        have hf : ∀ j : {j // W j ∧ ¬V j},
            W (Function.update j.1 d true) ∧ V (Function.update j.1 d true) := by
          intro j
          obtain ⟨c, hc, h⟩ := j.2.1
          have hcd : c ≠ d := fun e => hd (e ▸ hc)
          exact ⟨⟨c, hc, by rw [Function.update_of_ne hcd]; exact h⟩, by simp [hV]⟩
        refine Fintype.card_le_of_injective (fun j => ⟨Function.update j.1 d true, hf j⟩) ?_
        intro a b h
        have h' := congrArg Subtype.val h
        apply Subtype.ext
        funext c
        by_cases hc : c = d
        · have ha : a.1 d = false := by simpa [hV] using a.2.2
          have hb : b.1 d = false := by simpa [hV] using b.2.2
          rw [hc, ha, hb]
        · have := congrFun h' c
          simpa [Function.update_of_ne hc] using this
      have hout' : Outside (fun j => W j ∨ V j) U := by
        intro j hj i
        apply hout j
        rintro ⟨c, hc, h⟩
        rcases Finset.mem_cons.mp hc with e | e
        · exact hj (Or.inr (show j d = true by rw [← e]; exact h))
        · exact hj (Or.inl ⟨c, e, h⟩)
      obtain ⟨X, Y, Z, hX, hY, hZ, hXo, hYo, hZo, hprod⟩ := factor V W hcard U hU hout'
      obtain ⟨l, hlen, hl, hYl⟩ := ih Y hY hYo
      refine ⟨X :: (l ++ [Z]), ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append, List.length_nil, Finset.card_cons]
        omega
      · intro M hM
        rcases List.mem_cons.mp hM with e | e
        · exact e ▸ ⟨hX, d, hXo⟩
        rcases List.mem_append.mp e with e | e
        · exact hl M e
        · rw [List.mem_singleton] at e
          exact e ▸ ⟨hZ, d, hZo⟩
      · rw [List.prod_cons, List.prod_append, List.prod_singleton, ← hYl, hprod, Matrix.mul_assoc]

/-! ### Back to the computational basis -/

def chi (x y : Qubits n) : ℂ := ∏ i, if x i && y i then -1 else 1

lemma chi_comm (x y : Qubits n) : chi x y = chi y x := by
  simp only [chi, Bool.and_comm]

lemma chi_conj (x y : Qubits n) : conj (chi x y) = chi x y := by
  unfold chi
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma chi_orth (x y : Qubits n) :
    ∑ z, chi x z * chi z y = if x = y then (2 : ℂ) ^ n else 0 := by
  have h : ∀ z : Qubits n, chi x z * chi z y =
      ∏ i, ((if x i && z i then (-1 : ℂ) else 1) * if z i && y i then -1 else 1) := fun z => by
    rw [Finset.prod_mul_distrib]
    rfl
  simp only [h]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (if x i && b then (-1 : ℂ) else 1) * if b && y i then -1 else 1)]
  have h2 : ∀ i, ∑ b : Bool, (if x i && b then (-1 : ℂ) else 1) * (if b && y i then -1 else 1) =
      if x i = y i then 2 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases x i <;> cases y i <;> norm_num
  simp only [h2]
  split_ifs with hxy
  · subst hxy
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

noncomputable def Had (n : ℕ) : QMat n :=
  Matrix.of fun x y => ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * chi x y

lemma inv_sqrt_sq (n : ℕ) :
    ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n))⁻¹ : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

lemma Had_sq : Had n * Had n = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  have : ∀ z, Had n x z * Had n z y = ((2 : ℂ) ^ n)⁻¹ * (chi x z * chi z y) := fun z => by
    simp only [Had, Matrix.of_apply]
    rw [← inv_sqrt_sq]
    ring
  simp only [this]
  rw [← Finset.mul_sum, chi_orth, Matrix.one_apply]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  · rw [mul_zero]

lemma Had_star : star (Had n) = Had n := by
  ext x y
  rw [Matrix.star_apply]
  simp only [Had, Matrix.of_apply, star_mul', RCLike.star_def, chi_conj, map_inv₀,
    Complex.conj_ofReal]
  rw [chi_comm]

lemma Had_unitary : Had n ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Had_star, Had_sq]

/-- `U` fixes every state whose qubit `c` is `|+⟩`. -/
def Ctl (c : Fin n) (U : QMat n) : Prop :=
  ∀ v : Qubits n → ℂ, (∀ x b, v (Function.update x c b) = v x) → U *ᵥ v = v

lemma ctl_of_outside (c : Fin n) (W : QMat n) (hW : Outside (fun y : Qubits n => y c = true) W) :
    Ctl c (Had n * W * Had n) := by
  intro v hv
  have h1 : ∀ y : Qubits n, y c = true → (Had n *ᵥ v) y = 0 := by
    intro y hy
    rw [Matrix.mulVec, dotProduct]
    set σ : Qubits n → Qubits n := fun x => Function.update x c (!x c) with hσ
    have hσσ : ∀ x, σ (σ x) = x := fun x => by
      funext i
      by_cases hi : i = c
      · subst hi
        simp [hσ]
      · simp [hσ, Function.update_of_ne hi]
    have hterm : ∀ x, Had n y (σ x) * v (σ x) = -(Had n y x * v x) := by
      intro x
      have hchi : chi y (σ x) = -chi y x := by
        unfold chi
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
          ← Finset.mul_prod_erase Finset.univ (fun i => if y i && x i then (-1 : ℂ) else 1)
            (Finset.mem_univ c)]
        have : ∏ i ∈ Finset.univ.erase c, (if y i && σ x i then (-1 : ℂ) else 1) =
            ∏ i ∈ Finset.univ.erase c, if y i && x i then (-1 : ℂ) else 1 :=
          Finset.prod_congr rfl fun i hi => by
            simp only [hσ, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [this]
        simp only [hσ, Function.update_self, hy, Bool.true_and]
        cases x c <;> simp
      simp only [Had, Matrix.of_apply, hchi]
      rw [show v (σ x) = v x from hv x _]
      ring
    have h2 : ∑ x, Had n y (σ x) * v (σ x) = ∑ x, Had n y x * v x :=
      Equiv.sum_comp (⟨σ, σ, hσσ, hσσ⟩ : Qubits n ≃ Qubits n) (fun x => Had n y x * v x)
    simp only [hterm, Finset.sum_neg_distrib] at h2
    linear_combination (-1 / 2 : ℂ) * h2
  have h3 : W *ᵥ (Had n *ᵥ v) = Had n *ᵥ v := by
    funext i
    have : ∀ j, W i j * (Had n *ᵥ v) j = (1 : QMat n) i j * (Had n *ᵥ v) j := by
      intro j
      by_cases hj : j c = true
      · rw [h1 j hj, mul_zero, mul_zero]
      · rw [hW j hj i]
    show ∑ j, W i j * (Had n *ᵥ v) j = _
    simp only [this]
    exact congrFun (Matrix.one_mulVec (Had n *ᵥ v)) i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_mulVec, Had_sq,
    Matrix.one_mulVec]

/-- Every unitary fixing `|+ⁿ⟩` is a product of fewer than `2n` unitaries, each of which fixes all
states with some qubit in `|+⟩` (that is, is controlled on that qubit being `|−⟩`). -/
theorem bounded_generation (hn : 0 < n) (U : QMat n) (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (hfix : act U (uniformState (Qubits n)) = uniformState (Qubits n)) :
    ∃ l : List (QMat n), l.length + 1 ≤ 2 * n ∧ (∀ V ∈ l,
      V ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧ ∃ c, Ctl c V) ∧ U = l.prod := by
  set U' : QMat n := Had n * U * Had n with hU'
  have hU'u : U' ∈ Matrix.unitaryGroup (Qubits n) ℂ := mul_mem (mul_mem Had_unitary hU) Had_unitary
  set a : ℂ := ((Real.sqrt (Fintype.card (Qubits n)))⁻¹ : ℂ) with ha
  have ha' : a = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) := by
    rw [ha]
    congr 3
    simp
  have ha0 : a ≠ 0 := by
    rw [ha']
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hUu : U *ᵥ (fun _ => a) = fun _ => a := by
    have := congrArg WithLp.ofLp hfix
    exact this
  set z : Qubits n := fun _ => false with hz
  have hHz : ∀ x, Had n x z = a := by
    intro x
    have : chi x z = 1 := by
      unfold chi
      exact Finset.prod_eq_one fun i _ => by simp [hz]
    simp only [Had, Matrix.of_apply, this, mul_one, ha']
  have h0 : ∀ i, U' i z = (1 : QMat n) i z := by
    intro i
    have h1 : ∀ k, (U * Had n) k z = a := by
      intro k
      rw [Matrix.mul_apply]
      simp only [hHz]
      exact congrFun hUu k
    rw [hU', Matrix.mul_assoc, Matrix.mul_apply]
    simp only [h1]
    have h2 : ∑ k, Had n i k * a = (Had n * Had n) i z := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hHz]
    rw [h2, Had_sq]
  have hout : Outside (fun y : Qubits n => ∃ c ∈ Finset.univ, y c = true) U' := by
    intro j hj i
    have : j = z := by
      funext c
      by_contra h
      apply hj
      exact ⟨c, Finset.mem_univ _, by simpa [hz] using h⟩
    rw [this]
    exact h0 i
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨l, hlen, hl, hprod⟩ := gen Finset.univ hne U' hU'u hout
  rw [Finset.card_univ, Fintype.card_fin] at hlen
  refine ⟨l.map fun W => Had n * W * Had n, by simpa using hlen, ?_, ?_⟩
  · intro V hV
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hV
    obtain ⟨hWu, c, hWo⟩ := hl W hW
    exact ⟨mul_mem (mul_mem Had_unitary hWu) Had_unitary, c, ctl_of_outside c W hWo⟩
  · have hconj : ∀ m : List (QMat n), (m.map fun W => Had n * W * Had n).prod =
        Had n * m.prod * Had n := by
      intro m
      induction m with
      | nil => simp [Had_sq]
      | cons W rest ih =>
          rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
          have : ∀ P Q : QMat n, Had n * P * Had n * (Had n * Q * Had n) = Had n * (P * Q) * Had n := by
            intro P Q
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Had n) (Had n) (Q * Had n), Had_sq, Matrix.one_mul]
          exact this _ _
    rw [hconj, ← hprod, hU']
    simp only [← Matrix.mul_assoc, Had_sq, Matrix.one_mul]
    rw [Matrix.mul_assoc, Had_sq, Matrix.mul_one]

end QuantumHMMR.Dev.T14G
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexConjugate ENNReal

namespace QuantumHMMR.Dev.T14C

/-! ### A spectral gap gives a Poincaré inequality -/

section Abstract

open ConstGapCircuits
open scoped Matrix.Norms.L2Operator

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

noncomputable def pim (ρ : UnitaryRep G) (g : G) :
    EuclideanSpace ℂ (Fin ρ.dim) →L[ℂ] EuclideanSpace ℂ (Fin ρ.dim) :=
  Matrix.toEuclideanCLM (n := Fin ρ.dim) (𝕜 := ℂ) (ρ.hom g).val

lemma pim_mul (ρ : UnitaryRep G) (a b : G) (x : EuclideanSpace ℂ (Fin ρ.dim)) :
    pim ρ (a * b) x = pim ρ a (pim ρ b x) := by
  unfold pim
  rw [map_mul, Submonoid.coe_mul, map_mul]
  rfl

lemma pim_norm (ρ : UnitaryRep G) (a : G) (x : EuclideanSpace ℂ (Fin ρ.dim)) :
    ‖pim ρ a x‖ = ‖x‖ := by
  have h : ‖pim ρ a x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have : WithLp.ofLp (pim ρ a x) = (ρ.hom a).val *ᵥ WithLp.ofLp x :=
      Matrix.ofLp_toEuclideanCLM _ _
    have h2 := QuantumHMMR.Dev.L41.nsq_unitary (ρ.hom a).2 (WithLp.ofLp x)
    unfold QuantumHMMR.Dev.L41.nsq at h2
    rw [← this] at h2
    exact h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma pim_cont (ρ : UnitaryRep G) (x : EuclideanSpace ℂ (Fin ρ.dim)) :
    Continuous (fun g => pim ρ g x) := by
  have h1 : Continuous (fun g => (ρ.hom g).val) := continuous_subtype_val.comp ρ.continuous_hom
  have h2 : (fun g => pim ρ g x) =
      fun g => WithLp.toLp 2 ((ρ.hom g).val *ᵥ WithLp.ofLp x) := by
    funext g
    apply WithLp.ofLp_injective 2
    exact Matrix.ofLp_toEuclideanCLM _ _
  rw [h2]
  exact (PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec continuous_const)

lemma pim_int (ρ : UnitaryRep G) (ν : Measure G) [IsFiniteMeasure ν]
    (x : EuclideanSpace ℂ (Fin ρ.dim)) : Integrable (fun g => pim ρ g x) ν :=
  Integrable.of_bound (pim_cont ρ x).aestronglyMeasurable ‖x‖
    (Filter.Eventually.of_forall fun g => (pim_norm ρ g x).le)

lemma moment_apply (ρ : UnitaryRep G) (ν : Measure G) [IsFiniteMeasure ν]
    (x : EuclideanSpace ℂ (Fin ρ.dim)) :
    Matrix.toEuclideanCLM (n := Fin ρ.dim) (𝕜 := ℂ) (ConstGapCircuits.moment ν ρ) x =
      ∫ g, pim ρ g x ∂ν := by
  set L : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin ρ.dim) :=
    { toFun := fun M => Matrix.toEuclideanCLM (n := Fin ρ.dim) (𝕜 := ℂ) M x
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl } with hL
  have hint : Integrable (fun g => (ρ.hom g).val) ν := by
    have hc : Continuous (fun g => (ρ.hom g).val) := continuous_subtype_val.comp ρ.continuous_hom
    obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
    exact Integrable.of_bound hc.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun g => hC _ (Set.mem_range_self g))
  have := (LinearMap.toContinuousLinearMap L).integral_comp_comm hint
  exact this.symm

/-- If `ν` has spectral gap `δ` in the representation `ρ`, every group element displaces a vector
at most `2/δ` times the `ν`-average displacement. -/
lemma poincare (ρ : UnitaryRep G) (ν : Measure G) [IsProbabilityMeasure ν] (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ ≤ repGap ν ρ) (w : EuclideanSpace ℂ (Fin ρ.dim)) (V : G) :
    ‖pim ρ V w - w‖ ≤ 2 / δ * ∫ g, ‖pim ρ g w - w‖ ∂ν := by
  set P : EuclideanSpace ℂ (Fin ρ.dim) → EuclideanSpace ℂ (Fin ρ.dim) :=
    fun x => ∫ g, pim ρ g x ∂(haarProbability (G := G)) with hP
  have hinvP : ∀ x a, pim ρ a (P x) = P x := by
    intro x a
    rw [hP]
    beta_reduce
    rw [← (pim ρ a).integral_comp_comm (pim_int ρ _ x)]
    simp only [← pim_mul]
    haveI : (haarProbability (G := G)).IsMulLeftInvariant := by
      unfold haarProbability
      infer_instance
    exact integral_mul_left_eq_self (fun g => pim ρ g x) a
  have hPfix : ∀ (μ : Measure G) [IsProbabilityMeasure μ] x, ∫ g, pim ρ g (P x) ∂μ = P x := by
    intro μ _ x
    simp only [hinvP]
    simp
  set w' := w - P w with hw'
  have hdisp : ∀ a, pim ρ a w' - w' = pim ρ a w - w := by
    intro a
    rw [hw', map_sub, hinvP]
    abel
  have hPw' : P w' = 0 := by
    have h1 : P w' = P w - P (P w) := by
      have : ∀ g, pim ρ g w' = pim ρ g w - pim ρ g (P w) := fun g => by rw [hw', map_sub]
      show ∫ g, pim ρ g w' ∂_ = _
      simp only [this]
      exact integral_sub (pim_int ρ _ _) (pim_int ρ _ _)
    have h2 : P (P w) = P w := hPfix _ w
    rw [h1, h2, sub_self]
  set T := Matrix.toEuclideanCLM (n := Fin ρ.dim) (𝕜 := ℂ)
    (ConstGapCircuits.moment ν ρ - invariantProjector ρ) with hT
  have hTx : ∀ x, T x = (∫ g, pim ρ g x ∂ν) - P x := fun x => by
    rw [hT, map_sub, ContinuousLinearMap.sub_apply, moment_apply]
    unfold invariantProjector
    rw [moment_apply]
  have hTw : T w' = ∫ g, pim ρ g w' ∂ν := by
    rw [hTx, hPw', sub_zero]
  have h1 : ‖T w'‖ ≤ (1 - δ) * ‖w'‖ := by
    refine (T.le_opNorm w').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : repGap ν ρ = 1 - ‖T‖ := rfl
    linarith
  have h2 : δ * ‖w'‖ ≤ ∫ g, ‖pim ρ g w - w‖ ∂ν := by
    have h3 : ∫ g, (pim ρ g w' - w') ∂ν = T w' - w' := by
      rw [integral_sub (pim_int ρ _ _) (integrable_const _), hTw]
      simp
    have h4 : ‖T w' - w'‖ ≤ ∫ g, ‖pim ρ g w - w‖ ∂ν := by
      rw [← h3]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [hdisp]
    have h5 : ‖w'‖ - ‖T w'‖ ≤ ‖T w' - w'‖ := by
      have h6 := norm_sub_norm_le w' (T w')
      rwa [norm_sub_rev w' (T w')] at h6
    linarith
  have h6 : ‖pim ρ V w - w‖ ≤ 2 * ‖w'‖ := by
    rw [← hdisp]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [pim_norm]
    ring
  refine h6.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  nlinarith

lemma word_bound (f : G → ℝ) (hf : Continuous f) (hf0 : f 1 = 0) (hfnn : ∀ g, 0 ≤ f g)
    (hsub : ∀ a b, f (a * b) ≤ f a + f b) [SecondCountableTopology G]
    (l : List (Measure G)) (hl : ∀ μ ∈ l, IsProbabilityMeasure μ) (B : ℝ)
    (hB : ∀ μ ∈ l, ∫ g, f g ∂μ ≤ B) :
    IsProbabilityMeasure (measureProduct l) ∧ ∫ g, f g ∂(measureProduct l) ≤ l.length * B := by
  have hint : ∀ (μ : Measure G) [IsFiniteMeasure μ], Integrable f μ := by
    intro μ _
    obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
    exact Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun g => hC _ (Set.mem_range_self g))
  have key : ∀ (l : List (Measure G)), (∀ μ ∈ l, IsProbabilityMeasure μ) →
      (∀ μ ∈ l, ∫ g, f g ∂μ ≤ B) → ∀ ν₀ : Measure G, IsProbabilityMeasure ν₀ →
      IsProbabilityMeasure (l.foldl Measure.mconv ν₀) ∧
        ∫ g, f g ∂(l.foldl Measure.mconv ν₀) ≤ ∫ g, f g ∂ν₀ + l.length * B := by
    intro l
    induction l with
    | nil =>
        intro _ _ ν₀ h
        exact ⟨h, by simp⟩
    | cons μ rest ih =>
        intro hp hb ν₀ hν₀
        haveI := hp μ List.mem_cons_self
        have hm : Measurable (fun p : G × G => p.1 * p.2) := continuous_mul.measurable
        haveI : IsProbabilityMeasure (Measure.mconv ν₀ μ) := by
          unfold Measure.mconv
          exact Measure.isProbabilityMeasure_map hm.aemeasurable
        have h1 : ∫ g, f g ∂(Measure.mconv ν₀ μ) ≤ ∫ g, f g ∂ν₀ + ∫ g, f g ∂μ := by
          unfold Measure.mconv
          rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
          have i1 : Integrable (fun p : G × G => f p.1) (ν₀.prod μ) := (hint ν₀).comp_fst μ
          have i2 : Integrable (fun p : G × G => f p.2) (ν₀.prod μ) := (hint μ).comp_snd ν₀
          have i3 : Integrable (fun p : G × G => f (p.1 * p.2)) (ν₀.prod μ) := by
            obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
            exact Integrable.of_bound (hf.comp continuous_mul).aestronglyMeasurable C
              (Filter.Eventually.of_forall fun p => hC _ (Set.mem_range_self _))
          refine (integral_mono i3 (i1.add i2) fun p => hsub _ _).trans (le_of_eq ?_)
          rw [integral_add' i1 i2, integral_fun_fst, integral_fun_snd]
          simp
        obtain ⟨h2, h3⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
          (fun a ha => hb a (List.mem_cons_of_mem _ ha)) _ this
        refine ⟨h2, ?_⟩
        rw [List.foldl_cons, List.length_cons]
        have h4 := hb μ List.mem_cons_self
        push_cast
        linarith
  have h := key l hl hB (Measure.dirac 1) inferInstance
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [integral_dirac' _ _ hf.stronglyMeasurable, hf0, zero_add]

end Abstract

/-! ### Locality as commutation with the single-bit `Z` and `X` -/

section Bits

variable {n : ℕ}

def flp (k : Fin n) (x : Qubits n) : Qubits n := Function.update x k (!x k)

lemma flp_flp (k : Fin n) (x : Qubits n) : flp k (flp k x) = x := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [flp]
  · simp [flp, Function.update_of_ne hi]

lemma flp_same (k : Fin n) (x : Qubits n) : flp k x k = !x k := by simp [flp]

lemma flp_ne (k i : Fin n) (h : i ≠ k) (x : Qubits n) : flp k x i = x i := by
  simp [flp, Function.update_of_ne h]

def Zk (k : Fin n) : QMat n := Matrix.diagonal fun x => if x k then -1 else 1

def Xk (k : Fin n) : QMat n := Matrix.of fun x y => if y = flp k x then 1 else 0

lemma Xk_mul (k : Fin n) (G : QMat n) (x y : Qubits n) : (Xk k * G) x y = G (flp k x) y := by
  rw [Matrix.mul_apply]
  simp only [Xk, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

lemma mul_Xk (k : Fin n) (G : QMat n) (x y : Qubits n) : (G * Xk k) x y = G x (flp k y) := by
  rw [Matrix.mul_apply]
  have : ∀ z, (y = flp k z) ↔ z = flp k y := fun z => by
    constructor
    · intro h
      rw [h, flp_flp]
    · intro h
      rw [h, flp_flp]
  simp only [Xk, Matrix.of_apply, this, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

def Comm (S : Finset (Fin n)) (G : QMat n) : Prop :=
  ∀ k, k ∉ S → G * Zk k = Zk k * G ∧ G * Xk k = Xk k * G

def Loc (S : Finset (Fin n)) (G : QMat n) : Prop :=
  (∀ x y : Qubits n, (∃ i, i ∉ S ∧ x i ≠ y i) → G x y = 0) ∧
  (∀ x y x' y' : Qubits n, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
    (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → G x y = G x' y')

lemma loc_of_comm (S : Finset (Fin n)) (G : QMat n) (h : Comm S G) : Loc S G := by
  constructor
  · rintro x y ⟨i, hi, hne⟩
    have h1 := congrFun (congrFun (h i hi).1 x) y
    rw [Zk, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have h2 : ((if y i then (-1 : ℂ) else 1) - (if x i then -1 else 1)) * G x y = 0 := by
      linear_combination h1
    refine (mul_eq_zero.mp h2).resolve_left ?_
    revert hne
    cases x i <;> cases y i <;> norm_num
  · intro x y x' y' hS hxy hxy'
    have hinv : ∀ k, k ∉ S → ∀ a b, G (flp k a) (flp k b) = G a b := by
      intro k hk a b
      have h1 := congrFun (congrFun (h k hk).2 a) (flp k b)
      rw [mul_Xk, Xk_mul, flp_flp] at h1
      exact h1.symm
    have key : ∀ (F : Finset (Fin n)) (a b a' b' : Qubits n), (∀ k ∈ F, k ∉ S) →
        (∀ i, i ∉ F → a i = a' i ∧ b i = b' i) → (∀ i ∈ F, a i = b i ∧ a' i = b' i) →
        (∀ i ∈ F, a i ≠ a' i) → G a b = G a' b' := by
      intro F
      induction F using Finset.induction with
      | empty =>
          intro a b a' b' _ h1 _ _
          rw [funext fun i => (h1 i (by simp)).1, funext fun i => (h1 i (by simp)).2]
      | insert k F hk ih =>
          intro a b a' b' hF h1 h2 h3
          have hkS := hF k (Finset.mem_insert_self _ _)
          rw [← hinv k hkS a b]
          have hab := h2 k (Finset.mem_insert_self _ _)
          have hne := h3 k (Finset.mem_insert_self _ _)
          have ha' : (!a k) = a' k := by
            revert hne
            cases a k <;> cases a' k <;> simp
          refine ih _ _ _ _ (fun i hi => hF i (Finset.mem_insert_of_mem hi))
            (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
          · by_cases hik : i = k
            · subst hik
              rw [flp_same, flp_same, ← hab.1, ← hab.2]
              exact ⟨ha', ha'⟩
            · rw [flp_ne k i hik, flp_ne k i hik]
              exact h1 i (by simp [hik, hi])
          · have hik : i ≠ k := fun e => hk (e ▸ hi)
            rw [flp_ne k i hik, flp_ne k i hik]
            exact h2 i (Finset.mem_insert_of_mem hi)
          · have hik : i ≠ k := fun e => hk (e ▸ hi)
            rw [flp_ne k i hik]
            exact h3 i (Finset.mem_insert_of_mem hi)
    set F := Finset.univ.filter fun i => x i ≠ x' i with hF
    have hFS : ∀ k ∈ F, k ∉ S := fun k hk hkS => (Finset.mem_filter.mp hk).2 (hS k hkS).1
    have hmem : ∀ i, i ∈ F ↔ x i ≠ x' i := fun i => by simp [hF]
    refine key F x y x' y' hFS (fun i hi => ?_) (fun i hi => ?_) (fun i hi => (hmem i).mp hi)
    · have h1 : x i = x' i := by
        by_contra h'
        exact hi ((hmem i).mpr h')
      refine ⟨h1, ?_⟩
      by_cases hiS : i ∈ S
      · exact (hS i hiS).2
      · rw [← hxy i hiS, ← hxy' i hiS, h1]
    · exact ⟨hxy i (hFS i hi), hxy' i (hFS i hi)⟩

lemma Had_Zk (k : Fin n) : QuantumHMMR.Dev.T14G.Had n * Zk k =
    Xk k * QuantumHMMR.Dev.T14G.Had n := by
  ext x y
  rw [Xk_mul, Zk, Matrix.mul_diagonal]
  have h : QuantumHMMR.Dev.T14G.chi (flp k x) y =
      QuantumHMMR.Dev.T14G.chi x y * (if y k then -1 else 1) := by
    unfold QuantumHMMR.Dev.T14G.chi
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun i => if x i && y i then (-1 : ℂ) else 1)
        (Finset.mem_univ k)]
    have : ∏ i ∈ Finset.univ.erase k, (if flp k x i && y i then (-1 : ℂ) else 1) =
        ∏ i ∈ Finset.univ.erase k, if x i && y i then (-1 : ℂ) else 1 :=
      Finset.prod_congr rfl fun i hi => by rw [flp_ne k i (Finset.ne_of_mem_erase hi)]
    rw [this, flp_same]
    cases x k <;> cases y k <;> simp
  simp only [QuantumHMMR.Dev.T14G.Had, Matrix.of_apply, h]
  ring

lemma comm_conj (S : Finset (Fin n)) (G : QMat n) (h : Comm S G) :
    Comm S (QuantumHMMR.Dev.T14G.Had n * G * QuantumHMMR.Dev.T14G.Had n) := by
  intro k hk
  obtain ⟨hz, hx⟩ := h k hk
  set A := QuantumHMMR.Dev.T14G.Had n with hA
  have hAA : A * A = 1 := QuantumHMMR.Dev.T14G.Had_sq
  have h1 : A * Zk k = Xk k * A := Had_Zk k
  have h2 : Zk k * A = A * Xk k := by
    have : A * (A * Zk k) * A = A * (Xk k * A) * A := by rw [h1]
    rw [← Matrix.mul_assoc A A, hAA, Matrix.one_mul] at this
    rw [this]
    simp only [Matrix.mul_assoc]
    rw [hAA, Matrix.mul_one]
  constructor
  · calc A * G * A * Zk k = A * G * (Xk k * A) := by rw [Matrix.mul_assoc (A * G), h1]
      _ = A * (G * Xk k) * A := by simp only [Matrix.mul_assoc]
      _ = (A * Xk k) * G * A := by rw [hx]; simp only [Matrix.mul_assoc]
      _ = Zk k * (A * G * A) := by rw [← h2]; simp only [Matrix.mul_assoc]
  · calc A * G * A * Xk k = A * G * (Zk k * A) := by rw [Matrix.mul_assoc (A * G), h2]
      _ = A * (G * Zk k) * A := by simp only [Matrix.mul_assoc]
      _ = (A * Zk k) * G * A := by rw [hz]; simp only [Matrix.mul_assoc]
      _ = Xk k * (A * G * A) := by rw [h1]; simp only [Matrix.mul_assoc]

/-- The group of unitaries fixing `|+ⁿ⟩` and acting as the identity outside `S`. -/
def K (S : Finset (Fin n)) : ClosedSubgroup (Matrix.unitaryGroup (Qubits n) ℂ) where
  carrier := {G | act G.val (uniformState (Qubits n)) = uniformState (Qubits n) ∧ Comm S G.val}
  one_mem' := ⟨QuantumHMMR.Dev.T14.act_one' _, fun k _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨?_, fun k hk => ⟨?_, ?_⟩⟩
    · rw [Submonoid.coe_mul, QuantumHMMR.Dev.T14.act_mul', hb, ha]
    · rw [Submonoid.coe_mul, Matrix.mul_assoc, (hb' k hk).1, ← Matrix.mul_assoc, (ha' k hk).1,
        Matrix.mul_assoc]
    · rw [Submonoid.coe_mul, Matrix.mul_assoc, (hb' k hk).2, ← Matrix.mul_assoc, (ha' k hk).2,
        Matrix.mul_assoc]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have h1 : (a⁻¹).val * a.val = 1 := by
      have := congrArg Subtype.val (inv_mul_cancel a)
      exact this
    have h2 : a.val * (a⁻¹).val = 1 := by
      have := congrArg Subtype.val (mul_inv_cancel a)
      exact this
    have hc : ∀ A : QMat n, a.val * A = A * a.val → (a⁻¹).val * A = A * (a⁻¹).val := by
      intro A h
      calc (a⁻¹).val * A = (a⁻¹).val * A * (a.val * (a⁻¹).val) := by rw [h2, Matrix.mul_one]
        _ = (a⁻¹).val * (A * a.val) * (a⁻¹).val := by simp only [Matrix.mul_assoc]
        _ = ((a⁻¹).val * a.val) * A * (a⁻¹).val := by rw [← h]; simp only [Matrix.mul_assoc]
        _ = A * (a⁻¹).val := by rw [h1, Matrix.one_mul]
    refine ⟨?_, fun k hk => ⟨hc _ (ha' k hk).1, hc _ (ha' k hk).2⟩⟩
    conv_lhs => rw [← ha]
    rw [← QuantumHMMR.Dev.T14.act_mul', h1, QuantumHMMR.Dev.T14.act_one']
  isClosed' := by
    have hv : Continuous (fun G : Matrix.unitaryGroup (Qubits n) ℂ => G.val) :=
      continuous_subtype_val
    refine IsClosed.inter (isClosed_eq ((QuantumHMMR.Dev.T14.continuous_act _).comp hv)
      continuous_const) ?_
    show IsClosed {G : Matrix.unitaryGroup (Qubits n) ℂ | ∀ k, k ∉ S →
      G.val * Zk k = Zk k * G.val ∧ G.val * Xk k = Xk k * G.val}
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
    · exact isClosed_eq (hv.matrix_mul continuous_const) (continuous_const.matrix_mul hv)
    · exact isClosed_eq (hv.matrix_mul continuous_const) (continuous_const.matrix_mul hv)

end Bits

/-! ### The controlled embedding -/

section Ctrl

variable {m : ℕ} (c : Fin (m + 1))

abbrev R2 (m : ℕ) := ConstGapCircuits.Qubits m

/-- Split off the control bit. -/
def E : Qubits (m + 1) ≃ Bool × R2 m :=
  (Fin.insertNthEquiv (fun _ => Bool) c).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm))

lemma E_fst (x : Qubits (m + 1)) : (E c x).1 = x c := rfl

lemma E_snd (x : Qubits (m + 1)) (j : Fin m) :
    (E c x).2 j = finTwoEquiv.symm (x (c.succAbove j)) := rfl

def blk (A B : Matrix (R2 m) (R2 m) ℂ) : Matrix (Bool × R2 m) (Bool × R2 m) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then (if p.1 then B p.2 q.2 else A p.2 q.2) else 0

lemma blk_mul (A B A' B' : Matrix (R2 m) (R2 m) ℂ) : blk A B * blk A' B' = blk (A * A') (B * B') := by
  ext ⟨b, r⟩ ⟨b', r'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> cases b' <;> simp [blk, Matrix.mul_apply]

lemma blk_one : blk (1 : Matrix (R2 m) (R2 m) ℂ) 1 = 1 := by
  ext ⟨b, r⟩ ⟨b', r'⟩
  simp only [blk, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : b = b' <;> cases b <;> simp [h]

lemma blk_star (A B : Matrix (R2 m) (R2 m) ℂ) : star (blk A B) = blk (star A) (star B) := by
  ext ⟨b, r⟩ ⟨b', r'⟩
  rw [Matrix.star_apply]
  cases b <;> cases b' <;> simp [blk, Matrix.star_apply]

noncomputable def low (A B : Matrix (R2 m) (R2 m) ℂ) : QMat (m + 1) :=
  (blk A B).submatrix (E c) (E c)

lemma low_mul (A B A' B' : Matrix (R2 m) (R2 m) ℂ) :
    low c A B * low c A' B' = low c (A * A') (B * B') := by
  unfold low
  rw [Matrix.submatrix_mul_equiv, blk_mul]

lemma low_one : low c (1 : Matrix (R2 m) (R2 m) ℂ) 1 = 1 := by
  unfold low
  rw [blk_one, Matrix.submatrix_one_equiv]

/-- The unitary `V` on the other `m` qubits, controlled on qubit `c` being `|−⟩`. -/
noncomputable def emb (V : Matrix (R2 m) (R2 m) ℂ) : QMat (m + 1) :=
  QuantumHMMR.Dev.T14G.Had (m + 1) * low c 1 V * QuantumHMMR.Dev.T14G.Had (m + 1)

lemma emb_mul (V W : Matrix (R2 m) (R2 m) ℂ) : emb c (V * W) = emb c V * emb c W := by
  unfold emb
  have h : low c 1 (V * W) = low c 1 V * low c 1 W := by rw [low_mul, Matrix.one_mul]
  rw [h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (QuantumHMMR.Dev.T14G.Had (m + 1)) (QuantumHMMR.Dev.T14G.Had (m + 1)),
    QuantumHMMR.Dev.T14G.Had_sq, Matrix.one_mul]

lemma emb_one : emb c (1 : Matrix (R2 m) (R2 m) ℂ) = 1 := by
  unfold emb
  rw [low_one, Matrix.mul_one, QuantumHMMR.Dev.T14G.Had_sq]

lemma emb_unitary (V : Matrix (R2 m) (R2 m) ℂ) (hV : V ∈ Matrix.unitaryGroup (R2 m) ℂ) :
    emb c V ∈ Matrix.unitaryGroup (Qubits (m + 1)) ℂ := by
  have h : low c 1 V ∈ Matrix.unitaryGroup (Qubits (m + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    unfold low
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ← Matrix.star_eq_conjTranspose, blk_star, blk_mul, star_one, Matrix.one_mul,
      Matrix.mem_unitaryGroup_iff.mp hV, blk_one, Matrix.submatrix_one_equiv]
  exact mul_mem (mul_mem QuantumHMMR.Dev.T14G.Had_unitary h) QuantumHMMR.Dev.T14G.Had_unitary

lemma emb_fix (V : Matrix (R2 m) (R2 m) ℂ) :
    act (emb c V) (uniformState (Qubits (m + 1))) = uniformState (Qubits (m + 1)) := by
  have h : QuantumHMMR.Dev.T14G.Ctl c (emb c V) := by
    apply QuantumHMMR.Dev.T14G.ctl_of_outside
    intro j hj i
    have hjc : (E c j).1 = false := by simpa [E_fst] using hj
    have h1 : (1 : QMat (m + 1)) i j = (1 : Matrix (Bool × R2 m) (Bool × R2 m) ℂ) (E c i) (E c j) := by
      simp only [Matrix.one_apply, (E c).injective.eq_iff]
    rw [h1, ← blk_one]
    show blk 1 V (E c i) (E c j) = blk 1 1 (E c i) (E c j)
    simp only [blk, Matrix.of_apply]
    split_ifs with h2 h3
    · rw [h2, hjc] at h3
      exact absurd h3 Bool.false_ne_true
    · rfl
    · rfl
  unfold act uniformState
  congr 1
  exact h _ (fun _ _ => rfl)

lemma emb_cont : Continuous (fun V : Matrix (R2 m) (R2 m) ℂ => emb c V) := by
  have h : Continuous (fun V : Matrix (R2 m) (R2 m) ℂ => low c 1 V) := by
    refine continuous_matrix fun x y => ?_
    show Continuous fun V : Matrix (R2 m) (R2 m) ℂ => if (E c x).1 = (E c y).1 then
      (if (E c x).1 then V (E c x).2 (E c y).2 else (1 : Matrix (R2 m) (R2 m) ℂ) (E c x).2 (E c y).2)
      else 0
    split_ifs
    · exact (continuous_apply _).comp (continuous_apply _)
    · exact continuous_const
    · exact continuous_const
  exact (continuous_const.matrix_mul h).matrix_mul continuous_const

/-! #### Commutation -/

def Zs (j : Fin m) : Matrix (R2 m) (R2 m) ℂ := Matrix.diagonal fun r => if r j = 0 then 1 else -1

def Xs (j : Fin m) : Matrix (R2 m) (R2 m) ℂ :=
  Matrix.of fun r s => if s = Function.update r j (r j).rev then 1 else 0

lemma Zk_low (j : Fin m) : Zk (c.succAbove j) = low c (Zs j) (Zs j) := by
  ext x y
  show _ = blk (Zs j) (Zs j) (E c x) (E c y)
  have hz : ∀ b : Bool, (finTwoEquiv.symm b = (0 : Fin 2)) ↔ b = false := by
    intro b
    cases b <;> decide
  have h : ∀ r s : R2 m, (if (E c x).1 = true then Zs j r s else Zs j r s) = Zs j r s :=
    fun r s => ite_self _
  simp only [blk, Matrix.of_apply, h]
  simp only [Zk, Zs, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true, E_snd, hz]
    cases x (c.succAbove j) <;> simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exact absurd ((E c).injective (Prod.ext h1 h2)) hxy
    · exact absurd ((E c).injective (Prod.ext h1 h2)) hxy
    · rfl
    · rfl

lemma Xk_low (j : Fin m) : Xk (c.succAbove j) = low c (Xs j) (Xs j) := by
  ext x y
  show _ = blk (Xs j) (Xs j) (E c x) (E c y)
  have h : ∀ r s : R2 m, (if (E c x).1 = true then Xs j r s else Xs j r s) = Xs j r s :=
    fun r s => ite_self _
  simp only [blk, Matrix.of_apply, h]
  simp only [Xk, Xs, Matrix.of_apply]
  have hrev : ∀ b : Bool, (finTwoEquiv.symm b).rev = finTwoEquiv.symm (!b) := by
    intro b
    cases b <;> decide
  have hflip : y = flp (c.succAbove j) x ↔
      (E c x).1 = (E c y).1 ∧ (E c y).2 = Function.update (E c x).2 j ((E c x).2 j).rev := by
    have h1 : E c (flp (c.succAbove j) x) =
        ((E c x).1, Function.update (E c x).2 j ((E c x).2 j).rev) := by
      refine Prod.ext ?_ (funext fun i => ?_)
      · rw [E_fst, E_fst, flp_ne _ _ (Fin.succAbove_ne c j).symm]
      · show finTwoEquiv.symm (flp (c.succAbove j) x (c.succAbove i)) =
          Function.update (E c x).2 j ((E c x).2 j).rev i
        by_cases hi : i = j
        · subst hi
          rw [flp_same, Function.update_self, E_snd, hrev]
        · rw [flp_ne _ _ (fun e => hi (Fin.succAbove_right_injective e)),
            Function.update_of_ne hi, E_snd]
    rw [← (E c).injective.eq_iff, h1, Prod.ext_iff]
    exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
  simp only [hflip, ite_and]

lemma comm_emb (T : Finset (Fin m)) (V : Matrix (R2 m) (R2 m) ℂ)
    (hZ : ∀ j, j ∉ T → V * Zs j = Zs j * V) (hX : ∀ j, j ∉ T → V * Xs j = Xs j * V)
    (S : Finset (Fin (m + 1))) (hc : c ∈ S) (hT : ∀ j ∈ T, c.succAbove j ∈ S) :
    Comm S (emb c V) := by
  apply comm_conj
  intro k hk
  have hkc : k ≠ c := fun e => hk (e ▸ hc)
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkc
  have hj : j ∉ T := fun h => hk (hT j h)
  constructor
  · rw [Zk_low, low_mul, low_mul, hZ j hj, Matrix.one_mul, Matrix.mul_one]
  · rw [Xk_low, low_mul, low_mul, hX j hj, Matrix.one_mul, Matrix.mul_one]

lemma local_comm (T : Finset (Fin m)) (V : ConstGapCircuits.SU m)
    (hV : V ∈ ConstGapCircuits.localUnitary T) (j : Fin m) (hj : j ∉ T) :
    V.val * Zs j = Zs j * V.val ∧ V.val * Xs j = Xs j * V.val := by
  have hjc : j ∈ Tᶜ := Finset.mem_compl.mpr hj
  have hag : ∀ x y : R2 m, ((∀ i, i ∉ Tᶜ → x i = y i) ∧ (fun i : ↥(Tᶜ) => x i) = fun i : ↥(Tᶜ) => y i) ↔
      x = y := by
    intro x y
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hi : i ∈ Tᶜ
      · exact congrFun h2 ⟨i, hi⟩
      · exact h1 i hi
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
  constructor
  · apply hV
    refine ⟨Matrix.diagonal fun a => if a ⟨j, hjc⟩ = 0 then 1 else -1, fun x y => ?_⟩
    simp only [Zs, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [if_neg hxy]
      split_ifs with h1 h2 <;> first
        | rfl
        | exact absurd ((hag x y).mp ⟨h1, h2⟩) hxy
  · apply hV
    refine ⟨Matrix.of fun a b =>
      if b = Function.update a ⟨j, hjc⟩ (a ⟨j, hjc⟩).rev then 1 else 0, fun x y => ?_⟩
    simp only [Xs, Matrix.of_apply]
    have hiff : y = Function.update x j (x j).rev ↔ (∀ i, i ∉ Tᶜ → x i = y i) ∧
        (fun i : ↥(Tᶜ) => y i) = Function.update (fun i : ↥(Tᶜ) => x i) (⟨j, hjc⟩ : ↥(Tᶜ)) (x j).rev := by
      constructor
      · rintro rfl
        refine ⟨fun i hi => ?_, funext fun i => ?_⟩
        · have : i ≠ j := fun e => hi (e ▸ hjc)
          rw [Function.update_of_ne this]
        · by_cases h : i = ⟨j, hjc⟩
          · subst h
            simp
          · have : (i : Fin m) ≠ j := fun e => h (Subtype.ext e)
            rw [Function.update_of_ne h, Function.update_of_ne this]
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : i ∈ Tᶜ
        · have := congrFun h2 ⟨i, hi⟩
          by_cases h : i = j
          · subst h
            simpa using this
          · rw [Function.update_of_ne h]
            rw [Function.update_of_ne (fun e => h (Subtype.ext_iff.mp e))] at this
            exact this
        · have : i ≠ j := fun e => hi (e ▸ hjc)
          rw [Function.update_of_ne this]
          exact (h1 i hi).symm
    simp only [hiff, ite_and]

end Ctrl

end QuantumHMMR.Dev.T14C

namespace QuantumHMMR.Dev.T14C

open QuantumHMMR.Dev.T14W

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

variable {n t : ℕ}

lemma K_mono {S T : Finset (Fin n)} (h : S ⊆ T) (G : Matrix.unitaryGroup (Qubits n) ℂ)
    (hG : G ∈ K S) : G ∈ K T :=
  ⟨hG.1, fun k hk => hG.2 k fun hkS => hk (h hkS)⟩

lemma mem_K (S : Finset (Fin n)) (G : Matrix.unitaryGroup (Qubits n) ℂ)
    (h1 : act G.val (uniformState (Qubits n)) = uniformState (Qubits n)) (h2 : Comm S G.val) :
    G ∈ K S := ⟨h1, h2⟩

/-- The Haar law of `K S` has a Poincaré inequality, and is supported on `S`-local unitaries. -/
lemma haar_K (S : Finset (Fin n)) : ∃ μ : Measure (QMat n), IsProbabilityMeasure μ ∧
    (∀ᵐ G ∂μ, G ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
      act G (uniformState (Qubits n)) = uniformState (Qubits n) ∧ Loc S G) ∧
    ∀ h ∈ K S, ∀ w : H n t, ‖rho h.val w - w‖ ^ 2 ≤ 4 * ∫ G, Del G w ∂μ := by
  haveI : CompactSpace (K S) := isCompact_iff_compactSpace.mp (K S).isClosed'.isCompact
  letI : MeasurableSpace (K S) := borel _
  haveI : BorelSpace (K S) := ⟨rfl⟩
  set ν : Measure (K S) := ConstGapCircuits.haarProbability with hν
  haveI : ν.IsHaarMeasure := by
    rw [hν]
    unfold ConstGapCircuits.haarProbability
    infer_instance
  haveI : IsProbabilityMeasure ν := by
    rw [hν]
    infer_instance
  set f : K S → QMat n := fun g => g.val.val with hf
  have hfc : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  refine ⟨Measure.map f ν, Measure.isProbabilityMeasure_map hfc.measurable.aemeasurable, ?_, ?_⟩
  · have hset : IsClosed {G : QMat n | G ∈ Set.range f} :=
      (isCompact_range hfc).isClosed
    have h : ∀ᵐ G ∂Measure.map f ν, G ∈ Set.range f :=
      (ae_map_iff hfc.measurable.aemeasurable hset.measurableSet).mpr
        (Filter.Eventually.of_forall fun g => Set.mem_range_self g)
    refine h.mono ?_
    rintro G ⟨g, rfl⟩
    exact ⟨g.val.2, g.2.1, loc_of_comm S _ g.2.2⟩
  · intro h hh w
    set F : K S → ℝ := fun k => Del (f k) w with hF
    have hFc : Continuous F := by
      have : Continuous (fun U : QMat n => Del U w) :=
        (((continuous_rho w).sub continuous_const).norm).pow 2
      exact this.comp hfc
    have hFint : ∀ g : K S → K S, Continuous g → Integrable (fun k => F (g k)) ν := by
      intro g hg
      obtain ⟨C, hC⟩ := (isCompact_range (hFc.comp hg)).isBounded.exists_norm_le
      exact Integrable.of_bound (hFc.comp hg).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun k => hC _ (Set.mem_range_self k))
    have hmap : ∫ G, Del G w ∂Measure.map f ν = ∫ k, F k ∂ν := by
      have : Continuous (fun U : QMat n => Del U w) :=
        (((continuous_rho w).sub continuous_const).norm).pow 2
      rw [integral_map hfc.measurable.aemeasurable this.aestronglyMeasurable]
    set h' : K S := ⟨h, hh⟩ with hh'
    have hright : ∫ k, F (k * h'⁻¹) ∂ν = ∫ k, F k ∂ν := by
      have hm : Measurable (fun k : K S => k * h'⁻¹) := (continuous_mul_const _).measurable
      have h1 := QuantumHMMR.Dev.T14.map_mul_right_of_compact ν h'⁻¹
      conv_rhs => rw [← h1]
      rw [integral_map hm.aemeasurable hFc.aestronglyMeasurable]
    have hpt : ∀ k : K S, F h' ≤ 2 * F (k * h'⁻¹) + 2 * F k := by
      intro k
      set a : QMat n := f (h' * k⁻¹) with ha
      set b : QMat n := f k with hb
      have hau : a ∈ Matrix.unitaryGroup (Qubits n) ℂ := (h' * k⁻¹).val.2
      have hab : f h' = a * b := by
        have : h' = (h' * k⁻¹) * k := by group
        conv_lhs => rw [this]
        rfl
      have hinv : f (k * h'⁻¹) * a = 1 := by
        have : (k * h'⁻¹) * (h' * k⁻¹) = 1 := by group
        have := congrArg f this
        exact this
      have h1 : ‖rho a w - w‖ = ‖rho (f (k * h'⁻¹)) w - w‖ := by
        have hbu : f (k * h'⁻¹) ∈ Matrix.unitaryGroup (Qubits n) ℂ := (k * h'⁻¹).val.2
        rw [← norm_rho _ hbu (rho a w - w)]
        have : rho (f (k * h'⁻¹)) (rho a w - w) = w - rho (f (k * h'⁻¹)) w := by
          simp only [rho_eq, Mop_sub, ← Mop_mul, ← T14W.R_mul, hinv, R_one, Mop_one]
        rw [this, norm_sub_rev]
      have h2 : ‖rho (f h') w - w‖ ≤ ‖rho b w - w‖ + ‖rho a w - w‖ := by
        have e : rho (f h') w - w = rho a (rho b w - w) + (rho a w - w) := by
          rw [hab]
          simp only [rho_eq, T14W.R_mul, Mop_mul, Mop_sub]
          abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_rho a hau]
      rw [h1] at h2
      simp only [hF, Del, ← hb]
      nlinarith [norm_nonneg (rho (f h') w - w), sq_nonneg (‖rho b w - w‖ -
        ‖rho (f (k * h'⁻¹)) w - w‖)]
    have h3 : F h' ≤ ∫ k, (2 * F (k * h'⁻¹) + 2 * F k) ∂ν := by
      have h4 := integral_mono (μ := ν) (integrable_const (F h'))
        (g := fun k => 2 * F (k * h'⁻¹) + 2 * F k)
        (((hFint _ (continuous_mul_const _)).const_mul 2).add ((hFint id continuous_id).const_mul 2))
        hpt
      simpa using h4
    have i1 : Integrable (fun k => 2 * F (k * h'⁻¹)) ν :=
      (hFint _ (continuous_mul_const _)).const_mul 2
    have i2 : Integrable (fun k => 2 * F k) ν := (hFint id continuous_id).const_mul 2
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, hright] at h3
    rw [hmap]
    refine le_trans (le_of_eq rfl) (h3.trans (le_of_eq (by ring)))

/-- The controlled unitaries are controlled by the local walk: a Poincaré inequality with constant
polynomial in `n`. -/
theorem controlled_poincare :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ k : ℕ, ∀ n : ℕ, 64 ≤ n → ∀ t : ℕ, 1 ≤ t →
      ∃ μ : Measure (QMat n), IsProbabilityMeasure μ ∧
        (∀ᵐ G ∂μ, G ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
          act G (uniformState (Qubits n)) = uniformState (Qubits n) ∧
          ∃ S : Finset (Fin n), S.card ≤ 3 ∧
            (∀ x y : Qubits n, (∃ i, i ∉ S ∧ x i ≠ y i) → G x y = 0) ∧
            (∀ x y x' y' : Qubits n, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
              (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → G x y = G x' y')) ∧
        ∀ c : Fin n, ∀ U : QMat n, U ∈ Matrix.unitaryGroup (Qubits n) ℂ →
          (∀ v : Qubits n → ℂ, (∀ x b, v (Function.update x c b) = v x) → U.mulVec v = v) →
          ∀ w : (Fin t → Qubits n) × (Fin t → Qubits n) → ℂ,
            ∑ i, ‖(∑ j, qubitTensorPower t U i.1 j.1 *
                (starRingEnd ℂ) (qubitTensorPower t U i.2 j.2) * w j) - w i‖ ^ 2
              ≤ A * ((n : ℝ) + t) ^ k *
                ∫ G, ∑ i, ‖(∑ j, qubitTensorPower t G i.1 j.1 *
                  (starRingEnd ℂ) (qubitTensorPower t G i.2 j.2) * w j) - w i‖ ^ 2 ∂μ := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 ^ 56 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    exact one_le_pow₀ one_le_two
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  refine ⟨κ ^ 2 * 4, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ1) (by norm_num), 5,
    fun n hn t _ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 63 ≤ m := by omega
  choose μS hμp hμs hμP using fun S : Finset (Fin (m + 1)) => haar_K (t := t) S
  set 𝒮 : Finset (Finset (Fin (m + 1))) := Finset.univ.powersetCard 3 with h𝒮
  have h𝒮card : 𝒮.card = (m + 1).choose 3 := by
    rw [h𝒮, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h𝒮0 : 0 < 𝒮.card := by
    rw [h𝒮card]
    exact Nat.choose_pos (by omega)
  set N : ℕ := 𝒮.card with hN
  set μ : Measure (QMat (m + 1)) := (N : ℝ≥0∞)⁻¹ • ∑ S ∈ 𝒮, μS S with hμ
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, Measure.smul_apply, Measure.finsetSum_apply]
    have : ∀ S ∈ 𝒮, μS S Set.univ = 1 := fun S _ => by
      haveI := hμp S
      exact measure_univ
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul, ← hN]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h𝒮0.ne') (ENNReal.natCast_ne_top _)
  have hμgood : ∀ᵐ G ∂μ, G ∈ Matrix.unitaryGroup (Qubits (m + 1)) ℂ ∧
      act G (uniformState (Qubits (m + 1))) = uniformState (Qubits (m + 1)) ∧
      ∃ S : Finset (Fin (m + 1)), S.card ≤ 3 ∧ Loc S G := by
    rw [hμ]
    refine Measure.ae_smul_measure ?_ _
    rw [← Measure.sum_coe_finset, Measure.ae_sum_iff]
    rintro ⟨S, hS⟩
    refine (hμs S).mono fun G h => ⟨h.1, h.2.1, S, ?_, h.2.2⟩
    rw [(Finset.mem_powersetCard.mp hS).2]
  haveI := hμprob
  refine ⟨μ, hμprob, hμgood, ?_⟩
  intro c U hU hctl w0
  set w : H (m + 1) t := WithLp.toLp 2 w0 with hw
  have hDel : ∀ U : QMat (m + 1), Del U w = ∑ i, ‖(∑ j, qubitTensorPower t U i.1 j.1 *
      (starRingEnd ℂ) (qubitTensorPower t U i.2 j.2) * w0 j) - w0 i‖ ^ 2 := by
    intro U
    unfold Del
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  simp only [← hDel]
  set D : ℝ := ∫ G, Del G w ∂μ with hD
  have hD0 : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hμu : Uni μ := hμgood.mono fun _ h => h.1
  have hDelc : Continuous (fun U : QMat (m + 1) => Del U w) :=
    (((continuous_rho w).sub continuous_const).norm).pow 2
  have hDint : ∀ S, Integrable (fun G => Del G w) (μS S) := by
    intro S
    haveI := hμp S
    obtain ⟨C, hC⟩ := (QuantumHMMR.Dev.T14.unitary_isCompact (m + 1)).exists_bound_of_continuousOn
      hDelc.continuousOn
    exact Integrable.of_bound hDelc.aestronglyMeasurable C ((hμs S).mono fun U hU => hC U hU.1)
  have hSD : ∀ S ∈ 𝒮, ∫ G, Del G w ∂μS S ≤ N * D := by
    intro S hS
    have h1 : D = (N : ℝ)⁻¹ * ∑ T ∈ 𝒮, ∫ G, Del G w ∂μS T := by
      rw [hD, hμ, integral_smul_measure, integral_finsetSum_measure (fun T _ => hDint T),
        ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    have h2 : ∫ G, Del G w ∂μS S ≤ ∑ T ∈ 𝒮, ∫ G, Del G w ∂μS T :=
      Finset.single_le_sum (f := fun T => ∫ G, Del G w ∂μS T)
        (fun T _ => integral_nonneg fun _ => sq_nonneg _) hS
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h𝒮0.ne'), one_mul]
    exact h2
  set B : ℝ := Real.sqrt (4 * (N * D)) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  -- every element of some `K T` with `|T| ≤ 3` moves `w` by at most `B`
  have hlocal : ∀ (T : Finset (Fin (m + 1))), T.card ≤ 3 → ∀ h ∈ K T, ‖rho h.val w - w‖ ≤ B := by
    intro T hT h hh
    obtain ⟨S, hTS, hS⟩ := Finset.exists_superset_card_eq (s := T) (n := 3) hT
      (by rw [Fintype.card_fin]; omega)
    have hSmem : S ∈ 𝒮 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
    apply Real.le_sqrt_of_sq_le
    exact (hμP S h (K_mono hTS h hh) w).trans
      (mul_le_mul_of_nonneg_left (hSD S hSmem) (by norm_num))
  -- write `U` as a controlled unitary
  set Hd := QuantumHMMR.Dev.T14G.Had (m + 1) with hHd
  have hHH : Hd * Hd = 1 := QuantumHMMR.Dev.T14G.Had_sq
  set U' : QMat (m + 1) := Hd * U * Hd with hU'
  have hU'u : U' ∈ Matrix.unitaryGroup (Qubits (m + 1)) ℂ :=
    mul_mem (mul_mem QuantumHMMR.Dev.T14G.Had_unitary hU) QuantumHMMR.Dev.T14G.Had_unitary
  have hcol : ∀ j : Qubits (m + 1), j c = false → ∀ i, U' i j = (1 : QMat (m + 1)) i j := by
    intro j hj i
    have h1 : U *ᵥ (fun x => Hd x j) = fun x => Hd x j := by
      apply hctl
      intro x b
      simp only [hHd, QuantumHMMR.Dev.T14G.Had, Matrix.of_apply]
      congr 1
      unfold QuantumHMMR.Dev.T14G.chi
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = c
      · subst hk
        simp [hj]
      · rw [Function.update_of_ne hk]
    have h2 : ∀ k, (U * Hd) k j = Hd k j := fun k => congrFun h1 k
    have h3 : U' i j = (Hd * Hd) i j := by
      rw [hU', Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [h2]
    rw [h3, hHH]
  set V' : Matrix (R2 m) (R2 m) ℂ :=
    Matrix.of fun r s => U' ((E c).symm (true, r)) ((E c).symm (true, s)) with hV'
  have hrow : ∀ i k : Qubits (m + 1), i c = false → i ≠ k → U' i k = 0 := by
    intro i k hi hik
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU'u) i) k
    rw [Matrix.mul_apply, Matrix.one_apply_ne hik] at h1
    simp only [Matrix.star_apply, hcol i hi, Matrix.one_apply, apply_ite star, star_one,
      star_zero, ite_mul, one_mul, zero_mul] at h1
    rwa [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)] at h1
  have hlow : U' = low c 1 V' := by
    ext x y
    show _ = blk 1 V' (E c x) (E c y)
    simp only [blk, Matrix.of_apply]
    rcases Bool.eq_false_or_eq_true (y c) with hy | hy
    · rw [show (E c y).1 = true from hy]
      rcases Bool.eq_false_or_eq_true (x c) with hx | hx
      swap
      · rw [show (E c x).1 = false from hx, if_neg Bool.false_ne_true]
        refine hrow x y hx fun h => ?_
        rw [h, hy] at hx
        exact Bool.false_ne_true hx.symm
      · rw [show (E c x).1 = true from hx, if_pos rfl, if_pos rfl, hV', Matrix.of_apply]
        have ex : (E c).symm (true, (E c x).2) = x := by
          rw [Equiv.symm_apply_eq]
          exact Prod.ext (by rw [E_fst, hx]) rfl
        have ey : (E c).symm (true, (E c y).2) = y := by
          rw [Equiv.symm_apply_eq]
          exact Prod.ext (by rw [E_fst, hy]) rfl
        rw [ex, ey]
    · rw [hcol y hy, show (E c y).1 = false from hy]
      rcases Bool.eq_false_or_eq_true (x c) with hx | hx
      swap
      · rw [show (E c x).1 = false from hx, if_pos rfl, if_neg Bool.false_ne_true]
        have hiff : (E c x).2 = (E c y).2 ↔ x = y := by
          constructor
          · intro h
            apply (E c).injective
            exact Prod.ext (by rw [E_fst, E_fst, hx, hy]) h
          · rintro rfl
            rfl
        simp only [Matrix.one_apply, hiff]
      · rw [show (E c x).1 = true from hx, if_neg (by simp), Matrix.one_apply_ne]
        intro h
        rw [h, hy] at hx
        exact Bool.false_ne_true hx
  have hV'u : V' ∈ Matrix.unitaryGroup (R2 m) ℂ := by
    have h1 : low c 1 V' * star (low c 1 V') = 1 := by
      rw [← hlow]
      exact Matrix.mem_unitaryGroup_iff.mp hU'u
    have h2 : star (low c 1 V') = low c 1 (star V') := by
      unfold low
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        ← Matrix.star_eq_conjTranspose, blk_star, star_one]
    rw [h2, low_mul, Matrix.one_mul] at h1
    rw [Matrix.mem_unitaryGroup_iff]
    ext r s
    have h3 := congrFun (congrFun h1 ((E c).symm (true, r))) ((E c).symm (true, s))
    unfold low at h3
    rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
    simp only [blk, Matrix.of_apply, if_true] at h3
    rw [h3]
    simp only [Matrix.one_apply, (E c).symm.injective.eq_iff, Prod.mk.injEq, true_and]
  have hUemb : U = emb c V' := by
    unfold emb
    rw [← hlow, hU', ← hHd]
    simp only [← Matrix.mul_assoc, hHH, Matrix.one_mul]
    rw [Matrix.mul_assoc, hHH, Matrix.mul_one]
  -- split off the determinant
  set M : ℕ := Fintype.card (R2 m) with hM
  have hM0 : M ≠ 0 := Fintype.card_ne_zero
  have hdet : ‖V'.det‖ = 1 := by
    have h1 := Matrix.det_of_mem_unitary hV'u
    exact CStarRing.norm_of_mem_unitary h1
  set z : ℂ := V'.det ^ ((M : ℂ)⁻¹) with hz
  have hzM : z ^ M = V'.det := Complex.cpow_nat_inv_pow _ hM0
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ M = 1 := by rw [← norm_pow, hzM, hdet]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM0).mp this
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj', hz1]; simp
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  set V : Matrix (R2 m) (R2 m) ℂ := conj z • V' with hV
  have hscal : ∀ a : ℂ, a * conj a = 1 → (a • (1 : Matrix (R2 m) (R2 m) ℂ)) ∈
      Matrix.unitaryGroup (R2 m) ℂ := by
    intro a ha
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, RCLike.star_def, ha, one_smul]
  have hVSU : V ∈ Matrix.specialUnitaryGroup (R2 m) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · have : V = (conj z • (1 : Matrix (R2 m) (R2 m) ℂ)) * V' := by
        rw [hV, Matrix.smul_mul, Matrix.one_mul]
      rw [this]
      exact mul_mem (hscal _ (by rw [Complex.conj_conj, mul_comm, hzz])) hV'u
    · rw [hV, Matrix.det_smul, ← hM, ← hzM, ← mul_pow, mul_comm, hzz, one_pow]
  set W : ConstGapCircuits.SU m := ⟨V, hVSU⟩ with hW
  have hsplit : U = emb c (z • 1) * emb c V := by
    rw [← emb_mul, hUemb, hV, Matrix.smul_mul, Matrix.one_mul, smul_smul, hzz, one_smul]
  have hphase : ‖rho (emb c (z • 1)) w - w‖ ≤ B := by
    have hu := emb_unitary c _ (hscal z hzz)
    set h0 : Matrix.unitaryGroup (Qubits (m + 1)) ℂ := ⟨emb c (z • 1), hu⟩ with hh0
    have hv : h0.val = emb c (z • 1) := rfl
    clear_value h0
    have hK : h0 ∈ K {c} := by
      have hc1 : (z • (1 : Matrix (R2 m) (R2 m) ℂ)) = z • 1 := rfl
      refine mem_K _ _ (by rw [hv]; exact emb_fix c _) ?_
      rw [hv]
      refine comm_emb c ∅ _ (fun j _ => ?_) (fun j _ => ?_) {c} (Finset.mem_singleton_self _)
        (fun j hj => absurd hj (Finset.notMem_empty _))
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [← hv]
    exact hlocal {c} (by rw [Finset.card_singleton]; omega) h0 hK
  -- the representation of `SU(2^m)` obtained from the controlled embedding
  have hWu : ∀ g : ConstGapCircuits.SU m, g.val ∈ Matrix.unitaryGroup (R2 m) ℂ := fun g =>
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  set d : ℕ := Fintype.card (Ix (m + 1) t) with hd
  set e : Ix (m + 1) t ≃ Fin d := Fintype.equivFin _ with he
  have hrep : ∀ g : ConstGapCircuits.SU m,
      (R (emb c g.val) : Matrix (Ix (m + 1) t) (Ix (m + 1) t) ℂ).submatrix e.symm e.symm ∈
        Matrix.unitaryGroup (Fin d) ℂ := by
    intro g
    have h := R_unitary (t := t) _ (emb_unitary c _ (hWu g))
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp h, Matrix.submatrix_one_equiv]
  set ρ : ConstGapCircuits.UnitaryRep (ConstGapCircuits.SU m) :=
    { dim := d
      hom :=
        { toFun := fun g => ⟨_, hrep g⟩
          map_one' := by
            apply Subtype.ext
            show (R (emb c (1 : Matrix (R2 m) (R2 m) ℂ)) :
              Matrix (Ix (m + 1) t) (Ix (m + 1) t) ℂ).submatrix e.symm e.symm = 1
            rw [emb_one, R_one, Matrix.submatrix_one_equiv]
          map_mul' := fun a b => by
            apply Subtype.ext
            show (R (emb c (a.val * b.val)) :
              Matrix (Ix (m + 1) t) (Ix (m + 1) t) ℂ).submatrix e.symm e.symm = _
            rw [emb_mul, T14W.R_mul, ← Matrix.submatrix_mul_equiv _ _ _ e.symm]
            rfl }
      continuous_hom := by
        refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
        exact (continuous_R (e.symm i) (e.symm j)).comp
          ((emb_cont c).comp continuous_subtype_val) } with hρ
  set Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e with hΦ
  have hΦap : ∀ (x : H (m + 1) t) (i : Fin d), Φ x i = x (e.symm i) := fun x i => by
    rw [hΦ, LinearIsometryEquiv.piLpCongrLeft_apply]
    rfl
  have hint : ∀ g : ConstGapCircuits.SU m,
      ‖pim ρ g (Φ w) - Φ w‖ = ‖rho (emb c g.val) w - w‖ := by
    intro g
    have : pim ρ g (Φ w) = Φ (rho (emb c g.val) w) := by
      ext i
      rw [hΦap]
      have h1 : WithLp.ofLp (pim ρ g (Φ w)) = (ρ.hom g).val *ᵥ WithLp.ofLp (Φ w) :=
        Matrix.ofLp_toEuclideanCLM _ _
      rw [h1]
      show ∑ j : Fin d, R (emb c g.val) (e.symm i) (e.symm j) * (Φ w) j =
        ∑ k, R (emb c g.val) (e.symm i) k * w k
      simp only [hΦap]
      exact Equiv.sum_comp e.symm (fun k => R (emb c g.val) (e.symm i) k * w k)
    rw [this, ← map_sub, Φ.norm_map]
  have hgap : (1 / 2 ^ 53 : ℝ) ≤ ConstGapCircuits.repGap (ConstGapCircuits.bruc m) ρ := by
    have h := ConstGapCircuits.main_spectral_gaps.2.2.1 m (by omega)
    refine h.le.trans ?_
    unfold ConstGapCircuits.spectralGap at h ⊢
    by_cases hb : BddBelow (Set.range fun ρ : ConstGapCircuits.UnitaryRep (ConstGapCircuits.SU m) =>
        ConstGapCircuits.repGap (ConstGapCircuits.bruc m) ρ)
    · exact ciInf_le hb ρ
    · rw [Real.iInf_of_not_bddBelow hb] at h
      exact absurd h (not_lt.mpr (by positivity))
  set f : ConstGapCircuits.SU m → ℝ := fun g => ‖rho (emb c g.val) w - w‖ with hf
  have hfc : Continuous f :=
    (((continuous_rho w).comp ((emb_cont c).comp continuous_subtype_val)).sub continuous_const).norm
  have hf1 : f 1 = 0 := by
    show ‖rho (emb c (1 : Matrix (R2 m) (R2 m) ℂ)) w - w‖ = 0
    rw [emb_one, rho_eq, R_one, Mop_one, sub_self, norm_zero]
  have hfsub : ∀ a b, f (a * b) ≤ f a + f b := by
    intro a b
    have h1 := norm_rho_prod (t := t) [emb c a.val, emb c b.val] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨emb_unitary c _ (hWu a), emb_unitary c _ (hWu b)⟩) w
    have e1 : rho (emb c (a * b).val) w - w =
        rho (emb c a.val) (rho (emb c b.val) w - w) + (rho (emb c a.val) w - w) := by
      have : (a * b).val = a.val * b.val := rfl
      rw [this, emb_mul]
      simp only [rho_eq, T14W.R_mul, Mop_mul, Mop_sub]
      abel
    show ‖rho (emb c (a * b).val) w - w‖ ≤ _
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rho _ (emb_unitary c _ (hWu a)), add_comm]
  set γ : Fin (m - 1) → Measure (ConstGapCircuits.SU m) := fun j =>
    ConstGapCircuits.haarOn (ConstGapCircuits.localUnitary (ConstGapCircuits.edgeSupport m j)) with hγ
  have hγp : ∀ j, IsProbabilityMeasure (γ j) := fun j => by
    rw [hγ]
    infer_instance
  have hγB : ∀ j, ∫ g, f g ∂γ j ≤ B := by
    intro j
    haveI := hγp j
    set Tj := ConstGapCircuits.edgeSupport m j with hTj
    have hclosed : IsClosed {g : ConstGapCircuits.SU m | f g ≤ B} := isClosed_le hfc continuous_const
    have hae : ∀ᵐ g ∂γ j, f g ≤ B := by
      rw [hγ]
      unfold ConstGapCircuits.haarOn
      refine (ae_map_iff continuous_subtype_val.measurable.aemeasurable
        hclosed.measurableSet).mpr (Filter.Eventually.of_forall fun g => ?_)
      have hu := emb_unitary c _ (hWu g.val)
      set S : Finset (Fin (m + 1)) := insert c (Tj.image c.succAbove) with hS
      have hScard : S.card ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans ?_))
        rw [hTj]
        unfold ConstGapCircuits.edgeSupport
        exact (Finset.card_insert_le _ _).trans (by simp)
      set h0 : Matrix.unitaryGroup (Qubits (m + 1)) ℂ := ⟨emb c g.val.val, hu⟩ with hh0
      have hv : h0.val = emb c g.val.val := rfl
      clear_value h0
      have hK : h0 ∈ K S := by
        refine mem_K _ _ (by rw [hv]; exact emb_fix c _) ?_
        rw [hv]
        exact comm_emb c Tj _ (fun k hk => (local_comm Tj g.val g.2 k hk).1)
          (fun k hk => (local_comm Tj g.val g.2 k hk).2) S (Finset.mem_insert_self _ _)
          (fun k hk => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
      show ‖rho (emb c g.val.val) w - w‖ ≤ B
      rw [← hv]
      exact hlocal S hScard h0 hK
    have hfi : Integrable f (γ j) := by
      obtain ⟨C, hC⟩ := (isCompact_range hfc).isBounded.exists_norm_le
      exact Integrable.of_bound hfc.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun g => hC _ (Set.mem_range_self g))
    refine (integral_mono_ae hfi (integrable_const B) hae).trans (le_of_eq ?_)
    simp
  set l : List (Measure (ConstGapCircuits.SU m)) :=
    ((List.finRange (m - 1)).filter (fun j => j.val % 2 = 0)).map γ ++
      ((List.finRange (m - 1)).filter (fun j => j.val % 2 = 1)).map γ with hl
  have hlmem : ∀ ν ∈ l, ∃ j, ν = γ j := by
    intro ν hν
    rcases List.mem_append.mp hν with h | h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact ⟨j, rfl⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact ⟨j, rfl⟩
  have hllen : l.length ≤ 2 * m := by
    rw [hl, List.length_append, List.length_map, List.length_map]
    have h1 := List.length_filter_le (fun j : Fin (m - 1) => decide (j.val % 2 = 0))
      (List.finRange (m - 1))
    have h2 := List.length_filter_le (fun j : Fin (m - 1) => decide (j.val % 2 = 1))
      (List.finRange (m - 1))
    rw [List.length_finRange] at h1 h2
    omega
  haveI : SecondCountableTopology (Matrix (R2 m) (R2 m) ℂ) :=
    inferInstanceAs (SecondCountableTopology (R2 m → R2 m → ℂ))
  haveI : SecondCountableTopology (ConstGapCircuits.SU m) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (Matrix.specialUnitaryGroup (R2 m) ℂ : Set (Matrix (R2 m) (R2 m) ℂ))
  have hword := word_bound f hfc hf1 (fun _ => norm_nonneg _) hfsub l (fun ν hν => by
    obtain ⟨j, rfl⟩ := hlmem ν hν
    exact hγp j) B (fun ν hν => by
    obtain ⟨j, rfl⟩ := hlmem ν hν
    exact hγB j)
  have hbruc : ConstGapCircuits.bruc m = ConstGapCircuits.measureProduct l := rfl
  rw [← hbruc] at hword
  haveI := hword.1
  have hP := poincare ρ (ConstGapCircuits.bruc m) (1 / 2 ^ 53) (by positivity) hgap (Φ w) W
  simp only [hint] at hP
  have h2δ : (2 : ℝ) / (1 / 2 ^ 53) = 2 ^ 54 := by norm_num
  rw [h2δ] at hP
  have hVbound : ‖rho (emb c V) w - w‖ ≤ 2 ^ 54 * (2 * m * B) := by
    refine hP.trans (mul_le_mul_of_nonneg_left (hword.2.trans ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hllen) hB0
  have htot : ‖rho U w - w‖ ≤ κ * ((m : ℝ) + 1) * B := by
    have e1 : rho U w - w =
        rho (emb c (z • 1)) (rho (emb c V) w - w) + (rho (emb c (z • 1)) w - w) := by
      rw [hsplit]
      simp only [rho_eq, T14W.R_mul, Mop_mul, Mop_sub]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rho _ (emb_unitary c _ (hscal z hzz))]
    refine (add_le_add hVbound hphase).trans ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have : (2 : ℝ) ^ 54 * (2 * m * B) + B = (2 ^ 55 * m + 1) * B := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hB0
    obtain ⟨μ5, hμ5⟩ : ∃ a : ℝ, a = 2 ^ 55 := ⟨_, rfl⟩
    have h1 : (1 : ℝ) ≤ μ5 := by
      rw [hμ5]
      exact one_le_pow₀ one_le_two
    have h2 : κ = 2 * μ5 := by
      rw [hκ, hμ5, ← pow_succ']
    rw [← hμ5, h2]
    nlinarith [mul_nonneg (le_trans zero_le_one h1) hm0]
  have hfin := pow_le_pow_left₀ (norm_nonneg _) htot 2
  refine le_trans hfin ?_
  have hNle : (N : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by
    have : N ≤ (m + 1) ^ 3 := by
      rw [h𝒮card]
      exact Nat.choose_le_pow _ _
    exact_mod_cast this
  have hND : 0 ≤ 4 * ((N : ℝ) * D) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hD0)
  rw [mul_pow, mul_pow, hB, Real.sq_sqrt hND]
  have hX : ((m : ℝ) + 1) ^ 5 ≤ (((m + 1 : ℕ) : ℝ) + t) ^ 5 := by
    rw [Nat.cast_add_one]
    exact pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) _
  have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hA0 : 0 ≤ κ ^ 2 * 4 := mul_nonneg (sq_nonneg _) (by norm_num)
  have h1 : κ ^ 2 * ((m : ℝ) + 1) ^ 2 * (4 * (N * D)) ≤ κ ^ 2 * 4 * ((m : ℝ) + 1) ^ 5 * D := by
    have e3 : κ ^ 2 * ((m : ℝ) + 1) ^ 2 * (4 * (N * D)) =
        (κ ^ 2 * 4) * (((m : ℝ) + 1) ^ 2 * N * D) := by ring
    have e4 : ((m : ℝ) + 1) ^ 5 = ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 3 := by rw [← pow_add]
    rw [e3, mul_assoc (κ ^ 2 * 4) (((m : ℝ) + 1) ^ 5)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hD0) hA0
    rw [e4]
    exact mul_le_mul_of_nonneg_left hNle (pow_nonneg hm1 _)
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hA0) hD0)

end QuantumHMMR.Dev.T14C
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexConjugate ENNReal

namespace QuantumHMMR.Dev.T14P2

open QuantumHMMR.Dev.T14W

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

variable {n t : ℕ}

/-- A spectral gap `≥ 1/poly(n,t)` for a walk by 3-local unitaries fixing `|+ⁿ⟩`. -/
theorem walk_gap :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ k : ℕ, ∀ n : ℕ, 64 ≤ n → ∀ t : ℕ, 1 ≤ t →
      ∃ μ : Measure (QMat n), IsProbabilityMeasure μ ∧
        (∀ᵐ G ∂μ, G ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
          act G (uniformState (Qubits n)) = uniformState (Qubits n) ∧
          ∃ S : Finset (Fin n), S.card ≤ 3 ∧
            (∀ x y : Qubits n, (∃ i, i ∉ S ∧ x i ≠ y i) → G x y = 0) ∧
            (∀ x y x' y' : Qubits n, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
              (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → G x y = G x' y')) ∧
        ∀ β : Measure (QMat n), IsProbabilityMeasure β →
          (∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
            act B (uniformState (Qubits n)) = uniformState (Qubits n)) →
          (∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
            act V (uniformState (Qubits n)) = uniformState (Qubits n) →
            Measure.map (fun B => V * B) β = β ∧ Measure.map (fun B => B * V) β = β) →
          ∀ v : (Fin t → Qubits n) × (Fin t → Qubits n) → ℂ,
            ∑ i, ‖∑ j, (balancedUnitaryMoment μ t i j - balancedUnitaryMoment β t i j) * v j‖ ^ 2
              ≤ (1 - 1 / (A * ((n : ℝ) + t) ^ k)) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  obtain ⟨A1, hA1, k1, hP⟩ := QuantumHMMR.Dev.T14C.controlled_poincare
  refine ⟨16 * A1, by linarith, k1 + 2, fun n hn t ht => ?_⟩
  obtain ⟨μ, hμp, hμG, hμP⟩ := hP n hn t ht
  haveI := hμp
  have hμu : Uni μ := hμG.mono fun _ h => h.1
  set Good : QMat n → Prop := fun G => G ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
    act G (uniformState (Qubits n)) = uniformState (Qubits n) ∧
    ∃ S : Finset (Fin n), S.card ≤ 3 ∧
      (∀ x y : Qubits n, (∃ i, i ∉ S ∧ x i ≠ y i) → G x y = 0) ∧
      (∀ x y x' y' : Qubits n, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
        (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → G x y = G x' y') with hGood
  have hGood1 : Good 1 := by
    refine ⟨one_mem _, QuantumHMMR.Dev.T14.act_one' _, ∅, by simp, ?_, ?_⟩
    · rintro x y ⟨i, _, hi⟩
      exact Matrix.one_apply_ne fun h => hi (congrFun h i)
    · intro x y x' y' _ h1 h2
      have e1 : x = y := funext fun i => h1 i (by simp)
      have e2 : x' = y' := funext fun i => h2 i (by simp)
      rw [e1, e2, Matrix.one_apply_eq, Matrix.one_apply_eq]
  set ν : Measure (QMat n) := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + μ) with hν
  have hνp : IsProbabilityMeasure ν := by
    constructor
    rw [hν, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, one_add_one_eq_two,
      smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have h1G : ∀ᵐ G ∂(Measure.dirac (1 : QMat n)), Good G := by
    have hsub : ∀ᵐ G ∂(Measure.dirac (1 : QMat n)), G = 1 := by
      exact (ae_dirac_iff (a := (1 : QMat n)) (measurableSet_singleton 1)).mpr rfl
    exact hsub.mono fun G h => h ▸ hGood1
  have hνG : ∀ᵐ G ∂ν, Good G := by
    rw [hν]
    exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨h1G, hμG⟩) _
  have hνu : Uni ν := hνG.mono fun _ h => h.1
  refine ⟨ν, hνp, hνG, ?_⟩
  intro β hβp hβs hβi v
  haveI := hβp
  haveI := hνp
  have hβu : Uni β := hβs.mono fun _ h => h.1
  set M : Matrix (Ix n t) (Ix n t) ℂ := balancedUnitaryMoment μ t with hM
  set N : Matrix (Ix n t) (Ix n t) ℂ := balancedUnitaryMoment ν t with hN
  set P : Matrix (Ix n t) (Ix n t) ℂ := balancedUnitaryMoment β t with hPdef
  have hNw : ∀ w : H n t, Mop N w = (2 : ℂ)⁻¹ • (w + Mop M w) := by
    intro w
    rw [hN, ← integral_rho ν hνu, hν, integral_smul_measure, integral_add_measure,
      integral_dirac' _ _ (continuous_rho w).stronglyMeasurable, integral_rho μ hμu]
    · have : rho (1 : QMat n) w = w := by rw [rho_eq, R_one, Mop_one]
      rw [this, ← hM]
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← Complex.coe_smul]
      push_cast
      rfl
    · exact integrable_rho _ (h1G.mono fun _ h => h.1) w
    · exact integrable_rho μ hμu w
  -- invariance of `P`
  have hshift : ∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
      act V (uniformState (Qubits n)) = uniformState (Qubits n) → ∀ x y : Ix n t,
      ∫ B, R (V * B) x y ∂β = P x y ∧ ∫ B, R (B * V) x y ∂β = P x y := by
    intro V hV hVp x y
    have hm1 : Measurable (fun B : QMat n => V * B) :=
      (continuous_const.matrix_mul continuous_id).measurable
    have hm2 : Measurable (fun B : QMat n => B * V) :=
      (continuous_id.matrix_mul continuous_const).measurable
    constructor
    · rw [hPdef, moment_eq]
      conv_rhs => rw [← (hβi V hV hVp).1]
      rw [integral_map hm1.aemeasurable (continuous_R x y).aestronglyMeasurable]
    · rw [hPdef, moment_eq]
      conv_rhs => rw [← (hβi V hV hVp).2]
      rw [integral_map hm2.aemeasurable (continuous_R x y).aestronglyMeasurable]
  have hleft : ∀ (ρ : Measure (QMat n)) [IsProbabilityMeasure ρ],
      (∀ᵐ V ∂ρ, V ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
        act V (uniformState (Qubits n)) = uniformState (Qubits n)) →
      (balancedUnitaryMoment ρ t : Matrix (Ix n t) (Ix n t) ℂ) * P = P := by
    intro ρ _ hρ
    have hρu : Uni ρ := hρ.mono fun _ h => h.1
    rw [hPdef, ← moment_conv ρ β hρu hβu]
    ext x y
    rw [moment_conv_iter ρ β hρu hβu]
    have : ∀ᵐ V ∂ρ, ∫ B, R (V * B) x y ∂β = P x y :=
      hρ.mono fun V h => (hshift V h.1 h.2 x y).1
    rw [integral_congr_ae this, integral_const]
    simp [hPdef]
  have hPN : P * N = P := by
    rw [hPdef, hN, ← moment_conv β ν hβu hνu]
    ext x y
    rw [moment_conv_iter β ν hβu hνu,
      integral_integral_swap (f := fun A B => R (A * B) x y) (prod_integrable β ν hβu hνu x y)]
    have : ∀ᵐ V ∂ν, ∫ B, R (B * V) x y ∂β = P x y :=
      hνG.mono fun V h => (hshift V h.1 h.2.1 x y).2
    rw [integral_congr_ae this, integral_const]
    simp [hPdef]
  have hNP : N * P = P := hleft ν (hνG.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hPP : P * P = P := hleft β hβs
  set X : ℝ := A1 * ((n : ℝ) + t) ^ k1 with hX
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hnt1 : (1 : ℝ) ≤ (n : ℝ) + t := by linarith
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + t) ^ k1 := one_le_pow₀ hnt1
    have := mul_le_mul hA1 h1 zero_le_one (by linarith)
    rwa [one_mul] at this
  set Q : ℝ := 4 * (n : ℝ) ^ 2 * X with hQ
  have hQ1 : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul h1 hX1 zero_le_one (by positivity)
    rwa [one_mul] at this
  set γ0 : ℝ := 1 / Q with hγ0
  have hγ00 : 0 ≤ γ0 := by positivity
  have hγ01 : γ0 ≤ 1 := by
    rw [hγ0, div_le_one (by linarith)]
    exact hQ1
  -- the gap on the vectors killed by `P`
  have hgap : ∀ w : H n t, Mop P w = 0 → ‖Mop N w‖ ≤ (1 - γ0 / 4) * ‖w‖ := by
    intro w hw
    set D := ∫ G, Del G w ∂μ with hD
    have hD0 : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
    have hDel : ∀ (U : QMat n) (u : H n t), Del U u = ∑ i, ‖(∑ j, qubitTensorPower t U i.1 j.1 *
        (starRingEnd ℂ) (qubitTensorPower t U i.2 j.2) * u j) - u i‖ ^ 2 := by
      intro U u
      unfold Del
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    have hgen : ∀ (c : Fin n) (U : QMat n), U ∈ Matrix.unitaryGroup (Qubits n) ℂ →
        QuantumHMMR.Dev.T14G.Ctl c U → ‖rho U w - w‖ ≤ Real.sqrt (X * D) := by
      intro c U hU hc
      apply Real.le_sqrt_of_sq_le
      have := hμP c U hU hc (WithLp.ofLp w)
      rw [← hDel U w] at this
      simp only [← hDel _ w] at this
      exact this
    have hall : ∀ᵐ U ∂β, Del U w ≤ Q * D := by
      refine hβs.mono fun U hU => ?_
      obtain ⟨l, hlen, hl, hprod⟩ :=
        QuantumHMMR.Dev.T14G.bounded_generation (by omega) U hU.1 hU.2
      have h1 := norm_rho_prod l (fun g hg => (hl g hg).1) w (Real.sqrt (X * D)) (fun g hg => by
        obtain ⟨hgu, c, hc⟩ := hl g hg
        exact hgen c g hgu hc)
      rw [← hprod] at h1
      have h2 : (l.length : ℝ) ≤ 2 * n := by
        have : l.length ≤ 2 * n := by omega
        exact_mod_cast this
      have h3 : ‖rho U w - w‖ ≤ 2 * n * Real.sqrt (X * D) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) hD0)] at h4
      refine h4.trans (le_of_eq ?_)
      rw [hQ]
      ring
    have hβint : ∫ U, Del U w ∂β = 2 * ‖w‖ ^ 2 := by
      rw [integral_Del β hβu w, ← hPdef, hw]
      simp
    have h5 : 2 * ‖w‖ ^ 2 ≤ Q * D := by
      rw [← hβint]
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (integrable_const (Q * D)) hall).trans (le_of_eq ?_)
      simp
    have h6 : D = 2 * ‖w‖ ^ 2 - 2 * (inner ℂ w (Mop M w)).re := integral_Del μ hμu w
    have h7 : (inner ℂ w (Mop M w)).re ≤ (1 - γ0) * ‖w‖ ^ 2 := by
      have h8 : γ0 * (2 * ‖w‖ ^ 2) ≤ D := by
        rw [hγ0, one_div, inv_mul_le_iff₀ (by linarith)]
        exact h5
      linarith
    have h9 := Mop_moment_le μ hμu w
    rw [← hM] at h9
    have h10 : ‖Mop N w‖ ^ 2 ≤ (1 - γ0 / 2) * ‖w‖ ^ 2 := by
      rw [hNw, norm_smul, mul_pow, @norm_add_sq ℂ]
      have h11 : ‖Mop M w‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h9 2
      have h12 : ‖(2 : ℂ)⁻¹‖ ^ 2 = 1 / 4 := by norm_num
      rw [h12]
      simp only [RCLike.re_to_complex]
      linarith
    have h13 : (1 - γ0 / 2) * ‖w‖ ^ 2 ≤ ((1 - γ0 / 4) * ‖w‖) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [sq_nonneg γ0]
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (by linarith) (norm_nonneg _)) (h10.trans h13)
  -- `P` is a contraction idempotent, hence an orthogonal projection
  set u : H n t := WithLp.toLp 2 v with hu
  set p := Mop P u with hp
  set z := u - p with hz
  have hPp : Mop P p = p := by rw [hp, ← Mop_mul, hPP]
  have hPz : Mop P z = 0 := by rw [hz, Mop_sub, hPp, ← hp, sub_self]
  have hzp : inner ℂ z p = 0 := by
    have key : ∀ c : ℂ, 0 ≤ ‖z‖ ^ 2 + 2 * (inner ℂ z (c • p)).re := by
      intro c
      have h1 := Mop_moment_le β hβu (z + c • p)
      rw [← hPdef, Mop_add, Mop_smul, hPz, hPp, zero_add] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [@norm_add_sq ℂ] at h2
      simp only [RCLike.re_to_complex] at h2
      linarith
    by_contra hne
    set a := inner ℂ z p with ha
    have ha0 : 0 < ‖a‖ ^ 2 := by
      have := norm_pos_iff.mpr hne
      positivity
    set s : ℝ := (‖z‖ ^ 2 + 1) / (2 * ‖a‖ ^ 2) with hs
    have h3 := key (-(s : ℂ) * conj a)
    rw [inner_smul_right, ← ha, mul_assoc, Complex.conj_mul'] at h3
    have h4 : (-(s : ℂ) * (‖a‖ : ℂ) ^ 2).re = -(s * ‖a‖ ^ 2) := by
      rw [neg_mul, Complex.neg_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h4] at h3
    have h5 : s * ‖a‖ ^ 2 = (‖z‖ ^ 2 + 1) / 2 := by
      rw [hs]
      field_simp
    rw [h5] at h3
    linarith
  have hzu : ‖z‖ ≤ ‖u‖ := by
    have h1 : u = z + p := by rw [hz, sub_add_cancel]
    have h2 : ‖u‖ ^ 2 = ‖z‖ ^ 2 + ‖p‖ ^ 2 := by
      rw [h1, @norm_add_sq ℂ, hzp]
      simp
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [h2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hdiff : Mop N u - Mop P u = Mop N z := by
    rw [hz, Mop_sub, hp, ← Mop_mul N P, hNP]
  have hfinal : ‖Mop N u - Mop P u‖ ≤ (1 - 1 / (16 * A1 * ((n : ℝ) + t) ^ (k1 + 2))) * ‖u‖ := by
    have hle : 1 / (16 * A1 * ((n : ℝ) + t) ^ (k1 + 2)) ≤ γ0 / 4 := by
      rw [hγ0, div_div]
      apply one_div_le_one_div_of_le (by linarith)
      have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + t) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have h2 : Q * 4 = 16 * (n : ℝ) ^ 2 * X := by rw [hQ]; ring
      have h3 : 16 * A1 * ((n : ℝ) + t) ^ (k1 + 2) = 16 * ((n : ℝ) + t) ^ 2 * X := by
        rw [hX, pow_add]; ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [hdiff]
    refine (hgap z hPz).trans ?_
    exact mul_le_mul (by linarith) hzu (norm_nonneg _) (by linarith)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hfinal 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
  have : (Mop N u - Mop P u) i = ∑ j, (N i j - P i j) * v j := by
    show (∑ j, N i j * v j) - (∑ j, P i j * v j) = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]

end QuantumHMMR.Dev.T14P2
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexConjugate Pointwise

namespace QuantumHMMR.Dev.T14W

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

variable {n t : ℕ}

/-- A polynomially long random walk by 3-local unitaries fixing `|+ⁿ⟩` has the moments of the Haar
law of the stabilizer of `|+ⁿ⟩`. -/
theorem walk :
    ∃ A : ℝ, ∃ k : ℕ, ∀ n : ℕ, 64 ≤ n → ∀ t : ℕ, 1 ≤ t → ∀ s : ℕ, 1 ≤ s →
      ∀ β : Measure (QMat n), IsProbabilityMeasure β →
      (∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
        act B (uniformState (Qubits n)) = uniformState (Qubits n)) →
      (∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
        act V (uniformState (Qubits n)) = uniformState (Qubits n) →
        Measure.map (fun B => V * B) β = β ∧ Measure.map (fun B => B * V) β = β) →
      ∃ β' : Measure (QMat n), IsProbabilityMeasure β' ∧
        (∀ᵐ B ∂β', ∃ l : List (QMat n), (l.length : ℝ) ≤ A * ((n : ℝ) + t + s) ^ k ∧
          (∀ G ∈ l, G ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
            act G (uniformState (Qubits n)) = uniformState (Qubits n) ∧
            ∃ S : Finset (Fin n), S.card ≤ 3 ∧
              (∀ x y : Qubits n, (∃ i, i ∉ S ∧ x i ≠ y i) → G x y = 0) ∧
              (∀ x y x' y' : Qubits n, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
                (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → G x y = G x' y')) ∧
          B = l.prod) ∧
        ∀ i j, ‖balancedUnitaryMoment β' t i j - balancedUnitaryMoment β t i j‖
          ≤ Real.exp (-(s : ℝ)) := by
  obtain ⟨A, hA, k, hgap⟩ := QuantumHMMR.Dev.T14P2.walk_gap
  refine ⟨A + 1, k + 1, fun n hn t ht s hs β hβp hβs hβi => ?_⟩
  obtain ⟨μ, hμp, hμG, hμgap⟩ := hgap n hn t ht
  haveI := hμp
  haveI := hβp
  set G : Set (QMat n) := {G | G ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
    act G (uniformState (Qubits n)) = uniformState (Qubits n) ∧
    ∃ S : Finset (Fin n), S.card ≤ 3 ∧
      (∀ x y : Qubits n, (∃ i, i ∉ S ∧ x i ≠ y i) → G x y = 0) ∧
      (∀ x y x' y' : Qubits n, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
        (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → G x y = G x' y')} with hGdef
  have hent : ∀ x y : Qubits n, Continuous (fun U : QMat n => U x y) := fun x y =>
    (continuous_apply y).comp (continuous_apply x)
  have hGcompact : IsCompact G := by
    have h1 : IsClosed {U : QMat n | act U (uniformState (Qubits n)) = uniformState (Qubits n)} :=
      isClosed_eq (QuantumHMMR.Dev.T14.continuous_act _) continuous_const
    have h2 : IsClosed {U : QMat n | ∃ S : Finset (Fin n), S.card ≤ 3 ∧
        (∀ x y : Qubits n, (∃ i, i ∉ S ∧ x i ≠ y i) → U x y = 0) ∧
        (∀ x y x' y' : Qubits n, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
          (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → U x y = U x' y')} := by
      have e : {U : QMat n | ∃ S : Finset (Fin n), S.card ≤ 3 ∧
          (∀ x y : Qubits n, (∃ i, i ∉ S ∧ x i ≠ y i) → U x y = 0) ∧
          (∀ x y x' y' : Qubits n, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
            (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → U x y = U x' y')} =
          ⋃ S ∈ {S : Finset (Fin n) | S.card ≤ 3},
            ({U : QMat n | ∀ x y : Qubits n, (∃ i, i ∉ S ∧ x i ≠ y i) → U x y = 0} ∩
             {U : QMat n | ∀ x y x' y' : Qubits n, (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
              (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → U x y = U x' y'}) := by
        ext U
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      rw [e]
      refine (Set.toFinite _).isClosed_biUnion fun S _ => IsClosed.inter ?_ ?_
      · simp only [Set.setOf_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
          isClosed_eq (hent x y) continuous_const
      · simp only [Set.setOf_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun x' =>
          isClosed_iInter fun y' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
            isClosed_iInter fun _ => isClosed_eq (hent x y) (hent x' y')
    exact (QuantumHMMR.Dev.T14.unitary_isCompact n).inter_right (h1.inter h2)
  have hμu : Uni μ := hμG.mono fun _ h => h.1
  have hβu : Uni β := hβs.mono fun _ h => h.1
  -- words of length `m`
  set T : ℕ → Set (QMat n) := fun m => Nat.rec ({1} : Set (QMat n))
    (fun _ S => Set.image2 (· * ·) G S) m with hT
  have hTc : ∀ m, IsCompact (T m) := by
    intro m
    induction m with
    | zero => exact isCompact_singleton
    | succ m ih =>
        show IsCompact (Set.image2 (· * ·) G (T m))
        rw [← Set.image_prod]
        exact (hGcompact.prod ih).image (Continuous.matrix_mul continuous_fst continuous_snd)
  have hTl : ∀ m, ∀ B ∈ T m, ∃ l : List (QMat n), l.length = m ∧ (∀ H ∈ l, H ∈ G) ∧ B = l.prod := by
    intro m
    induction m with
    | zero =>
        intro B hB
        exact ⟨[], rfl, by simp, by simpa [hT] using hB⟩
    | succ m ih =>
        intro B hB
        obtain ⟨a, ha, b, hb, rfl⟩ := hB
        obtain ⟨l, h1, h2, h3⟩ := ih b hb
        refine ⟨a :: l, by simp [h1], fun H hH => ?_, by rw [List.prod_cons, ← h3]⟩
        rcases List.mem_cons.mp hH with h | h
        · rw [h]; exact ha
        · exact h2 H h
  set walkLaw : ℕ → Measure (QMat n) := fun m => Nat.rec (Measure.dirac (1 : QMat n))
    (fun _ ν => conv μ ν) m with hW
  have hWsucc : ∀ m, walkLaw (m + 1) = conv μ (walkLaw m) := fun _ => rfl
  have hWall : ∀ m, IsProbabilityMeasure (walkLaw m) ∧ (∀ᵐ B ∂walkLaw m, B ∈ T m) ∧
      Uni (walkLaw m) ∧ (balancedUnitaryMoment (walkLaw m) t : Matrix (Ix n t) (Ix n t) ℂ) =
        (balancedUnitaryMoment μ t : Matrix (Ix n t) (Ix n t) ℂ) ^ m := by
    have hTu : ∀ m, ∀ B ∈ T m, B ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
      intro m B hB
      obtain ⟨l, _, h2, h3⟩ := hTl m B hB
      rw [h3]
      exact list_prod_mem fun H hH => (h2 H hH).1
    intro m
    induction m with
    | zero =>
        have h0 : walkLaw 0 = Measure.dirac 1 := rfl
        have h1 : ∀ᵐ B ∂walkLaw 0, B ∈ T 0 := by
          rw [h0]
          exact (ae_dirac_iff (a := (1 : QMat n)) (hTc 0).measurableSet).mpr rfl
        refine ⟨h0 ▸ Measure.dirac.isProbabilityMeasure, h1, h1.mono (hTu 0), ?_⟩
        ext x y
        rw [moment_eq, h0, integral_dirac' _ _ (continuous_R x y).stronglyMeasurable, R_one,
          pow_zero]
    | succ m ih =>
        obtain ⟨hp, hTm, hu, hm⟩ := ih
        haveI := hp
        have hp' : IsProbabilityMeasure (walkLaw (m + 1)) := conv_prob μ (walkLaw m)
        have h1 : ∀ᵐ B ∂walkLaw (m + 1), B ∈ T (m + 1) := by
          rw [hWsucc]
          unfold conv
          refine (ae_map_iff meas_mul2.aemeasurable (hTc (m + 1)).measurableSet).mpr ?_
          have h2 : ∀ᵐ p ∂μ.prod (walkLaw m), p.1 ∈ G :=
            Measure.quasiMeasurePreserving_fst.ae (p := fun x => x ∈ G) hμG
          have h3 : ∀ᵐ p ∂μ.prod (walkLaw m), p.2 ∈ T m :=
            Measure.quasiMeasurePreserving_snd.ae (p := fun x => x ∈ T m) hTm
          filter_upwards [h2, h3] with p hp1 hp2
          exact Set.mem_image2_of_mem hp1 hp2
        refine ⟨hp', h1, h1.mono (hTu (m + 1)), ?_⟩
        rw [hWsucc, moment_conv μ (walkLaw m) hμu hu, hm, pow_succ']
  -- idempotence and absorption
  set M : Matrix (Ix n t) (Ix n t) ℂ := balancedUnitaryMoment μ t with hM
  set P : Matrix (Ix n t) (Ix n t) ℂ := balancedUnitaryMoment β t with hP
  have hshift : ∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
      act V (uniformState (Qubits n)) = uniformState (Qubits n) → ∀ x y : Ix n t,
      ∫ B, R (V * B) x y ∂β = P x y ∧ ∫ B, R (B * V) x y ∂β = P x y := by
    intro V hV hVp x y
    have hm1 : Measurable (fun B : QMat n => V * B) :=
      (continuous_const.matrix_mul continuous_id).measurable
    have hm2 : Measurable (fun B : QMat n => B * V) :=
      (continuous_id.matrix_mul continuous_const).measurable
    constructor
    · rw [hP, moment_eq]
      conv_rhs => rw [← (hβi V hV hVp).1]
      rw [integral_map hm1.aemeasurable (continuous_R x y).aestronglyMeasurable]
    · rw [hP, moment_eq]
      conv_rhs => rw [← (hβi V hV hVp).2]
      rw [integral_map hm2.aemeasurable (continuous_R x y).aestronglyMeasurable]
  have hleft : ∀ (ν : Measure (QMat n)) [IsProbabilityMeasure ν],
      (∀ᵐ V ∂ν, V ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
        act V (uniformState (Qubits n)) = uniformState (Qubits n)) →
      (balancedUnitaryMoment ν t : Matrix (Ix n t) (Ix n t) ℂ) * P = P := by
    intro ν _ hν
    have hνu : Uni ν := hν.mono fun _ h => h.1
    rw [hP, ← moment_conv ν β hνu hβu]
    ext x y
    rw [moment_conv_iter ν β hνu hβu]
    have : ∀ᵐ V ∂ν, ∫ B, R (V * B) x y ∂β = P x y :=
      hν.mono fun V h => (hshift V h.1 h.2 x y).1
    rw [integral_congr_ae this, integral_const]
    simp [hP]
  have hPM : P * M = P := by
    rw [hP, hM, ← moment_conv β μ hβu hμu]
    ext x y
    rw [moment_conv_iter β μ hβu hμu,
      integral_integral_swap (f := fun A B => R (A * B) x y) (prod_integrable β μ hβu hμu x y)]
    have : ∀ᵐ V ∂μ, ∫ B, R (B * V) x y ∂β = P x y :=
      hμG.mono fun V h => (hshift V h.1 h.2.1 x y).2
    rw [integral_congr_ae this, integral_const]
    simp [hP]
  have hMP : M * P = P := hleft μ (hμG.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hPP : P * P = P := hleft β hβs
  have hPMm : ∀ m, P * M ^ m = P := by
    intro m
    induction m with
    | zero => rw [pow_zero, mul_one]
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, hPM]
  have hpow : ∀ m, (M - P) ^ (m + 1) = M ^ (m + 1) - P := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ' (M - P), ih, sub_mul, mul_sub, mul_sub, ← pow_succ' M, hMP, hPMm, hPP]
        abel
  -- the length of the walk
  set X : ℝ := A * ((n : ℝ) + t) ^ k with hX
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hnt1 : (1 : ℝ) ≤ (n : ℝ) + t := by linarith
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + t) ^ k := one_le_pow₀ hnt1
    have := mul_le_mul hA h1 zero_le_one (by linarith)
    rwa [one_mul] at this
  have hX0 : 0 < X := by linarith
  set m : ℕ := ⌈X⌉₊ * s with hm
  have hm1 : 1 ≤ m := Nat.mul_pos (Nat.ceil_pos.mpr hX0) hs
  obtain ⟨hp, hTm, _, hmom⟩ := hWall m
  refine ⟨walkLaw m, hp, ?_, ?_⟩
  · refine hTm.mono fun B hB => ?_
    obtain ⟨l, h1, h2, h3⟩ := hTl m B hB
    refine ⟨l, ?_, fun H hH => h2 H hH, h3⟩
    rw [h1, hm]
    push_cast
    have h4 : (⌈X⌉₊ : ℝ) ≤ (A + 1) * ((n : ℝ) + t + s) ^ k := by
      have h5 := (Nat.ceil_lt_add_one hX0.le).le
      have h6 : ((n : ℝ) + t) ^ k ≤ ((n : ℝ) + t + s) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have h7 : (1 : ℝ) ≤ ((n : ℝ) + t + s) ^ k := one_le_pow₀ (by linarith)
      have h8 : X ≤ A * ((n : ℝ) + t + s) ^ k := mul_le_mul_of_nonneg_left h6 (by linarith)
      linarith
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul h4 (by linarith) (by positivity)
      (mul_nonneg (by linarith) (by positivity))
  · intro i j
    set γ : ℝ := 1 / X with hγ
    have hγ0 : 0 ≤ 1 - γ := by
      have : γ ≤ 1 := by
        rw [hγ, div_le_one hX0]
        exact hX1
      linarith
    have hcontr : ∀ (r : ℕ) (v : Ix n t → ℂ),
        ∑ a, ‖(((M - P) ^ r) *ᵥ v) a‖ ^ 2 ≤ ((1 - γ) ^ 2) ^ r * ∑ a, ‖v a‖ ^ 2 := by
      intro r
      induction r with
      | zero => intro v; simp
      | succ r ih =>
          intro v
          rw [pow_succ' (M - P), ← Matrix.mulVec_mulVec]
          refine (hμgap β hβp hβs hβi (((M - P) ^ r) *ᵥ v)).trans ?_
          rw [pow_succ' ((1 - γ) ^ 2), mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih v) (sq_nonneg _)
    have h1 := hcontr m (Pi.single j 1)
    have h2 : ∑ a, ‖(Pi.single j 1 : Ix n t → ℂ) a‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    rw [h2, mul_one] at h1
    have h3 : ‖((M - P) ^ m) i j‖ ^ 2 ≤ ((1 - γ) ^ m) ^ 2 := by
      have e : ((1 - γ) ^ m) ^ 2 = ((1 - γ) ^ 2) ^ m := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [e]
      refine le_trans ?_ h1
      have h4 : ∀ a, (((M - P) ^ m) *ᵥ (Pi.single j 1 : Ix n t → ℂ)) a = ((M - P) ^ m) a j := by
        intro a
        rw [Matrix.mulVec_single_one]
        rfl
      simp only [h4]
      exact Finset.single_le_sum (f := fun a => ‖((M - P) ^ m) a j‖ ^ 2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ i)
    have h5 : ‖((M - P) ^ m) i j‖ ≤ (1 - γ) ^ m :=
      le_of_pow_le_pow_left₀ two_ne_zero (pow_nonneg hγ0 _) h3
    have h6 : balancedUnitaryMoment (walkLaw m) t i j - balancedUnitaryMoment β t i j =
        ((M - P) ^ m) i j := by
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e : (M - P) ^ m = M ^ m - P := by rw [hm', hpow]
      rw [e, Matrix.sub_apply, ← hmom]
    rw [h6]
    refine h5.trans ?_
    have h7 : 1 - γ ≤ Real.exp (-γ) := by
      have := Real.add_one_le_exp (-γ)
      linarith
    refine (pow_le_pow_left₀ hγ0 h7 m).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h8 : (s : ℝ) ≤ (m : ℝ) * γ := by
      rw [hγ, mul_one_div, le_div_iff₀ hX0, hm]
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil X) (by positivity)
    rw [mul_neg]
    linarith

end QuantumHMMR.Dev.T14W
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory Polynomial
open scoped Matrix ENNReal ComplexConjugate ComplexOrder

namespace QuantumHMMR.Dev.T14S

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

open QuantumHMMR.Dev.T14 QuantumHMMR.Dev.T14D QuantumHMMR.Dev.L41

variable {n t : ℕ}

/-! ### The modulus is irreducible -/

lemma order_two (k : ℕ) : orderOf (2 : ZMod (3 ^ (k + 1))) = 2 * 3 ^ k := by
  have h4 : orderOf ((2 : ZMod (3 ^ (k + 1))) ^ 2) = 3 ^ k := by
    have h := ZMod.orderOf_one_add_mul_prime (p := 3) Nat.prime_three (by norm_num) 1
      (by norm_num) k
    have e : ((1 : ZMod (3 ^ (k + 1))) + (3 : ℕ) * (1 : ℤ)) = 2 ^ 2 := by
      push_cast
      norm_num
    rwa [e] at h
  have heven : 2 ∣ orderOf (2 : ZMod (3 ^ (k + 1))) := by
    have h3 : (3 : ℕ) ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
    have hm := orderOf_map_dvd (ZMod.castHom h3 (ZMod 3)).toMonoidHom (2 : ZMod (3 ^ (k + 1)))
    have e : (ZMod.castHom h3 (ZMod 3)).toMonoidHom (2 : ZMod (3 ^ (k + 1))) = (2 : ZMod 3) := by
      show (ZMod.castHom h3 (ZMod 3)) 2 = 2
      exact map_ofNat _ 2
    rw [e] at hm
    have : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    rwa [this] at hm
  rw [orderOf_pow' _ (by norm_num), Nat.gcd_eq_right heven] at h4
  omega

lemma T_irreducible (k : ℕ) :
    Irreducible (X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1 : (ZMod 2)[X]) := by
  have hcyc : cyclotomic (3 ^ (k + 1)) (ZMod 2) = X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1 := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [pow_zero, pow_one, ← pow_mul, mul_comm (3 ^ k) 2]
    ring
  have hodd : ¬ 2 ∣ 3 ^ (k + 1) := by
    intro h
    have := Nat.prime_two.dvd_of_dvd_pow h
    omega
  rw [← hcyc]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) hodd dvd_rfl ?_
  rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ Nat.prime_three, ← orderOf_units,
    ZMod.coe_unitOfCoprime]
  rw [show ((2 : ℕ) : ZMod (3 ^ (k + 1))) = 2 from Nat.cast_ofNat, order_two]
  ring

/-! ### The sign family -/

abbrev mdim (n : ℕ) := 2 * 3 ^ Nat.clog 3 n

noncomputable def Tn (n : ℕ) : (ZMod 2)[X] := X ^ mdim n + X ^ (3 ^ Nat.clog 3 n) + 1

abbrev Seed (n t : ℕ) := Fin (2 * t) → Fin (mdim n) → Bool

noncomputable def lbl (x : Qubits n) : (ZMod 2)[X] :=
  ∑ i : Fin n, if x i then X ^ (i : ℕ) else 0

noncomputable def Aco (a : Seed n t) (j : Fin (2 * t)) : (ZMod 2)[X] :=
  ∑ i : Fin (mdim n), if a j i then X ^ (i : ℕ) else 0

noncomputable def sig (a : Seed n t) (x : Qubits n) : ZMod 2 :=
  ((∑ j : Fin (2 * t), Aco a j * lbl x ^ (j : ℕ)) %ₘ Tn n).coeff 0

noncomputable def sgn (a : Seed n t) (x : Qubits n) : ℂ := (-1) ^ (sig a x).val

def sg (z : ZMod 2) : ℂ := (-1) ^ z.val

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  unfold sg
  rw [← pow_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two]

lemma sg_one : sg 1 = -1 := by
  unfold sg
  rw [ZMod.val_one]
  simp

lemma sg_zero : sg 0 = 1 := by
  simp [sg]

lemma sgn_eq (a : Seed n t) (x : Qubits n) : sgn a x = sg (sig a x) := rfl

lemma sgn_real (a : Seed n t) (x : Qubits n) : conj (sgn a x) = sgn a x := by
  simp [sgn]

lemma sgn_norm (a : Seed n t) (x : Qubits n) : ‖sgn a x‖ = 1 := by
  simp [sgn]

lemma sgn_sq (a : Seed n t) (x : Qubits n) : sgn a x * sgn a x = 1 := by
  unfold sgn
  rw [← mul_pow]
  simp

lemma n_le_mdim (n : ℕ) : n ≤ mdim n := by
  have := Nat.le_pow_clog (b := 3) (by norm_num) n
  unfold mdim
  omega

lemma Tn_monic (n : ℕ) : (Tn n).Monic := by
  have h1 : 0 < 3 ^ Nat.clog 3 n := pow_pos (by norm_num) _
  unfold Tn mdim
  rw [add_assoc]
  apply monic_X_pow_add
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [degree_X_pow]
    exact_mod_cast (by omega : 3 ^ Nat.clog 3 n < 2 * 3 ^ Nat.clog 3 n)
  · rw [degree_one]
    exact_mod_cast (by omega : 0 < 2 * 3 ^ Nat.clog 3 n)

lemma Tn_degree (n : ℕ) : (Tn n).degree = (mdim n : WithBot ℕ) := by
  have h1 : 0 < 3 ^ Nat.clog 3 n := pow_pos (by norm_num) _
  have hlow : (X ^ (3 ^ Nat.clog 3 n) + 1 : (ZMod 2)[X]).degree < (mdim n : WithBot ℕ) := by
    unfold mdim
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_X_pow]
      exact_mod_cast (by omega : 3 ^ Nat.clog 3 n < 2 * 3 ^ Nat.clog 3 n)
    · rw [degree_one]
      exact_mod_cast (by omega : 0 < 2 * 3 ^ Nat.clog 3 n)
  unfold Tn
  rw [add_assoc, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

lemma bits_degree {k : ℕ} (v : Fin k → Bool) :
    (∑ i : Fin k, if v i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0).degree < (k : WithBot ℕ) := by
  have : (∑ i : Fin k, if v i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) =
      ∑ i : Fin k, C (if v i then 1 else 0 : ZMod 2) * X ^ (i : ℕ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [this]
  exact degree_sum_fin_lt _

lemma bits_coeff {k : ℕ} (v : Fin k → Bool) (i : Fin k) :
    (∑ i : Fin k, if v i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0).coeff i =
      if v i then 1 else 0 := by
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · split_ifs <;> simp
  · intro b _ hb
    split_ifs
    · rw [coeff_X_pow, if_neg]
      exact fun h => hb (Fin.ext h.symm)
    · simp
  · simp

lemma lbl_inj : Function.Injective (lbl (n := n)) := by
  intro x y h
  funext i
  have h1 := congrArg (fun p : (ZMod 2)[X] => p.coeff i) h
  simp only [lbl, bits_coeff] at h1
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at h1 ⊢

lemma lbl_degree (x : Qubits n) : (lbl x).degree < (mdim n : WithBot ℕ) :=
  (bits_degree x).trans_le (by exact_mod_cast n_le_mdim n)

lemma mk_lbl_inj : Function.Injective (fun x : Qubits n => AdjoinRoot.mk (Tn n) (lbl x)) := by
  intro x y h
  apply lbl_inj
  have h1 : Tn n ∣ lbl x - lbl y := AdjoinRoot.mk_eq_mk.mp h
  have h2 : (lbl x - lbl y).degree < (Tn n).degree := by
    rw [Tn_degree]
    exact (degree_sub_le _ _).trans_lt (max_lt (lbl_degree x) (lbl_degree y))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt h1 h2)

def sxor (a b : Seed n t) : Seed n t := fun j i => xor (a j i) (b j i)

lemma sxor_sxor (a b : Seed n t) : sxor (sxor a b) b = a := by
  funext j i
  simp [sxor]

lemma Aco_xor (a b : Seed n t) (j : Fin (2 * t)) : Aco (sxor a b) j = Aco a j + Aco b j := by
  unfold Aco sxor
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (X : (ZMod 2)[X]) ^ (i : ℕ) + X ^ (i : ℕ) = 0 := CharTwo.add_self_eq_zero _
  cases a j i <;> cases b j i <;> simp [h2]

lemma sig_xor (a b : Seed n t) (x : Qubits n) : sig (sxor a b) x = sig a x + sig b x := by
  unfold sig
  have l : ∀ P : (ZMod 2)[X], P %ₘ Tn n = modByMonicHom (Tn n) P := fun P => rfl
  rw [← coeff_add, l, l, l, ← map_add, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [Aco_xor, add_mul]

/-- Interpolation: a seed vanishing on `S ∖ {v₀}` and taking the value `1` at `v₀`. -/
lemma exists_seed (S : Finset (Qubits n)) (v0 : Qubits n) (hv : v0 ∈ S) (hS : S.card ≤ 2 * t) :
    ∃ b : Seed n t, ∀ y ∈ S, sig b y = if y = v0 then 1 else 0 := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Irreducible (Tn n)) := ⟨T_irreducible _⟩
  set u : Qubits n → AdjoinRoot (Tn n) := fun x => AdjoinRoot.mk (Tn n) (lbl x) with hu
  set R : (AdjoinRoot (Tn n))[X] := ∏ y ∈ S.erase v0, (X - C (u y)) with hR
  have hR0 : R.eval (u v0) ≠ 0 := by
    rw [hR, eval_prod, Finset.prod_ne_zero_iff]
    intro y hy
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro h
    exact (Finset.mem_erase.mp hy).1 (mk_lbl_inj h).symm
  set P : (AdjoinRoot (Tn n))[X] := C (R.eval (u v0))⁻¹ * R with hP
  have hPdeg : P.natDegree < 2 * t := by
    have h1 : P.natDegree ≤ (S.erase v0).card := by
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [hR, natDegree_finsetProd_X_sub_C_eq_card]
    rw [Finset.card_erase_of_mem hv] at h1
    have : 0 < S.card := Finset.card_pos.mpr ⟨v0, hv⟩
    omega
  set Bp : Fin (2 * t) → (ZMod 2)[X] := fun j =>
    AdjoinRoot.modByMonicHom (Tn_monic n) (P.coeff j) with hBp
  have hBdeg : ∀ j, (Bp j).degree < (mdim n : WithBot ℕ) := by
    intro j
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (P.coeff j)
    simp only [hBp, ← hq, AdjoinRoot.modByMonicHom_mk]
    exact Tn_degree n ▸ degree_modByMonic_lt _ (Tn_monic n)
  have hBmk : ∀ j, AdjoinRoot.mk (Tn n) (Bp j) = P.coeff j := fun j =>
    AdjoinRoot.mk_leftInverse (Tn_monic n) _
  set b : Seed n t := fun j i => decide ((Bp j).coeff i = 1) with hb
  have hA : ∀ j, Aco b j = Bp j := by
    intro j
    have h1 : (Aco b j).degree < (mdim n : WithBot ℕ) := bits_degree _
    ext i
    by_cases hi : i < mdim n
    · have := bits_coeff (b j) ⟨i, hi⟩
      change (Aco b j).coeff i = _ at this
      rw [this]
      simp only [hb]
      have : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by
        intro z
        have h01 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by
          intro z h
          fin_cases z
          · rfl
          · exact absurd rfl h
        by_cases h : z = 1
        · simp [h]
        · simp [h01 z h]
      exact this _
    · have hi' : (mdim n : WithBot ℕ) ≤ (i : WithBot ℕ) := by exact_mod_cast not_lt.mp hi
      rw [coeff_eq_zero_of_degree_lt (h1.trans_le hi'),
        coeff_eq_zero_of_degree_lt ((hBdeg j).trans_le hi')]
  refine ⟨b, fun y hy => ?_⟩
  have hmk : AdjoinRoot.mk (Tn n) (∑ j : Fin (2 * t), Aco b j * lbl y ^ (j : ℕ)) =
      P.eval (u y) := by
    rw [map_sum, eval_eq_sum_range' hPdeg,
      ← Fin.sum_univ_eq_sum_range (fun j => P.coeff j * u y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hA, hBmk]
  have hval : P.eval (u y) = if y = v0 then 1 else 0 := by
    split_ifs with h
    · rw [hP, eval_mul, eval_C, h, inv_mul_cancel₀ hR0]
    · have h0 : R.eval (u y) = 0 := by
        rw [hR, eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hy⟩) ?_
        rw [eval_sub, eval_X, eval_C, sub_self]
      rw [hP, eval_mul, h0, mul_zero]
  have hmod : (∑ j : Fin (2 * t), Aco b j * lbl y ^ (j : ℕ)) %ₘ Tn n =
      if y = v0 then 1 else 0 := by
    have := congrArg (AdjoinRoot.modByMonicHom (Tn_monic n)) (hmk.trans hval)
    rw [AdjoinRoot.modByMonicHom_mk] at this
    rw [this]
    have h1 : (1 : (ZMod 2)[X]) %ₘ Tn n = 1 := by
      rw [modByMonic_eq_self_iff (Tn_monic n), degree_one, Tn_degree]
      have : 0 < mdim n := by
        have : 0 < 3 ^ Nat.clog 3 n := pow_pos (by norm_num) _
        unfold mdim; omega
      exact_mod_cast this
    split_ifs
    · rw [← map_one (AdjoinRoot.mk (Tn n)), AdjoinRoot.modByMonicHom_mk, h1]
    · rw [map_zero]
  unfold sig
  rw [hmod]
  split_ifs <;> simp

/-- `2t`-wise independence, in the form used by the design criterion. -/
lemma sign_average (x x' : Fin t → Qubits n) (hx : Function.Injective x) :
    (Fintype.card (Seed n t) : ℂ)⁻¹ * ∑ a : Seed n t, (∏ k, sgn a (x k)) * ∏ k, sgn a (x' k) =
      if ∃ σ : Equiv.Perm (Fin t), x' = x ∘ σ then 1 else 0 := by
  classical
  have hc : (Fintype.card (Seed n t) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := h
    have : ∀ a : Seed n t, (∏ k, sgn a (x k)) * ∏ k, sgn a (x' k) = 1 := by
      intro a
      have e : ∏ k, sgn a (x' k) = ∏ k, sgn a (x k) := by
        rw [hσ]
        exact Equiv.prod_comp σ (fun k => sgn a (x k))
      rw [e, ← Finset.prod_mul_distrib]
      simp [sgn_sq]
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc]
  · -- some label has odd total multiplicity
    have hodd : ∃ v0 : Qubits n, (v0 ∈ Finset.univ.image x ∨ v0 ∈ Finset.univ.image x') ∧
        Odd ((Finset.univ.filter fun k => x k = v0).card +
          (Finset.univ.filter fun k => x' k = v0).card) := by
      by_contra hcon
      push Not at hcon
      apply h
      have hsub : ∀ i, ∃ j, x' j = x i := by
        intro i
        have h1 := hcon (x i) (Or.inl (Finset.mem_image_of_mem x (Finset.mem_univ i)))
        have h2 : (Finset.univ.filter fun k => x k = x i) = {i} := by
          ext k
          simp [hx.eq_iff]
        rw [h2, Finset.card_singleton, Nat.not_odd_iff_even] at h1
        have h3 : (Finset.univ.filter fun k => x' k = x i).card ≠ 0 := by
          intro h0
          rw [h0] at h1
          simp at h1
        obtain ⟨j, hj⟩ := Finset.card_ne_zero.mp h3
        exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      choose f hf using hsub
      have hfi : Function.Injective f := by
        intro a b hab
        apply hx
        rw [← hf a, ← hf b, hab]
      let σ : Equiv.Perm (Fin t) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
      refine ⟨σ.symm, funext fun j => ?_⟩
      have := hf (σ.symm j)
      have e : f (σ.symm j) = j := σ.apply_symm_apply j
      rw [e] at this
      exact this
    obtain ⟨v0, hv0, hodd⟩ := hodd
    set S := Finset.univ.image x ∪ Finset.univ.image x' with hS
    have hScard : S.card ≤ 2 * t := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 := Finset.card_image_le (s := Finset.univ) (f := x)
      have h2 := Finset.card_image_le (s := Finset.univ) (f := x')
      simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
      omega
    obtain ⟨b, hb⟩ := exists_seed (t := t) S v0 (Finset.mem_union.mpr hv0) hScard
    set G : Seed n t → ℂ := fun a => (∏ k, sgn a (x k)) * ∏ k, sgn a (x' k) with hG
    have hflip : ∀ a, G (sxor a b) = -G a := by
      intro a
      have h1 : ∀ y ∈ S, sgn (sxor a b) y = sgn a y * if y = v0 then -1 else 1 := by
        intro y hy
        rw [sgn_eq, sgn_eq, sig_xor, sg_add, hb y hy]
        split_ifs
        · rw [sg_one]
        · rw [sg_zero]
      have h2 : ∀ z : Fin t → Qubits n, (∀ k, z k ∈ S) →
          ∏ k, sgn (sxor a b) (z k) =
            (∏ k, sgn a (z k)) * (-1) ^ (Finset.univ.filter fun k => z k = v0).card := by
        intro z hz
        rw [Finset.prod_congr rfl fun k _ => h1 (z k) (hz k), Finset.prod_mul_distrib,
          Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      simp only [hG]
      rw [h2 x (fun k => Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ k))),
        h2 x' (fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem x' (Finset.mem_univ k))),
        mul_mul_mul_comm, ← pow_add, hodd.neg_one_pow]
      ring
    have hsum : ∑ a, G a = -∑ a, G a := by
      rw [← Finset.sum_neg_distrib]
      let e : Seed n t ≃ Seed n t :=
        { toFun := fun a => sxor a b
          invFun := fun a => sxor a b
          left_inv := fun a => sxor_sxor a b
          right_inv := fun a => sxor_sxor a b }
      rw [← e.sum_comp G]
      exact Finset.sum_congr rfl fun a _ => hflip a
    have : ∑ a, G a = 0 := by
      have h2 : (2 : ℂ) * ∑ a, G a = 0 := by
        rw [two_mul]
        nth_rewrite 2 [hsum]
        exact add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    show _ * ∑ a, G a = 0
    rw [this, mul_zero]

/-! ### `t`-copy collision bound from the two-copy bound -/

lemma tensor_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (C : QMat n)
    (hC : C ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    (Matrix.of fun z a : κ → Qubits n => ∏ k, C (z k) (a k)) ∈
      Matrix.unitaryGroup (κ → Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a a'
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (k : κ) (y : Qubits n) => star (C y (a k)) * C y (a' k))]
  have h : ∀ k : κ, ∑ y, star (C y (a k)) * C y (a' k) =
      if a k = a' k then (1 : ℂ) else 0 := by
    intro k
    have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hC) (a k)) (a' k)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [Matrix.star_apply] using this
  rw [Finset.prod_congr rfl fun k _ => h k, Matrix.one_apply, Finset.prod_boole]
  simp [funext_iff]

lemma tensor_isometry {κ : Type*} [Fintype κ] [DecidableEq κ] (C : QMat n)
    (hC : C ∈ Matrix.unitaryGroup (Qubits n) ℂ) (v : (κ → Qubits n) → ℂ) :
    ∑ z : κ → Qubits n, ‖∑ a : κ → Qubits n, (∏ k, C (z k) (a k)) * v a‖ ^ 2 =
      ∑ a, ‖v a‖ ^ 2 :=
  nsq_unitary (tensor_unitary C hC) v

def split3 {α : Type*} (i j : Fin t) (hij : i ≠ j) :
    (Fin t → α) ≃ α × α × ({k : Fin t // k ≠ i ∧ k ≠ j} → α) where
  toFun z := (z i, z j, fun k => z k)
  invFun p k := if h : k = i then p.1 else if h' : k = j then p.2.1 else p.2.2 ⟨k, h, h'⟩
  left_inv z := by
    funext k
    dsimp only
    split_ifs with h h'
    · rw [h]
    · rw [h']
    · rfl
  right_inv p := by
    obtain ⟨a, b, r⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [Ne.symm hij]
    · funext k
      simp [k.2.1, k.2.2]

lemma prod_split3 (i j : Fin t) (hij : i ≠ j) (f : Fin t → ℂ) :
    ∏ k, f k = f i * f j * ∏ k : {k : Fin t // k ≠ i ∧ k ≠ j}, f k := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]
  congr 2
  exact Finset.prod_subtype _ (fun k => by simp [and_comm]) f

lemma pair_bound (ν : Measure (QMat n)) [IsProbabilityMeasure ν]
    (hu : ∀ᵐ U ∂ν, U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (c : ℝ)
    (h2 : ∀ w : Qubits n → Qubits n → ℂ,
      ∫ B, ∑ x : Qubits n, ‖∑ a, ∑ b, B x a * B x b * w a b‖ ^ 2 ∂ν ≤
        c * ∑ a, ∑ b, ‖w a b‖ ^ 2)
    (v : (Fin t → Qubits n) → ℂ) (i j : Fin t) (hij : i ≠ j) :
    ∫ C, ∑ z ∈ Finset.univ.filter (fun z : Fin t → Qubits n => z i = z j),
        ‖∑ a, mono C (z, a) * v a‖ ^ 2 ∂ν ≤ c * ∑ a, ‖v a‖ ^ 2 := by
  classical
  set e := split3 (α := Qubits n) i j hij with he
  set w : ({k : Fin t // k ≠ i ∧ k ≠ j} → Qubits n) → Qubits n → Qubits n → ℂ :=
    fun r a b => v (e.symm (a, b, r)) with hw
  have hsum3 : ∀ f : (Fin t → Qubits n) → ℝ, ∑ z, f z =
      ∑ a : Qubits n, ∑ b : Qubits n, ∑ r, f (e.symm (a, b, r)) := by
    intro f
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
  have hsum3c : ∀ f : (Fin t → Qubits n) → ℂ, ∑ z, f z =
      ∑ a : Qubits n, ∑ b : Qubits n, ∑ r, f (e.symm (a, b, r)) := by
    intro f
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
  have hei : ∀ a b r, e.symm (a, b, r) i = a := by
    intro a b r
    simp [he, split3]
  have hej : ∀ a b r, e.symm (a, b, r) j = b := by
    intro a b r
    simp [he, split3, Ne.symm hij]
  have her : ∀ a b r (k : {k : Fin t // k ≠ i ∧ k ≠ j}), e.symm (a, b, r) k = r k := by
    intro a b r k
    simp [he, split3, k.2.1, k.2.2]
  have hpt : ∀ C : QMat n, C ∈ Matrix.unitaryGroup (Qubits n) ℂ →
      ∑ z ∈ Finset.univ.filter (fun z : Fin t → Qubits n => z i = z j),
        ‖∑ a, mono C (z, a) * v a‖ ^ 2 =
      ∑ r, ∑ x : Qubits n, ‖∑ a, ∑ b, C x a * C x b * w r a b‖ ^ 2 := by
    intro C hC
    rw [Finset.sum_filter, hsum3]
    have h1 : ∀ x y : Qubits n, (∑ r, if e.symm (x, y, r) i = e.symm (x, y, r) j then
          ‖∑ a, mono C (e.symm (x, y, r), a) * v a‖ ^ 2 else 0) =
        if x = y then ∑ r, ‖∑ a, mono C (e.symm (x, y, r), a) * v a‖ ^ 2 else 0 := by
      intro x y
      simp only [hei, hej]
      split_ifs <;> simp
    simp only [h1]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm (s := Finset.univ (α := {k : Fin t // k ≠ i ∧ k ≠ j} → Qubits n))]
    refine Finset.sum_congr rfl fun x _ => ?_
    set h : ({k : Fin t // k ≠ i ∧ k ≠ j} → Qubits n) → ℂ :=
      fun r' => ∑ a, ∑ b, C x a * C x b * w r' a b with hh
    have h2' : ∀ r, ∑ a, mono C (e.symm (x, x, r), a) * v a =
        ∑ r', (∏ k, C (r k) (r' k)) * h r' := by
      intro r
      rw [hsum3c]
      have : ∀ a b r', mono C (e.symm (x, x, r), e.symm (a, b, r')) * v (e.symm (a, b, r')) =
          (∏ k, C (r k) (r' k)) * (C x a * C x b * w r' a b) := by
        intro a b r'
        have hm : mono C (e.symm (x, x, r), e.symm (a, b, r')) =
            C x a * C x b * ∏ k, C (r k) (r' k) := by
          unfold mono
          rw [prod_split3 i j hij]
          simp only [hei, hej, her]
        rw [hm]
        simp only [hw]
        ring
      simp only [this, hh, Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    simp only [h2']
    exact tensor_isometry C hC h
  have hint : ∀ r, Integrable (fun C : QMat n =>
      ∑ x : Qubits n, ‖∑ a, ∑ b, C x a * C x b * w r a b‖ ^ 2) ν := by
    intro r
    refine integ ν hu _ (continuous_finsetSum _ fun x _ => (Continuous.norm ?_).pow 2)
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact (((continuous_apply_apply x a).mul (continuous_apply_apply x b)).mul continuous_const)
  rw [integral_congr_ae (hu.mono fun C hC => hpt C hC), integral_finsetSum _ fun r _ => hint r]
  refine (Finset.sum_le_sum fun r _ => h2 (w r)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [hsum3 (fun z => ‖v z‖ ^ 2), Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  rfl

lemma coll_of_two_copy (ν : Measure (QMat n)) [IsProbabilityMeasure ν]
    (hu : ∀ᵐ U ∂ν, U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (h2 : ∀ w : Qubits n → Qubits n → ℂ,
      ∫ B, ∑ x : Qubits n, ‖∑ a, ∑ b, B x a * B x b * w a b‖ ^ 2 ∂ν ≤
        2 / 2 ^ n * ∑ a, ∑ b, ‖w a b‖ ^ 2) :
    Coll (t := t) ν ((t : ℝ) * ((t : ℝ) - 1) / 2 ^ n) := by
  classical
  intro v
  set V : ℝ := ∑ a, ‖v a‖ ^ 2 with hV
  set g : QMat n → (Fin t → Qubits n) → ℝ := fun C z => ‖∑ a, mono C (z, a) * v a‖ ^ 2 with hg
  have hgc : ∀ z, Continuous (fun C => g C z) := fun z =>
    (Continuous.norm (continuous_finsetSum _ fun a _ => (mono_cont _).mul continuous_const)).pow 2
  have hint : ∀ s : Finset (Fin t → Qubits n), Integrable (fun C => ∑ z ∈ s, g C z) ν := fun s =>
    integ ν hu _ (continuous_finsetSum _ fun z _ => hgc z)
  set off : Finset (Fin t × Fin t) := Finset.univ.offDiag with hoff
  have hpt : ∀ᵐ C ∂ν, V ≤ ∑ z ∈ Finset.univ.filter Function.Injective, g C z +
      (1 / 2) * ∑ p ∈ off, ∑ z ∈ Finset.univ.filter (fun z : Fin t → Qubits n => z p.1 = z p.2),
        g C z := by
    refine hu.mono fun C hC => ?_
    have htot : ∑ z, g C z = V := tensor_isometry C hC v
    rw [← htot, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : Fin t → Qubits n => Function.Injective z)]
    apply add_le_add le_rfl
    have hg0 : ∀ z, 0 ≤ g C z := fun z => sq_nonneg _
    have key : ∀ z : Fin t → Qubits n, (if Function.Injective z then 0 else g C z) ≤
        (1 / 2) * ∑ p ∈ off, if z p.1 = z p.2 then g C z else 0 := by
      intro z
      split_ifs with hz
      · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => ?_)
        split_ifs
        exacts [hg0 z, le_rfl]
      · obtain ⟨a, b, hab, hne⟩ : ∃ a b, z a = z b ∧ a ≠ b := by
          simpa [Function.Injective] using hz
        have hsub : ({(a, b), (b, a)} : Finset (Fin t × Fin t)) ⊆ off := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · simp [hoff, hne]
          · simp [hoff, Ne.symm hne]
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Fin t × Fin t =>
          if z p.1 = z p.2 then g C z else 0) hsub (fun p _ _ => by
            split_ifs
            exacts [hg0 z, le_rfl])
        rw [Finset.sum_pair (by simp [hne])] at h1
        simp only [if_pos hab, if_pos hab.symm] at h1
        linarith
    calc ∑ z ∈ Finset.univ.filter (fun z => ¬Function.Injective z), g C z
        = ∑ z, if Function.Injective z then 0 else g C z := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
      _ ≤ ∑ z, (1 / 2) * ∑ p ∈ off, if z p.1 = z p.2 then g C z else 0 :=
          Finset.sum_le_sum fun z _ => key z
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_filter]
  have hI := integral_mono_ae (integrable_const V) ((hint _).add
    ((integrable_finsetSum off fun p _ => hint _).const_mul (1 / 2))) hpt
  rw [integral_const, probReal_univ, one_smul,
    integral_add' (hint _) ((integrable_finsetSum off fun p _ => hint _).const_mul (1 / 2)),
    integral_const_mul, integral_finsetSum off fun p _ => hint _] at hI
  have hpair : ∀ p ∈ off, ∫ C, ∑ z ∈ Finset.univ.filter
      (fun z : Fin t → Qubits n => z p.1 = z p.2), g C z ∂ν ≤ 2 / 2 ^ n * V := by
    intro p hp
    exact pair_bound ν hu _ h2 v p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (off.card : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
    rw [hoff, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self t), Nat.cast_mul]
    ring
  rw [hcard] at hsum
  have e : (t : ℝ) * ((t : ℝ) - 1) * (2 / 2 ^ n * V) =
      2 * ((t : ℝ) * ((t : ℝ) - 1) / 2 ^ n * V) := by ring
  rw [e] at hsum
  show (1 - (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n) * V ≤ ∫ C, ∑ z ∈ Finset.univ.filter
    Function.Injective, g C z ∂ν
  rw [sub_mul, one_mul]
  linarith

/-! ### The Haar law -/

lemma haar_facts (n : ℕ) : IsProbabilityMeasure (haarLaw n) ∧
    (∀ᵐ U ∂haarLaw n, U ∈ Matrix.unitaryGroup (Qubits n) ℂ) ∧
    ∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
      Measure.map (fun B => V * B) (haarLaw n) = haarLaw n ∧
      Measure.map (fun B => B * V) (haarLaw n) = haarLaw n := by
  set e := bitsEquivFin n with he
  set f : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ → QMat n := fun U x y => U.val (e x) (e y) with hf
  have hfc : Continuous f := continuous_pi fun x => continuous_pi fun y =>
    (continuous_subtype_val.matrix_elem (e x) (e y))
  have hlaw : haarLaw n = Measure.map f (QAlgorithms.Schur.unitaryHaar (2 ^ n)) := rfl
  have hprob : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar (2 ^ n)) :=
    ⟨MeasureTheory.Measure.haarMeasure_self⟩
  have hhaar : (QAlgorithms.Schur.unitaryHaar (2 ^ n)).IsMulLeftInvariant := by
    unfold QAlgorithms.Schur.unitaryHaar
    infer_instance
  haveI : SecondCountableTopology (QMat n) :=
    inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))
  have hsub : ∀ U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ, f U = (U.val).submatrix e e :=
    fun U => rfl
  have hunit : ∀ U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
      f U ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
    intro U
    rw [Matrix.mem_unitaryGroup_iff, hsub, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.submatrix_one_equiv]
  rw [hlaw]
  refine ⟨Measure.isProbabilityMeasure_map hfc.measurable.aemeasurable, ?_, ?_⟩
  · have hS : MeasurableSet {U : QMat n | U ∈ Matrix.unitaryGroup (Qubits n) ℂ} :=
      (unitary_isCompact n).isClosed.measurableSet
    rw [ae_map_iff hfc.measurable.aemeasurable hS]
    exact Filter.Eventually.of_forall hunit
  · intro V hV
    have hV' : V.submatrix e.symm e.symm ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff.mp hV, Matrix.submatrix_one_equiv]
    set V' : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := ⟨_, hV'⟩ with hVd
    have hm : Measurable (fun B : QMat n => V * B) :=
      (continuous_const.matrix_mul continuous_id).measurable
    rw [Measure.map_map hm hfc.measurable]
    have hcomm : (fun B : QMat n => V * B) ∘ f = f ∘ (fun U => V' * U) := by
      funext U
      show V * (U.val).submatrix e e = (V'.val * U.val).submatrix e e
      rw [← Matrix.submatrix_mul_equiv V'.val U.val e e e]
      congr 1
      ext a b
      simp [hVd]
    refine ⟨?_, ?_⟩
    · rw [hcomm, ← Measure.map_map hfc.measurable (measurable_const_mul V'),
        map_mul_left_eq_self (QAlgorithms.Schur.unitaryHaar (2 ^ n)) V']
    · have hm' : Measurable (fun B : QMat n => B * V) :=
        (continuous_id.matrix_mul continuous_const).measurable
      have hcomm' : (fun B : QMat n => B * V) ∘ f = f ∘ (fun U => U * V') := by
        funext U
        show (U.val).submatrix e e * V = (U.val * V'.val).submatrix e e
        rw [← Matrix.submatrix_mul_equiv U.val V'.val e e e]
        congr 1
        ext a b
        simp [hVd]
      have : (QAlgorithms.Schur.unitaryHaar (2 ^ n)).IsHaarMeasure := by
        unfold QAlgorithms.Schur.unitaryHaar
        infer_instance
      rw [Measure.map_map hm' hfc.measurable, hcomm',
        ← Measure.map_map hfc.measurable (measurable_mul_const V'),
        map_mul_right_of_compact (QAlgorithms.Schur.unitaryHaar (2 ^ n)) V']

/-! ### The phase family composed with the stabilizer Haar law is a design -/

lemma diag_unitary (a : Seed n t) :
    Matrix.diagonal (sgn a) ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have : star (sgn a) = sgn a := funext fun x => sgn_real a x
  rw [this, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  exact sgn_sq a x

lemma pm_unitary (π : Equiv.Perm (Qubits n)) : pm π ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  rw [pm_mul, Matrix.star_apply, Matrix.one_apply]
  simp only [pm, Matrix.of_apply, Equiv.apply_symm_apply, eq_comm (a := y)]
  split_ifs <;> simp

lemma pm_plus (π : Equiv.Perm (Qubits n)) :
    act (pm π) (uniformState (Qubits n)) = uniformState (Qubits n) := by
  unfold act uniformState
  congr 1
  funext x
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_mul, Finset.sum_eq_single (π.symm x)]
  · simp [pm]
  · intro z _ hz
    simp only [pm, Matrix.of_apply]
    rw [if_neg]
    intro h
    exact hz (by rw [← h, π.symm_apply_apply])
  · simp

theorem phase_haar_design (n t : ℕ) (htn : 2 * t ≤ 2 ^ n)
    (β : Measure (QMat n)) [IsProbabilityMeasure β]
    (hsupp : ∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
      act B (uniformState (Qubits n)) = uniformState (Qubits n))
    (hinv : ∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
      act V (uniformState (Qubits n)) = uniformState (Qubits n) →
      Measure.map (fun B => V * B) β = β)
    (hinvR : ∀ V : QMat n, V ∈ Matrix.unitaryGroup (Qubits n) ℂ →
      act V (uniformState (Qubits n)) = uniformState (Qubits n) →
      Measure.map (fun B => B * V) β = β) :
    advantage t (mix (fun a : Seed n t => Matrix.diagonal (sgn a)) β) (haarLaw n) ≤
      ENNReal.ofReal (2 * (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n) := by
  set F : Seed n t → QMat n := fun a => Matrix.diagonal (sgn a) with hF
  have htd : t ≤ 2 ^ n := by omega
  obtain ⟨hHp, hHu, hH2⟩ := haar_facts n
  have hHi := fun V hV => (hH2 V hV).1
  have hβu : ∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ := hsupp.mono fun _ h => h.1
  have hFF : ∀ a, F a * F a = 1 := fun a => by
    simp only [hF]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    exact sgn_sq a x
  have hFu : ∀ a, F a ∈ Matrix.unitaryGroup (Qubits n) ℂ := fun a => diag_unitary a
  haveI hp : IsProbabilityMeasure (mix F β) := mix_prob F β
  have hmu := mix_ae_unitary F hFF hFu β hβu
  have hmixH : mix F (haarLaw n) = haarLaw n := by
    unfold mix
    rw [Finset.sum_congr rfl fun a _ => hHi (F a) (hFu a), Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _),
      one_smul]
  have hmom : ∀ (μ : Measure (QMat n)), IsProbabilityMeasure μ →
      (∀ᵐ B ∂μ, B ∈ Matrix.unitaryGroup (Qubits n) ℂ) → ∀ w w' : Idx n t,
      Jm (mix F μ) w w' = ((Fintype.card (Seed n t) : ℂ)⁻¹ *
        ∑ a : Seed n t, (∏ k, sgn a (w.1 k)) * ∏ k, sgn a (w'.1 k)) * Jm μ w w' := by
    intro μ _ hμu w w'
    have h := moment_mix (fun a : Seed n t => sgn a) sgn_norm (fun a => diag_unitary a) μ hμu t
      (w.1, w'.1) (w.2, w'.2)
    have hc : ∀ a : Seed n t, conj (∏ j, sgn a (w'.1 j)) = ∏ j, sgn a (w'.1 j) := fun a => by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => sgn_real a _
    simp only [hc] at h
    exact h
  have hperm : ∀ π : Equiv.Perm (Qubits n), Measure.map (fun C => pm π * C) β = β := fun π =>
    hinv _ (pm_unitary π) (pm_plus π)
  have hpermH : ∀ π : Equiv.Perm (Qubits n),
      Measure.map (fun C => pm π * C) (haarLaw n) = haarLaw n := fun π => hHi _ (pm_unitary π)
  have hsign : ∀ x x' : Fin t → Qubits n, Function.Injective x →
      (Fintype.card (Seed n t) : ℂ)⁻¹ * ∑ a : Seed n t,
        (∏ k, sgn a (x k)) * ∏ k, sgn a (x' k) =
      if ∃ σ : Equiv.Perm (Fin t), x' = x ∘ σ then 1 else 0 := fun x x' hx =>
    sign_average x x' hx
  have ht1 : (0 : ℝ) ≤ (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n := by
    apply div_nonneg _ (by positivity)
    rcases Nat.eq_zero_or_pos t with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ t := by exact_mod_cast h
      exact mul_nonneg (Nat.cast_nonneg t) (by linarith)
  have hcβ : Coll (t := t) β ((t : ℝ) * ((t : ℝ) - 1) / 2 ^ n) :=
    coll_of_two_copy β hβu fun w => QuantumHMMR.Dev.T14M2.two_copy_stab β hsupp hinvR w
  have hcH : Coll (t := t) (haarLaw n) ((t : ℝ) * ((t : ℝ) - 1) / 2 ^ n) :=
    coll_of_two_copy (haarLaw n) hHu fun w =>
      QuantumHMMR.Dev.T14M2.two_copy_full (haarLaw n) hHu (fun V hV => (hH2 V hV).2) w
  unfold advantage
  refine iSup_le fun alg => iSup_le fun M => iSup_le fun hM => ?_
  apply ENNReal.ofReal_le_ofReal
  have h1 := criterion alg M β hβu hperm (fun a : Seed n t => sgn a) hsign (mix F β) hmu
    (hmom β inferInstance hβu) htd _ ht1 hcβ hM
  have h2 := criterion alg M (haarLaw n) hHu hpermH (fun a : Seed n t => sgn a) hsign
    (haarLaw n) hHu (fun w w' => by
      have := hmom (haarLaw n) hHp hHu w w'
      rwa [hmixH] at this) htd _ ht1 hcH hM
  have h3 := abs_sub_le (∫ U, acceptProb alg M U ∂mix F β)
    ((Gmat alg M * Jstar n t).trace).re (∫ U, acceptProb alg M U ∂haarLaw n)
  rw [abs_sub_comm] at h2
  have e : 2 * (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n =
      (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n + (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n := by ring
  rw [e]
  exact h3.trans (add_le_add h1 h2)

end QuantumHMMR.Dev.T14S
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexConjugate

namespace QuantumHMMR.Dev.T14H

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

/-! ### A Khintchine bound for random phases -/

section Steinhaus

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The number of times `x` occurs in the tuple `r`. -/
def cnt {k : ℕ} (r : Fin k → X) (x : X) : ℕ := (Finset.univ.filter fun i => r i = x).card

lemma prod_comp_cnt {M : Type*} [CommMonoid M] {k : ℕ} (r : Fin k → X) (f : X → M) :
    ∏ i, f (r i) = ∏ x, f x ^ cnt r x := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := r)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const]
  rfl

lemma exists_perm_of_cnt {k : ℕ} (r s : Fin k → X) (h : ∀ x, cnt r x = cnt s x) :
    ∃ σ : Equiv.Perm (Fin k), s = r ∘ σ := by
  have e : ∀ x, {i // s i = x} ≃ {i // r i = x} := fun x => by
    apply Fintype.equivOfCardEq
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h x).symm
  refine ⟨Equiv.ofFiberEquiv e, funext fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map e i).symm

lemma root_sum (k a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (k + 1)) :
    ∑ j : Fin (k + 1), (ζ ^ (j : ℕ)) ^ a * conj ((ζ ^ (j : ℕ)) ^ b) =
      if a = b then ((k + 1 : ℕ) : ℂ) else 0 := by
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one (Nat.succ_ne_zero k)
  have h0 : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have hc : conj ζ = ζ⁻¹ := (Complex.inv_eq_conj hn).symm
  set w := ζ ^ a * (ζ ^ b)⁻¹ with hw
  have hterm : ∀ j : ℕ, (ζ ^ j) ^ a * conj ((ζ ^ j) ^ b) = w ^ j := by
    intro j
    have h1 : conj ((ζ ^ j) ^ b) = ((ζ ^ b) ^ j)⁻¹ := by
      rw [map_pow, map_pow, hc, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j b]
    have h2 : (ζ ^ j) ^ a = (ζ ^ a) ^ j := by
      rw [← pow_mul, ← pow_mul, mul_comm j a]
    rw [h1, h2, hw, mul_pow, inv_pow]
  simp only [hterm]
  rw [Fin.sum_univ_eq_sum_range fun j => w ^ j]
  by_cases hab : a = b
  · have : w = 1 := by rw [hw, hab, mul_inv_cancel₀ (pow_ne_zero _ h0)]
    simp [this, hab]
  · rw [if_neg hab]
    have hw1 : w ≠ 1 := by
      intro h
      apply hab
      have : ζ ^ a = ζ ^ b := by
        rwa [hw, mul_inv_eq_one₀ (pow_ne_zero _ h0)] at h
      exact hζ.pow_inj (by omega) (by omega) this
    have hwk : w ^ (k + 1) = 1 := by
      rw [hw, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul,
        hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [geom_sum_eq hw1, hwk, sub_self, zero_div]

/-- Averaged over random `(k+1)`-st roots of unity, the `2k`-th absolute moment of a linear form
is at most `k!` times the `k`-th power of its squared `ℓ²` norm. -/
lemma steinhaus (k : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (k + 1)) (c : X → ℂ) :
    ∑ g : X → Fin (k + 1), ‖∑ x, c x * ζ ^ (g x : ℕ)‖ ^ (2 * k) ≤
      ((k + 1 : ℕ) : ℝ) ^ Fintype.card X * (k.factorial * (∑ x, ‖c x‖ ^ 2) ^ k) := by
  set P : (Fin k → X) → ℂ := fun r => ∏ i, c (r i) with hP
  set Q : (X → Fin (k + 1)) → (Fin k → X) → ℂ := fun g r => ∏ i, ζ ^ (g (r i) : ℕ) with hQ
  have hexp : ∀ g : X → Fin (k + 1), ((‖∑ x, c x * ζ ^ (g x : ℕ)‖ ^ (2 * k) : ℝ) : ℂ) =
      ∑ r, ∑ s, P r * conj (P s) * (Q g r * conj (Q g s)) := by
    intro g
    have h1 : (∑ x, c x * ζ ^ (g x : ℕ)) ^ k = ∑ r, P r * Q g r := by
      rw [Fintype.sum_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hP, hQ, Finset.prod_mul_distrib]
    rw [pow_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow, Complex.normSq_eq_conj_mul_self,
      mul_comm, mul_pow, ← map_pow, h1, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul]
    ring
  have havg : ∀ r s : Fin k → X, ∑ g : X → Fin (k + 1), Q g r * conj (Q g s) =
      if (∀ x, cnt r x = cnt s x) then ((k + 1 : ℕ) : ℂ) ^ Fintype.card X else 0 := by
    intro r s
    have h1 : ∀ g : X → Fin (k + 1), Q g r * conj (Q g s) =
        ∏ x, (ζ ^ (g x : ℕ)) ^ cnt r x * conj ((ζ ^ (g x : ℕ)) ^ cnt s x) := by
      intro g
      simp only [hQ]
      rw [prod_comp_cnt r (fun x => ζ ^ (g x : ℕ)), prod_comp_cnt s (fun x => ζ ^ (g x : ℕ)),
        map_prod, ← Finset.prod_mul_distrib]
    simp only [h1]
    rw [← Fintype.prod_sum (fun (x : X) (j : Fin (k + 1)) =>
      (ζ ^ (j : ℕ)) ^ cnt r x * conj ((ζ ^ (j : ℕ)) ^ cnt s x))]
    have hle : ∀ (t : Fin k → X) x, cnt t x ≤ k := fun t x =>
      (Finset.card_le_univ _).trans (by simp)
    simp only [root_sum k _ _ (hle r _) (hle s _) ζ hζ]
    split_ifs with h
    · rw [Finset.prod_congr rfl (fun x _ => if_pos (h x)), Finset.prod_const, Finset.card_univ]
    · push Not at h
      obtain ⟨x, hx⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
  have htot : ((∑ g : X → Fin (k + 1), ‖∑ x, c x * ζ ^ (g x : ℕ)‖ ^ (2 * k) : ℝ) : ℂ) =
      ((((k + 1 : ℕ) : ℝ) ^ Fintype.card X *
        ∑ r, ‖P r‖ ^ 2 * ((Finset.univ.filter fun s : Fin k → X => ∀ x, cnt r x = cnt s x).card : ℝ) : ℝ) :
          ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [hexp]
    rw [Finset.sum_comm]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, havg, mul_ite, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have h2 : ∀ s ∈ Finset.univ.filter (fun s => ∀ x, cnt r x = cnt s x),
        P r * conj (P s) * ((k + 1 : ℕ) : ℂ) ^ Fintype.card X =
          ((‖P r‖ : ℂ)) ^ 2 * ((k + 1 : ℕ) : ℂ) ^ Fintype.card X := by
      intro s hs
      have : P s = P r := by
        simp only [hP]
        rw [prod_comp_cnt r c, prod_comp_cnt s c]
        exact Finset.prod_congr rfl fun x _ => by rw [(Finset.mem_filter.mp hs).2 x]
      rw [this, Complex.mul_conj']
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [Complex.ofReal_inj.mp htot]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcard : ∀ r : Fin k → X,
      (Finset.univ.filter fun s : Fin k → X => ∀ x, cnt r x = cnt s x).card ≤ k.factorial := by
    intro r
    have : (Finset.univ.filter fun s : Fin k → X => ∀ x, cnt r x = cnt s x) ⊆
        Finset.univ.image (fun σ : Equiv.Perm (Fin k) => r ∘ σ) := by
      intro s hs
      obtain ⟨σ, hσ⟩ := exists_perm_of_cnt r s (Finset.mem_filter.mp hs).2
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ.symm⟩
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hsum : ∑ r, ‖P r‖ ^ 2 = (∑ x, ‖c x‖ ^ 2) ^ k := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hP, norm_prod, Finset.prod_pow]
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_comm (k.factorial : ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard r) (by positivity)

end Steinhaus

/-! ### Overlap moments of Haar-random states -/

variable {n : ℕ}

/-- The squared overlap of `φ` with `U|+ⁿ⟩`. -/
noncomputable def ov (φ : EuclideanSpace ℂ (Qubits n)) (U : QMat n) : ℝ :=
  ‖inner ℂ φ (act U (uniformState (Qubits n)))‖ ^ 2

lemma continuous_ov (φ : EuclideanSpace ℂ (Qubits n)) : Continuous (ov φ) :=
  ((Continuous.inner continuous_const (QuantumHMMR.Dev.T14.continuous_act _)).norm).pow 2

lemma ov_nonneg (φ : EuclideanSpace ℂ (Qubits n)) (U : QMat n) : 0 ≤ ov φ U := by
  unfold ov; positivity

lemma ov_moment (k : ℕ) (φ : EuclideanSpace ℂ (Qubits n)) (hφ : ‖φ‖ = 1) :
    ∫ U, ov φ U ^ k ∂haarLaw n ≤ k.factorial / ((2 : ℝ) ^ n) ^ k := by
  obtain ⟨hprob, huni, hinv⟩ := QuantumHMMR.Dev.T14S.haar_facts n
  set D : ℝ := (2 : ℝ) ^ n with hD
  have hD0 : 0 < D := by positivity
  have hcard : Fintype.card (Qubits n) = 2 ^ n := by simp
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k + 1 : ℕ)) with hζdef
  have hζ : IsPrimitiveRoot ζ (k + 1) := Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero k)
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (Nat.succ_ne_zero k)
  set V : (Qubits n → Fin (k + 1)) → QMat n :=
    fun g => Matrix.diagonal fun x => ζ ^ (g x : ℕ) with hV
  have hVu : ∀ g, V g ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
    intro g
    rw [Matrix.mem_unitaryGroup_iff, hV, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    simp only [Pi.star_apply, RCLike.star_def]
    rw [Complex.mul_conj', norm_pow, hζ1]
    simp
  have hcont : Continuous (fun U => ov φ U ^ k) := (continuous_ov φ).pow k
  have hshift : ∀ g, ∫ U, ov φ (U * V g) ^ k ∂haarLaw n = ∫ U, ov φ U ^ k ∂haarLaw n := by
    intro g
    have hm : Measurable (fun B : QMat n => B * V g) :=
      (continuous_id.matrix_mul continuous_const).measurable
    conv_rhs => rw [← (hinv (V g) (hVu g)).2]
    rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  have hint : ∀ g, Integrable (fun U => ov φ (U * V g) ^ k) (haarLaw n) := fun g =>
    QuantumHMMR.Dev.T14.integrable_of_unitary _ huni _
      (hcont.comp (continuous_id.matrix_mul continuous_const))
  set N : ℝ := ((k + 1 : ℕ) : ℝ) ^ Fintype.card (Qubits n) with hN
  have hN0 : 0 < N := by positivity
  have hNcard : (Fintype.card (Qubits n → Fin (k + 1)) : ℝ) = N := by
    rw [Fintype.card_fun, Fintype.card_fin, hN]
    push_cast
    ring
  have hpt : ∀ᵐ U ∂haarLaw n, ∑ g, ov φ (U * V g) ^ k ≤ N * (k.factorial / D ^ k) := by
    filter_upwards [huni] with U hU
    set c : Qubits n → ℂ := fun x => ∑ y, conj (φ y) * U y x with hc
    have hcn : ∑ x, ‖c x‖ ^ 2 = 1 := by
      have h1 : ∑ x, ‖c x‖ ^ 2 =
          QuantumHMMR.Dev.L41.nsq (star U *ᵥ WithLp.ofLp φ) := by
        unfold QuantumHMMR.Dev.L41.nsq
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        have : c x = conj ((star U *ᵥ WithLp.ofLp φ) x) := by
          simp only [hc, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.star_apply,
            RCLike.star_def, Complex.conj_conj, mul_comm]
        rw [this, Complex.norm_conj]
      rw [h1, QuantumHMMR.Dev.L41.nsq_unitary (Unitary.star_mem hU)]
      unfold QuantumHMMR.Dev.L41.nsq
      rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
    set a : ℂ := ((Real.sqrt (Fintype.card (Qubits n)))⁻¹ : ℂ) with ha
    have han : ‖a‖ ^ 2 = D⁻¹ := by
      rw [ha, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), hcard, hD]
      push_cast
      ring
    have hov : ∀ g, ov φ (U * V g) = D⁻¹ * ‖∑ x, c x * ζ ^ (g x : ℕ)‖ ^ 2 := by
      intro g
      have h1 : inner ℂ φ (act (U * V g) (uniformState (Qubits n))) =
          a * ∑ x, c x * ζ ^ (g x : ℕ) := by
        rw [PiLp.inner_apply]
        have h2 : ∀ y, (act (U * V g) (uniformState (Qubits n))) y =
            ∑ x, U y x * ζ ^ (g x : ℕ) * a := by
          intro y
          show ((U * V g) *ᵥ fun _ => a) y = _
          simp only [Matrix.mulVec, dotProduct, hV, Matrix.mul_diagonal]
        simp only [h2, RCLike.inner_apply, hc, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      unfold ov
      rw [h1, norm_mul, mul_pow, han]
    have h3 := steinhaus (X := Qubits n) k ζ hζ c
    rw [hcn, one_pow, mul_one] at h3
    simp only [hov, mul_pow, ← pow_mul]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    rw [← hN, inv_pow]
    ring
  have hsum : ∑ g, ∫ U, ov φ (U * V g) ^ k ∂haarLaw n ≤ N * (k.factorial / D ^ k) := by
    rw [← integral_finsetSum _ (fun g _ => hint g)]
    refine (integral_mono_ae (integrable_finsetSum _ fun g _ => hint g)
      (integrable_const _) hpt).trans (le_of_eq ?_)
    simp
  simp only [hshift] at hsum
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNcard] at hsum
  exact le_of_mul_le_mul_left hsum hN0

/-- A test whose acceptance probability on every state is, up to `1/16`, at most the fidelity with
one of the states `φ a` accepts a Haar-random state with probability at most `1/8`, provided there
are at most `2^{12nt}` such states. -/
lemma haar_accept {A : Type*} [Fintype A] (t : ℕ) (ht : 1 ≤ t) (hn : 64 ≤ n)
    (htn : (t : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4 - 4))
    (φ : A → EuclideanSpace ℂ (Qubits n)) (hφ : ∀ a, ‖φ a‖ = 1)
    (hA : Fintype.card A ≤ 2 ^ (12 * n * t))
    (acc : QMat n → ℝ) (hacc : Integrable acc (haarLaw n))
    (hsound : ∀ U ∈ Matrix.unitaryGroup (Qubits n) ℂ, ∃ a, acc U ≤ ov (φ a) U + 1 / 16) :
    ∫ U, acc U ∂haarLaw n ≤ 1 / 8 := by
  obtain ⟨hprob, huni, hinv⟩ := QuantumHMMR.Dev.T14S.haar_facts n
  set k := 24 * t with hk
  set δ : ℝ := 1 / 32 with hδ
  have hint : ∀ a, Integrable (fun U => (ov (φ a) U / δ) ^ k) (haarLaw n) := fun a =>
    QuantumHMMR.Dev.T14.integrable_of_unitary _ huni _
      (((continuous_ov (φ a)).div_const δ).pow k)
  have hpt : ∀ᵐ U ∂haarLaw n, acc U ≤ 3 / 32 + ∑ a, (ov (φ a) U / δ) ^ k := by
    filter_upwards [huni] with U hU
    obtain ⟨a, ha⟩ := hsound U hU
    have h1 : ov (φ a) U ≤ δ + (ov (φ a) U / δ) ^ k := by
      by_cases h : ov (φ a) U ≤ δ
      · have : 0 ≤ (ov (φ a) U / δ) ^ k :=
          pow_nonneg (div_nonneg (ov_nonneg _ _) (by norm_num [hδ])) _
        exact h.trans (le_add_of_nonneg_right this)
      · have h2 : 1 ≤ ov (φ a) U / δ := by
          rw [one_le_div (by norm_num [hδ])]
          exact (not_le.mp h).le
        have h3 : ov (φ a) U / δ ≤ (ov (φ a) U / δ) ^ k :=
          le_self_pow₀ h2 (by omega)
        have h4 : ov (φ a) U ≤ ov (φ a) U / δ := by
          rw [le_div_iff₀ (by norm_num [hδ])]
          exact mul_le_of_le_one_right (ov_nonneg _ _) (by norm_num [hδ])
        have : (0 : ℝ) ≤ δ := by norm_num [hδ]
        linarith
    have h5 : (ov (φ a) U / δ) ^ k ≤ ∑ b, (ov (φ b) U / δ) ^ k :=
      Finset.single_le_sum (f := fun b => (ov (φ b) U / δ) ^ k)
        (fun b _ => pow_nonneg (div_nonneg (ov_nonneg _ _) (by norm_num [hδ])) _)
        (Finset.mem_univ a)
    have : δ + 1 / 16 = 3 / 32 := by norm_num [hδ]
    linarith
  have hsumint : Integrable (fun U => ∑ a, (ov (φ a) U / δ) ^ k) (haarLaw n) :=
    integrable_finsetSum _ fun a _ => hint a
  have h6 : ∫ U, acc U ∂haarLaw n ≤ 3 / 32 + ∑ a, ∫ U, (ov (φ a) U / δ) ^ k ∂haarLaw n := by
    refine (integral_mono_ae hacc (g := fun U => 3 / 32 + ∑ a, (ov (φ a) U / δ) ^ k)
      ((integrable_const _).add hsumint) hpt).trans (le_of_eq ?_)
    rw [integral_add (integrable_const _) hsumint, integral_finsetSum _ (fun a _ => hint a)]
    simp
  set B : ℝ := (32 * k / (2 : ℝ) ^ n) ^ k with hB
  have h7 : ∀ a, ∫ U, (ov (φ a) U / δ) ^ k ∂haarLaw n ≤ B := by
    intro a
    have e : ∀ U, (ov (φ a) U / δ) ^ k = 32 ^ k * ov (φ a) U ^ k := by
      intro U
      rw [← mul_pow, hδ]
      congr 1
      ring
    simp only [e]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (ov_moment k (φ a) (hφ a)) (by positivity)).trans ?_
    have hf : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    rw [hB, div_pow, mul_pow, mul_div_assoc]
    gcongr
  have h8 : B ≤ ((2 : ℝ) ^ 5)⁻¹ * ((2 : ℝ) ^ (12 * n * t))⁻¹ := by
    have h2n : (2 : ℝ) ^ ((n : ℝ) / 4 - 4) ≤ (2 : ℝ) ^ ((n / 4 + 1 - 4 : ℕ) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have h1 : n ≤ 4 * (n / 4) + 3 := by omega
      have h2 : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    rw [Real.rpow_natCast] at h2n
    have htnat : t ≤ 2 ^ (n / 4 - 3) := by
      have h := htn.trans h2n
      rw [show n / 4 + 1 - 4 = n / 4 - 3 by omega] at h
      exact_mod_cast h
    -- `32 k / 2^n ≤ 2^{-(3n/4 - 7)}`
    set e := n - (n / 4 - 3) - 10 with he
    have hke : 32 * k * 2 ^ e ≤ 2 ^ n := by
      have h1 : 32 * k ≤ 2 ^ 10 * 2 ^ (n / 4 - 3) := by
        rw [hk]
        calc 32 * (24 * t) = 768 * t := by ring
          _ ≤ 2 ^ 10 * 2 ^ (n / 4 - 3) := Nat.mul_le_mul (by norm_num) htnat
      calc 32 * k * 2 ^ e ≤ (2 ^ 10 * 2 ^ (n / 4 - 3)) * 2 ^ e := Nat.mul_le_mul_right _ h1
        _ = 2 ^ n := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
    have h9 : (32 * k / (2 : ℝ) ^ n) ≤ ((2 : ℝ) ^ e)⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact_mod_cast hke
    refine (pow_le_pow_left₀ (by positivity) h9 k).trans ?_
    rw [inv_pow, ← mul_inv, ← pow_mul, ← pow_add]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ one_le_two
    have h10 : 12 * n + 5 ≤ e * 24 := by omega
    have h11 := Nat.mul_le_mul_right t h10
    rw [hk]
    nlinarith [h11, ht]
  have h12 : ∑ a, ∫ U, (ov (φ a) U / δ) ^ k ∂haarLaw n ≤ 1 / 32 := by
    refine (Finset.sum_le_sum fun a _ => h7 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h13 : (Fintype.card A : ℝ) ≤ (2 : ℝ) ^ (12 * n * t) := by exact_mod_cast hA
    refine (mul_le_mul h13 h8 (by positivity) (by positivity)).trans ?_
    rw [mul_comm (((2 : ℝ) ^ 5)⁻¹), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    norm_num
  linarith

end QuantumHMMR.Dev.T14H
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory Polynomial
open scoped Matrix ComplexConjugate

namespace QuantumHMMR.Dev.T14Q

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable

variable {n : ℕ}

def xr (x h : Qubits n) : Qubits n := fun i => xor (x i) (h i)

lemma xr_xr (x h : Qubits n) : xr (xr x h) h = x := by
  funext i
  simp [xr, Bool.xor_assoc]

def xrE (h : Qubits n) : Qubits n ≃ Qubits n := ⟨fun x => xr x h, fun x => xr x h,
  fun x => xr_xr x h, fun x => xr_xr x h⟩

/-- Probability of the outcome `(h, x, b)` of the derivative measurement. -/
noncomputable def Pr (ψ : Qubits n → ℂ) (o : Qubits n × Qubits n × Bool) : ℝ :=
  ‖ψ o.2.1 + (-1 : ℂ) ^ (if o.2.2 then 1 else 0 : ℕ) * ψ (xr o.2.1 o.1)‖ ^ 2 / (4 * 2 ^ n)

lemma Pr_nonneg (ψ : Qubits n → ℂ) (o : Qubits n × Qubits n × Bool) : 0 ≤ Pr ψ o := by
  unfold Pr; positivity

lemma card_Q : (Fintype.card (Qubits n) : ℝ) = 2 ^ n := by simp

lemma Pr_sum (ψ : Qubits n → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : ∑ o, Pr ψ o = 1 := by
  have h1 : ∀ h x : Qubits n, Pr ψ (h, x, true) + Pr ψ (h, x, false) =
      (‖ψ x‖ ^ 2 + ‖ψ (xr x h)‖ ^ 2) / (2 * 2 ^ n) := by
    intro h x
    unfold Pr
    simp only [if_true, Bool.false_eq_true, if_false, pow_one, pow_zero, one_mul, neg_one_mul,
      ← sub_eq_add_neg]
    have := parallelogram_law_with_norm ℂ (ψ x) (ψ (xr x h))
    rw [← add_div, show ‖ψ x - ψ (xr x h)‖ ^ 2 + ‖ψ x + ψ (xr x h)‖ ^ 2 =
      2 * (‖ψ x‖ ^ 2 + ‖ψ (xr x h)‖ ^ 2) by simp only [sq]; linarith]
    field_simp
    ring
  have h2 : ∀ h : Qubits n, ∑ x, ‖ψ (xr x h)‖ ^ 2 = 1 := fun h =>
    (Equiv.sum_comp (xrE h) (fun x => ‖ψ x‖ ^ 2)).trans hψ
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, h1]
  simp only [← Finset.sum_div, Finset.sum_add_distrib, hψ, h2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Q]
  field_simp
  ring

/-- For a `±1` phase state the outcome `b` is the derivative of the phase. -/
lemma Pr_phase (d : Qubits n → ℂ) (hd : ∀ x, d x = 1 ∨ d x = -1) (a : ℂ)
    (ha : ‖a‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹) (o : Qubits n × Qubits n × Bool) :
    Pr (fun x => d x * a) o =
      if d o.2.1 * d (xr o.2.1 o.1) = (-1 : ℂ) ^ (if o.2.2 then 1 else 0 : ℕ)
      then (((2 : ℝ) ^ n)⁻¹) ^ 2 else 0 := by
  obtain ⟨h, x, b⟩ := o
  unfold Pr
  simp only
  have key : ∀ u v : ℂ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → ∀ s : ℂ, (s = 1 ∨ s = -1) →
      ‖u * a + s * (v * a)‖ ^ 2 = if u * v = s then 4 * ‖a‖ ^ 2 else 0 := by
    intro u v hu hv s hs
    have e : u * a + s * (v * a) = (u + s * v) * a := by ring
    rw [e, norm_mul, mul_pow]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;>
      norm_num
  have hs : ((-1 : ℂ) ^ (if b then 1 else 0 : ℕ)) = 1 ∨
      ((-1 : ℂ) ^ (if b then 1 else 0 : ℕ)) = -1 := by
    cases b <;> simp
  rw [key _ _ (hd x) (hd _) _ hs]
  split_ifs with h1 h2 h2 <;> first
    | (rw [ha]; field_simp)
    | simp

/-- Fidelity of two `±1` phase states in terms of the disagreement of their derivatives. -/
lemma fidelity (d e : Qubits n → ℂ) (hd : ∀ x, d x = 1 ∨ d x = -1) (he : ∀ x, e x = 1 ∨ e x = -1)
    (hfew : (3 / 4 : ℝ) * (2 ^ n) ^ 2 <
      ((Finset.univ.filter fun p : Qubits n × Qubits n =>
        e p.1 * e (xr p.1 p.2) = d p.1 * d (xr p.1 p.2)).card : ℝ)) :
    (1 / 2 : ℝ) ≤ ‖(∑ x, e x * d x) * ((2 : ℂ) ^ n)⁻¹‖ ^ 2 := by
  set c : Qubits n → ℝ := fun x => if e x = d x then 1 else -1 with hc
  have hec : ∀ x, e x * d x = (c x : ℂ) := by
    intro x
    simp only [hc]
    rcases hd x with h1 | h1 <;> rcases he x with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hpair : ∀ x y : Qubits n, (if e x * e y = d x * d y then (1 : ℝ) else 0) =
      (1 + c x * c y) / 2 := by
    intro x y
    simp only [hc]
    rcases hd x with h1 | h1 <;> rcases he x with h2 | h2 <;> rcases hd y with h3 | h3 <;>
      rcases he y with h4 | h4 <;> rw [h1, h2, h3, h4] <;> norm_num
  have hcount : ((Finset.univ.filter fun p : Qubits n × Qubits n =>
      e p.1 * e (xr p.1 p.2) = d p.1 * d (xr p.1 p.2)).card : ℝ) =
      ((2 ^ n) ^ 2 + (∑ x, c x) ^ 2) / 2 := by
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    simp only [hpair]
    have h1 : ∀ x : Qubits n, ∑ h : Qubits n, c (xr x h) = ∑ y, c y := by
      intro x
      have hinv : Function.Involutive (fun h : Qubits n => xr x h) := by
        intro h
        funext i
        simp [xr]
      exact Equiv.sum_comp hinv.toPerm c
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
    rw [← Finset.sum_mul, sq (∑ x, c x)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Q, mul_one, sq]
  rw [hcount] at hfew
  have h2 : (∑ x, e x * d x) = ((∑ x, c x : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun x _ => hec x
  have hpos : (0 : ℝ) < (2 ^ n) ^ 2 := by positivity
  have h3 : ‖((∑ x, c x : ℝ) : ℂ) * ((2 : ℂ) ^ n)⁻¹‖ ^ 2 = (∑ x, c x) ^ 2 / (2 ^ n) ^ 2 := by
    rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.norm_ofNat, inv_pow, div_eq_mul_inv]
  rw [h2, h3, le_div_iff₀ hpos]
  linarith

theorem distinguisher :
    ∃ D : (p : ℕ × ℕ) → CopyTest p.1,
      IsUniformFamily (fun p : ℕ × ℕ => List.replicate p.1 true ++ false :: List.replicate p.2 true)
        (fun p => p.1) D ∧
      ∃ Cq : ℝ,
      ∀ n : ℕ, 64 ≤ n → ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4 - 4) →
        ((D (n, t)).K : ℝ) ≤ Cq * n * t ∧
        (∀ a : Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool,
          (1 / 4 : ℝ) ≤ (D (n, t)).accept (act (Matrix.diagonal fun x : Qubits n => (-1 : ℂ) ^
                ((((∑ j : Fin (2 * t),
                      (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                          if a j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                        (∑ i : Fin n, if x i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
                    (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val))
              (uniformState (Qubits n)))) ∧
        ∀ ψ : EuclideanSpace ℂ (Qubits n), ‖ψ‖ = 1 →
          ∃ a : Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool,
            (D (n, t)).accept ψ ≤
              ‖inner ℂ (act (Matrix.diagonal fun x : Qubits n => (-1 : ℂ) ^
                ((((∑ j : Fin (2 * t),
                      (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                          if a j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                        (∑ i : Fin n, if x i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
                    (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val))
                (uniformState (Qubits n))) ψ‖ ^ 2 + 1 / 16 := by
  obtain ⟨D, hD, hspec⟩ := QuantumHMMR.Supplement.t14_decoder_circuit
  refine ⟨D, hD, 33, fun n hn t ht htn => ?_⟩
  have hspec' := hspec n hn t ht htn
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 32 * n * t = N := ⟨_, rfl⟩
  rw [hN] at hspec'
  obtain ⟨hK, dec, hdec, hacc⟩ := hspec'
  have hnt : 1 ≤ n * t := Nat.mul_pos (by omega) ht
  refine ⟨?_, ?_⟩
  · rw [hK, ← hN]
    have h : (1 : ℝ) ≤ (n : ℝ) * t := by exact_mod_cast hnt
    push_cast
    nlinarith
  obtain ⟨d, hddef⟩ : ∃ d : (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) → Qubits n → ℂ,
      d = fun a x => (-1 : ℂ) ^
        ((((∑ j : Fin (2 * t),
              (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                  if a j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                (∑ i : Fin n, if x i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
            (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val) := ⟨_, rfl⟩
  have hdpm : ∀ a x, d a x = 1 ∨ d a x = -1 := fun a x => by
    simp only [hddef]
    exact neg_one_pow_eq_or ℂ _
  have hd1 : ∀ a x, ‖d a x‖ = 1 := fun a x => by
    rcases hdpm a x with h | h <;> rw [h] <;> simp
  have hdconj : ∀ a x, conj (d a x) = d a x := fun a x => by
    rcases hdpm a x with h | h <;> rw [h] <;> simp
  set al : ℂ := ((Real.sqrt (Fintype.card (Qubits n)))⁻¹ : ℂ) with hal
  have haln : ‖al‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [hal, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), card_Q]
  have halconj : conj al = al := by
    rw [hal, map_inv₀, Complex.conj_ofReal]
  have halsq : al * al = ((2 : ℂ) ^ n)⁻¹ := by
    have h : al * conj al = ((‖al‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj']
      push_cast
      rfl
    rw [halconj, haln] at h
    rw [h]
    push_cast
    rfl
  set φ : (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) → EuclideanSpace ℂ (Qubits n) :=
    fun a => act (Matrix.diagonal (d a)) (uniformState (Qubits n)) with hφ
  have hφx : ∀ a x, φ a x = d a x * al := fun a x => by
    show (Matrix.diagonal (d a) *ᵥ fun _ => al) x = _
    rw [Matrix.mulVec_diagonal]
  have hφsum : ∀ a, ∑ x, ‖φ a x‖ ^ 2 = 1 := fun a => by
    simp only [hφx, norm_mul, hd1, one_mul, haln]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Q]
    exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  have hφn : ∀ a, ‖φ a‖ = 1 := fun a => by
    rw [EuclideanSpace.norm_eq, hφsum, Real.sqrt_one]
  -- the acceptance probability as an average
  have hacc' : ∀ ψ : EuclideanSpace ℂ (Qubits n), ‖ψ‖ = 1 → (D (n, t)).accept ψ =
      ∑ o : Fin N → Qubits n × Qubits n × Bool, (∏ k, Pr (fun x => ψ x) (o k)) *
        (dec o).elim 0 (fun g => ‖inner ℂ (φ g) ψ‖ ^ 2) := by
    intro ψ hψ
    rw [hacc ψ hψ]
    simp only [hφ, hddef, Pr]
    rfl
  have hw : ∀ ψ : EuclideanSpace ℂ (Qubits n), ‖ψ‖ = 1 →
      ∑ o : Fin N → Qubits n × Qubits n × Bool, ∏ k, Pr (fun x => ψ x) (o k) = 1 := by
    intro ψ hψ
    rw [← Fintype.sum_pow, Pr_sum, one_pow]
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have key : (∀ a : Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool,
        (1 / 4 : ℝ) ≤ (D (n, t)).accept (φ a)) ∧
      ∀ ψ : EuclideanSpace ℂ (Qubits n), ‖ψ‖ = 1 →
        ∃ a : Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool,
          (D (n, t)).accept ψ ≤ ‖inner ℂ (φ a) ψ‖ ^ 2 + 1 / 16 := by
    constructor
    swap
    · intro ψ hψ
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
        (fun a : Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool => ‖inner ℂ (φ a) ψ‖ ^ 2)
        Finset.univ_nonempty
      refine ⟨a, ?_⟩
      have h1 : (D (n, t)).accept ψ ≤ ∑ o : Fin N → Qubits n × Qubits n × Bool,
          (∏ k, Pr (fun x => ψ x) (o k)) * ‖inner ℂ (φ a) ψ‖ ^ 2 := by
        rw [hacc' ψ hψ]
        refine Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun k _ => Pr_nonneg _ _)
        cases dec o with
        | none => exact sq_nonneg _
        | some g => exact ha g (Finset.mem_univ _)
      rw [← Finset.sum_mul, hw ψ hψ, one_mul] at h1
      linarith
    · intro a
      set ψ := φ a with hψ
      set wt : (Fin N → Qubits n × Qubits n × Bool) → ℝ :=
        fun o => ∏ k, Pr (fun x => ψ x) (o k) with hwt
      have hwt0 : ∀ o, 0 ≤ wt o := fun o => Finset.prod_nonneg fun k _ => Pr_nonneg _ _
      set cons : (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) →
          Qubits n × Qubits n × Bool → Prop := fun g q =>
        d g q.2.1 * d g (xr q.2.1 q.1) = (-1 : ℂ) ^ (if q.2.2 then 1 else 0 : ℕ) with hcons
      have hPr : ∀ q, Pr (fun x => ψ x) q = if cons a q then (((2 : ℝ) ^ n)⁻¹) ^ 2 else 0 := by
        intro q
        have : (fun x => ψ x) = fun x => d a x * al := funext fun x => hφx a x
        rw [this]
        exact Pr_phase (d a) (hdpm a) al haln q
      set good : (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) → Prop := fun g =>
        (3 / 4 : ℝ) * (2 ^ n) ^ 2 < ((Finset.univ.filter fun p : Qubits n × Qubits n =>
          d g p.1 * d g (xr p.1 p.2) = d a p.1 * d a (xr p.1 p.2)).card : ℝ) with hgood
      -- a bad seed rarely explains all the samples
      have hbad : ∀ g, ¬good g → ∑ o, (if ∀ k, cons g (o k) then wt o else 0) ≤ (3 / 4) ^ N := by
        intro g hg
        have h1 : ∀ o : Fin N → Qubits n × Qubits n × Bool,
            (if ∀ k, cons g (o k) then wt o else 0) =
              ∏ k, (if cons g (o k) then Pr (fun x => ψ x) (o k) else 0) := by
          intro o
          split_ifs with h
          · exact Finset.prod_congr rfl fun k _ => (if_pos (h k)).symm
          · push Not at h
            obtain ⟨k, hk⟩ := h
            exact (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)).symm
        simp only [h1]
        rw [← Fintype.sum_pow (fun q => if cons g q then Pr (fun x => ψ x) q else 0)]
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun q _ => by
          split_ifs
          exacts [Pr_nonneg _ _, le_rfl]) ?_ _
        have h2 : ∀ h x : Qubits n,
            ∑ b : Bool, (if cons g (h, x, b) then Pr (fun x => ψ x) (h, x, b) else 0) =
              if d g x * d g (xr x h) = d a x * d a (xr x h) then (((2 : ℝ) ^ n)⁻¹) ^ 2
              else 0 := by
          intro h x
          simp only [hPr, hcons, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
            pow_one, pow_zero]
          rcases hdpm a x with h1 | h1 <;> rcases hdpm a (xr x h) with h3 | h3 <;>
            rcases hdpm g x with h4 | h4 <;> rcases hdpm g (xr x h) with h5 | h5 <;>
            rw [h1, h3, h4, h5] <;> norm_num
        simp only [Fintype.sum_prod_type, h2]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type' (f := fun x h : Qubits n =>
          if d g x * d g (xr x h) = d a x * d a (xr x h) then (((2 : ℝ) ^ n)⁻¹) ^ 2 else 0),
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (not_lt.mp hg) (sq_nonneg _)).trans (le_of_eq ?_)
        have : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp
      -- pointwise lower bound
      have hpt : ∀ o, wt o * (1 / 2) -
          ∑ g, (if ¬good g then (if ∀ k, cons g (o k) then wt o else 0) else 0) * (1 / 2) ≤
          wt o * (dec o).elim 0 (fun g => ‖inner ℂ (φ g) ψ‖ ^ 2) := by
        intro o
        have hel : 0 ≤ (dec o).elim 0 (fun g => ‖inner ℂ (φ g) ψ‖ ^ 2) := by
          cases dec o with
          | none => exact le_rfl
          | some g => exact sq_nonneg _
        have hterm : ∀ g, 0 ≤ (if ¬good g then (if ∀ k, cons g (o k) then wt o else 0) else 0) *
            (1 / 2 : ℝ) := by
          intro g
          refine mul_nonneg ?_ (by norm_num)
          split_ifs
          all_goals first | exact hwt0 o | exact le_rfl
        have hsum0 := Finset.sum_nonneg (s := Finset.univ) fun g _ => hterm g
        by_cases h0 : wt o = 0
        · rw [h0, zero_mul, zero_mul]
          rw [h0] at hsum0
          linarith
        have hca : ∀ k, cons a (o k) := by
          intro k
          by_contra h
          apply h0
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hPr, if_neg h])
        have hex : ∃ g : Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool, ∀ k, cons g (o k) :=
          ⟨a, hca⟩
        obtain ⟨g, hg1, hg2⟩ : ∃ g, dec o = some g ∧ ∀ k, cons g (o k) := by
          simp only [hcons, hddef, xr] at hex ⊢
          exact hdec o hex
        rw [hg1]
        show _ ≤ wt o * ‖inner ℂ (φ g) ψ‖ ^ 2
        by_cases hgg : good g
        · have hfid : (1 / 2 : ℝ) ≤ ‖inner ℂ (φ g) ψ‖ ^ 2 := by
            have h1 : inner ℂ (φ g) ψ = (∑ x, d g x * d a x) * ((2 : ℂ) ^ n)⁻¹ := by
              rw [PiLp.inner_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [RCLike.inner_apply, hψ, hφx, hφx, map_mul, hdconj, halconj, ← halsq]
              ring
            rw [h1]
            exact fidelity (d a) (d g) (hdpm a) (hdpm g) hgg
          have := mul_le_mul_of_nonneg_left hfid (hwt0 o)
          linarith
        · have h2 : wt o * (1 / 2) ≤ ∑ g, (if ¬good g then
              (if ∀ k, cons g (o k) then wt o else 0) else 0) * (1 / 2) := by
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun g _ => hterm g)
              (Finset.mem_univ g))
            rw [if_pos hgg, if_pos hg2]
          have := mul_nonneg (hwt0 o) (sq_nonneg ‖inner ℂ (φ g) ψ‖)
          linarith
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun o _ => hpt o
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw ψ (hφn a), Finset.sum_comm] at h1
      rw [hacc' ψ (hφn a)]
      refine le_trans ?_ h1
      have h2 : ∑ g, ∑ o, (if ¬good g then (if ∀ k, cons g (o k) then wt o else 0) else 0) *
          (1 / 2 : ℝ) ≤ 1 / 4 := by
        have h3 : ∀ g, ∑ o, (if ¬good g then (if ∀ k, cons g (o k) then wt o else 0) else 0) *
            (1 / 2 : ℝ) ≤ (3 / 4) ^ N * (1 / 2) := by
          intro g
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          by_cases hg : good g
          · simp [hg]
            positivity
          · simp only [if_pos hg]
            exact hbad g hg
        refine (Finset.sum_le_sum fun g _ => h3 g).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : Fintype.card (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) ≤
            2 ^ (12 * n * t) := by
          have hm : 3 ^ Nat.clog 3 n ≤ 3 * n := by
            have h1 := Nat.pow_pred_clog_lt_self (b := 3) (by norm_num) (x := n) (by omega)
            have h2 : 0 < Nat.clog 3 n := Nat.clog_pos (by norm_num) (by omega)
            have h3 : 3 ^ Nat.clog 3 n = 3 ^ (Nat.clog 3 n).pred * 3 := by
              rw [← pow_succ]
              congr 1
              exact (Nat.succ_pred_eq_of_pos h2).symm
            omega
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_fin, ← pow_mul]
          apply Nat.pow_le_pow_right two_pos
          calc 2 * 3 ^ Nat.clog 3 n * (2 * t) ≤ 2 * (3 * n) * (2 * t) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
            _ = 12 * n * t := by ring
        have h4 : (3 / 4 : ℝ) ^ N ≤ ((2 : ℝ) ^ (13 * (n * t)))⁻¹ := by
          have e1 : N = 32 * (n * t) := by rw [← hN]; ring
          rw [e1, pow_mul, pow_mul (2 : ℝ), ← inv_pow]
          refine pow_le_pow_left₀ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 32) ?_ _
          norm_num
        have h5 : (Fintype.card (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) : ℝ) ≤
            (2 : ℝ) ^ (12 * (n * t)) := by
          rw [← mul_assoc]
          exact_mod_cast hcard
        have h6 : (2 : ℝ) ^ (12 * (n * t)) * ((2 : ℝ) ^ (13 * (n * t)))⁻¹ ≤ 1 / 2 := by
          have e : 13 * (n * t) = 12 * (n * t) + n * t := by ring
          rw [e, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero),
            one_mul, one_div]
          exact inv_anti₀ two_pos (le_self_pow₀ one_le_two (by omega))
        have h7 := mul_le_mul h5 h4 (by positivity) (by positivity)
        have h8 := h7.trans h6
        rw [← mul_assoc]
        linarith
      linarith
  refine ⟨fun a => ?_, fun ψ hψ => ?_⟩
  · have := key.1 a
    simp only [hφ, hddef] at this
    exact this
  · have := key.2 ψ hψ
    simp only [hφ, hddef] at this
    exact this

end QuantumHMMR.Dev.T14Q
end

section
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory Polynomial
open scoped Matrix ENNReal ComplexConjugate ComplexOrder

namespace QuantumHMMR

open QuantumHMMR.Dev.T14

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable

theorem chk_theorem_1_4 :
    ∃ D : (p : ℕ × ℕ) → CopyTest p.1,
      IsUniformFamily (fun p : ℕ × ℕ => List.replicate p.1 true ++ false :: List.replicate p.2 true)
        (fun p => p.1) D ∧
      ∃ P : ℝ, ∃ k : ℕ, ∃ Cq c : ℝ, 0 < c ∧
      ∀ n : ℕ, 64 ≤ n → ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4 - 4) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ ν : Measure (QMat n), IsProbabilityMeasure ν ∧
          (∀ᵐ U ∂ν, ∃ w : ℕ, ∃ C : ConstDepthUnitary.Circuit (Fin n ⊕ Fin w),
            C.IsStandard ∧ ConstDepthUnitary.CleanlyImplements C U ∧
            (C.depth : ℝ) ≤ P * ((n : ℝ) + t + Real.log (1 / ε)) ^ k ∧
            (w : ℝ) ≤ P * ((n : ℝ) + t + Real.log (1 / ε)) ^ k) ∧
          advantage t ν (haarLaw n) ≤
            ENNReal.ofReal (2 * (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n + ε) ∧
          ((D (n, t)).K : ℝ) ≤ Cq * n * t ∧
          c ≤ (∫ U, (D (n, t)).accept (act U (uniformState (Qubits n))) ∂ν) -
            ∫ U, (D (n, t)).accept (act U (uniformState (Qubits n))) ∂haarLaw n := by
  obtain ⟨D, hD, Cq, hdist⟩ := QuantumHMMR.Dev.T14Q.distinguisher
  obtain ⟨A, kw, hwalk⟩ := QuantumHMMR.Dev.T14W.walk
  obtain ⟨cs, hsyn⟩ := QuantumHMMR.Dev.T14Y.three_qubit_synthesis
  obtain ⟨A5, k5, hphase⟩ := QuantumHMMR.Dev.T14P.phase_circuit
  refine ⟨D, hD, (cs : ℝ) * |A| * 8 ^ kw + |A5|, 2 * kw + k5, Cq, 1 / 8, by norm_num, ?_⟩
  intro n hn t ht htn ε hε hε2
  -- the phase family
  obtain ⟨d, hddef⟩ : ∃ d : (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) → Qubits n → ℂ,
      d = fun a x => (-1 : ℂ) ^
        ((((∑ j : Fin (2 * t),
              (∑ i : Fin (2 * 3 ^ Nat.clog 3 n),
                  if a j i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) *
                (∑ i : Fin n, if x i then (X : (ZMod 2)[X]) ^ (i : ℕ) else 0) ^ (j : ℕ)) %ₘ
            (X ^ (2 * 3 ^ Nat.clog 3 n) + X ^ (3 ^ Nat.clog 3 n) + 1)).coeff 0).val) := ⟨_, rfl⟩
  have hd1 : ∀ a x, ‖d a x‖ = 1 := fun a x => by simp [hddef]
  have hdsq : ∀ a x, d a x * d a x = 1 := fun a x => by
    simp only [hddef]
    rw [← mul_pow]
    simp
  have hdstar : ∀ a x, star (d a x) = d a x := fun a x => by simp [hddef]
  have hFF : ∀ a, Matrix.diagonal (d a) * Matrix.diagonal (d a) = (1 : QMat n) := fun a => by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hdsq]
  have hFu : ∀ a, Matrix.diagonal (d a) ∈ Matrix.unitaryGroup (Qubits n) ℂ := fun a => by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    have : star (d a) = d a := funext fun x => hdstar a x
    rw [this, hFF]
  -- the two walk laws
  obtain ⟨β, hβp, hβs, hβi, hβR⟩ := exists_stab_haar n
  set s : ℕ := ⌈Real.log (1 / ε)⌉₊ + 6 * n * t with hs
  have hs1 : 1 ≤ s := by
    have : 0 < 6 * n * t := Nat.mul_pos (by omega) ht
    omega
  obtain ⟨β', hβ'p, hβ'w, hβ'm⟩ := hwalk n hn t ht s hs1 β hβp hβs
      (fun V hV hVp => ⟨hβi V hV hVp, hβR V hV hVp⟩)
  have hβu : ∀ᵐ B ∂β, B ∈ Matrix.unitaryGroup (Qubits n) ℂ := hβs.mono fun _ h => h.1
  have hword : ∀ᵐ B ∂β', (B ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
      act B (plus n) = plus n) ∧
      ∃ l : List (QMat n), (l.length : ℝ) ≤ A * ((n : ℝ) + t + s) ^ kw ∧
        (∀ G ∈ l, G ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
          ∃ S : Finset (Fin n), S.card ≤ 3 ∧ Local S G) ∧ B = l.prod := by
    refine hβ'w.mono ?_
    rintro B ⟨l, hlen, hG, hB⟩
    refine ⟨?_, l, hlen, fun G hGm => ⟨(hG G hGm).1, (hG G hGm).2.2⟩, hB⟩
    have : ∀ m : List (QMat n), (∀ G ∈ m, G ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧
        act G (plus n) = plus n) →
        m.prod ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧ act m.prod (plus n) = plus n := by
      intro m
      induction m with
      | nil => exact fun _ => ⟨one_mem _, act_one' _⟩
      | cons G rest ih =>
          intro h
          obtain ⟨h1, h2⟩ := ih fun H hH => h H (List.mem_cons_of_mem _ hH)
          obtain ⟨g1, g2⟩ := h G List.mem_cons_self
          rw [List.prod_cons]
          exact ⟨mul_mem g1 h1, by rw [act_mul', h2, g2]⟩
    rw [hB]
    exact this l fun G hGm => ⟨(hG G hGm).1, (hG G hGm).2.1⟩
  have hβ'u : ∀ᵐ B ∂β', B ∈ Matrix.unitaryGroup (Qubits n) ℂ := hword.mono fun _ h => h.1.1
  set F : (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) → QMat n :=
    fun a => Matrix.diagonal (d a) with hF
  haveI hνp : IsProbabilityMeasure (mix F β') := mix_prob F β'
  haveI hν0p : IsProbabilityMeasure (mix F β) := mix_prob F β
  have hνu := mix_ae_unitary F hFF hFu β' hβ'u
  have hν0u := mix_ae_unitary F hFF hFu β hβu
  -- sizes
  set Y : ℝ := (n : ℝ) + t + Real.log (1 / ε) with hY
  have hlog : 0 ≤ Real.log (1 / ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε]
    linarith
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hY1 : 1 ≤ Y := by rw [hY]; linarith
  have hnY : (n : ℝ) ≤ Y := by rw [hY]; linarith
  have htY : (t : ℝ) ≤ Y := by rw [hY]; linarith
  have hsY : (n : ℝ) + t + s ≤ 8 * Y ^ 2 := by
    have hceil := Nat.ceil_lt_add_one hlog
    have hsR : (s : ℝ) ≤ Real.log (1 / ε) + 1 + 6 * n * t := by
      rw [hs]
      push_cast
      linarith
    have hnt : (n : ℝ) * t ≤ Y ^ 2 := by
      rw [sq]
      exact mul_le_mul hnY htY (by positivity) (by positivity)
    have hYY : Y ≤ Y ^ 2 := by nlinarith
    have : (n : ℝ) + t + Real.log (1 / ε) = Y := hY.symm
    nlinarith
  refine ⟨mix F β', hνp, ?_, ?_, ?_, ?_⟩
  · -- circuits
    apply mix_ae F hFF
    intro a
    refine hword.mono ?_
    rintro B ⟨_, l, hlen, hG, hB⟩
    obtain ⟨w, C5, h5s, h5c, h5d, h5w⟩ := hphase n hn t ht a
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨C, hCs, hCd, hCm⟩ := word_circuit cs hsyn w l hG
    have h5c' : ConstDepthUnitary.CleanlyImplements C5 (F a) := by
      simp only [hF, hddef]
      exact h5c
    have hnt5 : ((n : ℝ) + t) ^ k5 ≤ Y ^ k5 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [hY]; linarith
    have hA5 : A5 * ((n : ℝ) + t) ^ k5 ≤ |A5| * Y ^ k5 :=
      mul_le_mul (le_abs_self _) hnt5 (by positivity) (abs_nonneg _)
    have hk5 : Y ^ k5 ≤ Y ^ (2 * kw + k5) := pow_le_pow_right₀ hY1 (by omega)
    have hk3 : Y ^ (2 * kw) ≤ Y ^ (2 * kw + k5) := pow_le_pow_right₀ hY1 (by omega)
    have hlen' : (l.length : ℝ) ≤ |A| * 8 ^ kw * Y ^ (2 * kw) := by
      refine hlen.trans ?_
      have : ((n : ℝ) + t + s) ^ kw ≤ (8 * Y ^ 2) ^ kw := pow_le_pow_left₀ (by positivity) hsY _
      rw [mul_pow, ← pow_mul] at this
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self _) this (by positivity) (abs_nonneg _)
    refine ⟨w, C ++ C5, ?_, ?_, ?_, ?_⟩
    · intro L hL g hg
      rcases List.mem_append.mp hL with h | h
      · exact hCs L h g hg
      · exact h5s L h g hg
    · unfold ConstDepthUnitary.CleanlyImplements at h5c' ⊢
      rw [circuit_matrix_append, Matrix.mul_assoc, hCm, ← Matrix.mul_assoc, h5c',
        Matrix.mul_assoc, hB]
    · have hdep : ((C ++ C5).depth : ℝ) = (C.depth : ℝ) + (C5.depth : ℝ) := by
        simp [ConstDepthUnitary.Circuit.depth]
      have hCd' : (C.depth : ℝ) ≤ (cs : ℝ) * l.length := by exact_mod_cast hCd
      rw [hdep]
      have h1 : (C.depth : ℝ) ≤ (cs : ℝ) * |A| * 8 ^ kw * Y ^ (2 * kw + k5) := by
        refine hCd'.trans ?_
        have : (cs : ℝ) * l.length ≤ cs * (|A| * 8 ^ kw * Y ^ (2 * kw + k5)) := by
          refine mul_le_mul_of_nonneg_left (hlen'.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hk3 (by positivity)
        refine this.trans (le_of_eq (by ring))
      have h2 : (C5.depth : ℝ) ≤ |A5| * Y ^ (2 * kw + k5) :=
        (h5d.trans hA5).trans (mul_le_mul_of_nonneg_left hk5 (abs_nonneg _))
      rw [add_mul]
      exact add_le_add h1 h2
    · have h2 : (w : ℝ) ≤ |A5| * Y ^ (2 * kw + k5) :=
        (h5w.trans hA5).trans (mul_le_mul_of_nonneg_left hk5 (abs_nonneg _))
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact le_add_of_nonneg_left (by positivity)
  · -- design
    have hideal : advantage t (mix F β) (haarLaw n) ≤
        ENNReal.ofReal (2 * (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n) := by
      have h := QuantumHMMR.Dev.T14S.phase_haar_design n t (two_t_le hn htn) β hβs hβi hβR
      simp only [hF, hddef]
      exact h
    have h0 : (0 : ℝ) ≤ 2 * (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n := by
      have : (0 : ℝ) ≤ (t : ℝ) - 1 := by linarith
      positivity
    unfold advantage
    refine iSup_le fun alg => iSup_le fun M => iSup_le fun hM => ?_
    apply ENNReal.ofReal_le_ofReal
    have h1 : |∫ U, acceptProb alg M U ∂mix F β - ∫ U, acceptProb alg M U ∂haarLaw n| ≤
        2 * (t : ℝ) * ((t : ℝ) - 1) / 2 ^ n := by
      rw [← ENNReal.ofReal_le_ofReal_iff h0]
      refine le_trans ?_ hideal
      unfold advantage
      exact le_iSup_of_le alg (le_iSup_of_le M (le_iSup_of_le hM le_rfl))
    have h2 : |∫ U, acceptProb alg M U ∂mix F β' - ∫ U, acceptProb alg M U ∂mix F β| ≤ ε := by
      refine (accept_close alg M hM (mix F β') (mix F β) hνu hν0u (Real.exp (-(s : ℝ)))
        (Real.exp_nonneg _) ?_).trans ?_
      · exact moment_mix_close d hd1 hFu β β' hβu hβ'u t _ hβ'm
      · rw [hs]
        exact walk_error n t ε hε
    have h3 := abs_sub_le (∫ U, acceptProb alg M U ∂mix F β') (∫ U, acceptProb alg M U ∂mix F β)
      (∫ U, acceptProb alg M U ∂haarLaw n)
    linarith
  · exact (hdist n hn t ht htn).1
  · -- distinguisher
    have hg := continuous_accept (D (n, t))
    have hunit : ∀ U ∈ Matrix.unitaryGroup (Qubits n) ℂ, ‖act U (plus n)‖ = 1 := by
      intro U hU
      have h1 : ‖plus n‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have : ∑ i, ‖(plus n) i‖ ^ 2 = 1 := by
          show ∑ _i : Qubits n, ‖((Real.sqrt (Fintype.card (Qubits n)))⁻¹ : ℂ)‖ ^ 2 = 1
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        rw [this, Real.sqrt_one]
      have h2 : ‖act U (plus n)‖ ^ 2 = ‖plus n‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact QuantumHMMR.Dev.L41.nsq_unitary hU (WithLp.ofLp (plus n))
      rw [h1, one_pow] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
    obtain ⟨_, hphaseacc, hsound⟩ := hdist n hn t ht htn
    obtain ⟨hhp, hhu, _⟩ := QuantumHMMR.Dev.T14S.haar_facts n
    have hHaar : ∫ U, (D (n, t)).accept (act U (plus n)) ∂haarLaw n ≤ 1 / 8 := by
      refine QuantumHMMR.Dev.T14H.haar_accept (n := n) t ht hn htn
        (fun a => act (F a) (plus n)) (fun a => hunit _ (hFu a)) ?_ _
        (integrable_of_unitary _ hhu _ hg) (fun U hU => ?_)
      · have hm : 3 ^ Nat.clog 3 n ≤ 3 * n := by
          have h1 := Nat.pow_pred_clog_lt_self (b := 3) (by norm_num) (x := n) (by omega)
          have h2 : 0 < Nat.clog 3 n := Nat.clog_pos (by norm_num) (by omega)
          have h3 : 3 ^ Nat.clog 3 n = 3 ^ (Nat.clog 3 n).pred * 3 := by
            rw [← pow_succ]
            congr 1
            exact (Nat.succ_pred_eq_of_pos h2).symm
          omega
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_fin, ← pow_mul]
        apply Nat.pow_le_pow_right two_pos
        calc 2 * 3 ^ Nat.clog 3 n * (2 * t) ≤ 2 * (3 * n) * (2 * t) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
          _ = 12 * n * t := by ring
      · obtain ⟨a, ha⟩ := hsound (act U (plus n)) (hunit U hU)
        refine ⟨a, ?_⟩
        unfold QuantumHMMR.Dev.T14H.ov
        simp only [hF, hddef]
        exact ha
    have hacc : ∀ a, (1 / 8 : ℝ) ≤ (D (n, t)).accept (act (F a) (plus n)) -
        ∫ U, (D (n, t)).accept (act U (plus n)) ∂haarLaw n := by
      intro a
      have h1 : (1 / 4 : ℝ) ≤ (D (n, t)).accept (act (F a) (plus n)) := by
        simp only [hF, hddef]
        exact hphaseacc a
      linarith
    rw [mix_integral F hFu β' hβ'u _ hg]
    have heq : ∀ a, ∫ B, (D (n, t)).accept (act (F a * B) (plus n)) ∂β' =
        (D (n, t)).accept (act (F a) (plus n)) := by
      intro a
      have : ∀ᵐ B ∂β', (D (n, t)).accept (act (F a * B) (plus n)) =
          (D (n, t)).accept (act (F a) (plus n)) := by
        refine hword.mono fun B hB => ?_
        rw [act_mul', hB.1.2]
      rw [integral_congr_ae this, integral_const]
      simp
    simp only [heq]
    set H := ∫ U, (D (n, t)).accept (act U (plus n)) ∂haarLaw n with hH
    have hcard : (0 : ℝ) < Fintype.card (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) := by
      exact_mod_cast Fintype.card_pos
    have hsum : (Fintype.card (Fin (2 * t) → Fin (2 * 3 ^ Nat.clog 3 n) → Bool) : ℝ) * (1 / 8 + H) ≤
        ∑ a, (D (n, t)).accept (act (F a) (plus n)) := by
      have := Finset.card_nsmul_le_sum Finset.univ
        (fun a => (D (n, t)).accept (act (F a) (plus n))) (1 / 8 + H)
        (fun a _ => by linarith [hacc a])
      rw [nsmul_eq_mul, Finset.card_univ] at this
      exact this
    have := (le_inv_mul_iff₀ hcard).mpr hsum
    show (1 / 8 : ℝ) ≤ _ - H
    linarith

end QuantumHMMR
end

theorem solution : type_of% @QuantumHMMR.chk_theorem_1_4 := @QuantumHMMR.chk_theorem_1_4
