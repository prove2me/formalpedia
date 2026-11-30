-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:56:31.573843+00:00
-- url     : https://prove2.me/submissions/2fe03a3f-bdde-477b-9f37-0a357d60f20c

import Mathlib
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_2a.hex_28.Def_ExactLearningSeparation678_Randomized_Construction
import Theorems.hex_12.hex_d8.Thm_ExactLearningSeparation678_Randomized_fact_3_3

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.QSim

open QAlgorithms

/-- A phase-query algorithm on workspace `W`: at query `i` the oracle acts as the diagonal phase
`|w⟩ ↦ (-1)^{en_i(w) ∧ c(addr_i(w))} |w⟩`. -/
structure PhaseAlg (ι W : Type) [Fintype W] [DecidableEq W] (T : ℕ) where
  start : EuclideanSpace ℂ W
  start_unit : ‖start‖ = 1
  U : Fin (T + 1) → Matrix.unitaryGroup W ℂ
  addr : Fin T → W → ι
  en : Fin T → W → Bool

/-- The phase oracle `|w⟩ ↦ (-1)^{en(w) ∧ c(addr(w))} |w⟩`. -/
noncomputable def phaseOp {ι W : Type} [Fintype W] [DecidableEq W] (addr : W → ι)
    (en : W → Bool) (c : ι → Bool) : Matrix W W ℂ :=
  Matrix.diagonal fun w => if en w && c (addr w) then -1 else 1

noncomputable def PhaseAlg.stateAt {ι W : Type} [Fintype W] [DecidableEq W] {T : ℕ}
    (P : PhaseAlg ι W T) (c : ι → Bool) : Fin (T + 1) → EuclideanSpace ℂ W :=
  Fin.induction (act (P.U 0 : Matrix W W ℂ) P.start)
    (fun i ψ => act (P.U i.succ : Matrix W W ℂ) (act (phaseOp (P.addr i) (P.en i) c) ψ))

noncomputable def PhaseAlg.finalState {ι W : Type} [Fintype W] [DecidableEq W] {T : ℕ}
    (P : PhaseAlg ι W T) (c : ι → Bool) : EuclideanSpace ℂ W :=
  P.stateAt c (Fin.last T)

section SimHelpers

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The sign `(-1)^b`. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

/-- `1/√2` as a complex number. -/
noncomputable def rr : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma rr_mul : rr * rr = 1 / 2 := by
  unfold rr
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

lemma star_rr : star rr = rr := by
  unfold rr; exact Complex.conj_ofReal _

/-- The one-qubit gate `|b'⟩ ↦ ∑_b (-1)^{b ∧ (b' ⊕ e)} |b⟩/√2`; its `false` column is `|+⟩`
for `e = false` and `|−⟩` for `e = true`. -/
noncomputable def Bm (e : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun b b' => sgn (b && xor b' e) * rr

lemma Bm_unitary (e : Bool) : Bm e * star (Bm e) = 1 := by
  ext b k
  simp only [Matrix.mul_apply, Matrix.star_apply, Bm, Matrix.of_apply, Fintype.sum_bool,
    Matrix.one_apply, star_mul', star_rr]
  have h := rr_mul
  cases e <;> cases b <;> cases k <;> simp [sgn] <;> linear_combination (2:ℂ) * h

/-- The permutation matrix of the swap `i0 ↔ a`. -/
noncomputable def Pm (i0 a : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = Equiv.swap i0 a j then 1 else 0

lemma Pm_unitary (i0 a : ι) : Pm i0 a * star (Pm i0 a) = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.star_apply, Pm, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap i0 a i)]
  · simp only [Equiv.swap_apply_self, if_true]
    by_cases h : i = k
    · subst h; simp
    · have : ¬ k = i := fun h' => h h'.symm
      simp [h, this]
  · intro j _ hj
    have : ¬ i = Equiv.swap i0 a j := by
      intro h; apply hj; rw [h, Equiv.swap_apply_self]
    simp [this]
  · simp

noncomputable def Vmat (i0 a : ι) (e : Bool) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.kronecker (Pm i0 a) (Bm e)

lemma Vmat_unitary (i0 a : ι) (e : Bool) : Vmat i0 a e * star (Vmat i0 a e) = 1 := by
  unfold Vmat Matrix.kronecker
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, Pm_unitary, Bm_unitary,
    Matrix.one_kronecker_one]

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The controlled unitary `∑_w V(addr w, en w) ⊗ |w⟩⟨w|`. -/
noncomputable def Dmat (i0 : ι) (eW : Fin n ≃ W) (a : W → ι) (e : W → Bool) :
    Matrix ((ι × Bool) × Fin n) ((ι × Bool) × Fin n) ℂ :=
  Matrix.blockDiagonal fun w => Vmat i0 (a (eW w)) (e (eW w))

lemma Dmat_unitary (i0 : ι) (eW : Fin n ≃ W) (a : W → ι) (e : W → Bool) :
    Dmat i0 eW a e ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold Dmat
  rw [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  conv_rhs => rw [← Matrix.blockDiagonal_one]
  congr 1; funext w
  rw [← Matrix.star_eq_conjTranspose, Vmat_unitary]; rfl

/-- `|i0, false⟩ ⊗ ψ`, with the workspace relabelled by `eW`. -/
noncomputable def embed (i0 : ι) (eW : Fin n ≃ W) (ψ : EuclideanSpace ℂ W) :
    EuclideanSpace ℂ ((ι × Bool) × Fin n) :=
  WithLp.toLp 2 (fun z => if z.1 = (i0, false) then WithLp.ofLp ψ (eW z.2) else 0)

lemma ofLp_act {X : Type} [Fintype X] (A : Matrix X X ℂ) (v : EuclideanSpace ℂ X) :
    WithLp.ofLp (act A v) = A.mulVec (WithLp.ofLp v) := rfl

lemma act_mul {X : Type} [Fintype X] (A B : Matrix X X ℂ) (v : EuclideanSpace ℂ X) :
    act (A * B) v = act A (act B v) := by
  apply WithLp.ofLp_injective; simp only [ofLp_act, Matrix.mulVec_mulVec]

lemma act_one {X : Type} [Fintype X] [DecidableEq X] (v : EuclideanSpace ℂ X) :
    act (1 : Matrix X X ℂ) v = v := by
  apply WithLp.ofLp_injective; simp only [ofLp_act, Matrix.one_mulVec]

lemma Dmat_embed (i0 : ι) (eW : Fin n ≃ W) (a : W → ι) (e : W → Bool) (ψ : EuclideanSpace ℂ W)
    (z : (ι × Bool) × Fin n) :
    WithLp.ofLp (act (Dmat i0 eW a e) (embed i0 eW ψ)) z =
      (if z.1.1 = a (eW z.2) then sgn (z.1.2 && e (eW z.2)) * rr else 0) *
        WithLp.ofLp ψ (eW z.2) := by
  obtain ⟨⟨i, b⟩, w⟩ := z
  simp only [ofLp_act, Matrix.mulVec, dotProduct, Dmat, embed, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single false]
  · rw [Finset.sum_eq_single w]
    · simp only [if_true, Vmat, Matrix.kronecker, Matrix.kroneckerMap_apply, Pm, Bm,
        Matrix.of_apply, Equiv.swap_apply_left]
      by_cases h : i = a (eW w) <;> simp [h]
    · intro w' _ hw'; simp [Ne.symm hw']
    · simp
  · intro b' _ hb'; simp [hb']
  · simp
  · intro i' _ hi'; simp [hi']
  · simp

lemma oracle_embed (i0 : ι) (eW : Fin n ≃ W) (a : W → ι) (e : W → Bool) (c : ι → Bool)
    (ψ : EuclideanSpace ℂ W) :
    act (Matrix.kronecker (xorOracle c) (1 : Matrix (Fin n) (Fin n) ℂ))
        (act (Dmat i0 eW a e) (embed i0 eW ψ)) =
      act (Dmat i0 eW a e) (embed i0 eW (act (phaseOp a e c) ψ)) := by
  apply WithLp.ofLp_injective
  funext z
  rw [Dmat_embed]
  obtain ⟨⟨i, b⟩, w⟩ := z
  rw [ofLp_act]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker,
    Matrix.kroneckerMap_apply, xorOracle, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single (xor b (c i))]
  · rw [Finset.sum_eq_single w]
    · rw [Dmat_embed]
      simp only [true_and, if_true, mul_one]
      rw [if_pos (by cases b <;> cases c i <;> rfl), one_mul]
      simp only [phaseOp, ofLp_act, Matrix.mulVec_diagonal]
      by_cases h : i = a (eW w)
      · subst h
        simp only [if_true]
        have : (xor b (c (a (eW w))) && e (eW w)) =
            xor (b && e (eW w)) (e (eW w) && c (a (eW w))) := by
          cases b <;> cases c (a (eW w)) <;> cases e (eW w) <;> rfl
        rw [this, sgn_xor]
        have hs : (if (e (eW w) && c (a (eW w))) = true then (-1 : ℂ) else 1) =
            sgn (e (eW w) && c (a (eW w))) := by simp [sgn]
        rw [hs]; ring
      · simp [h]
    · intro w' _ hw'; simp [Ne.symm hw']
    · simp
  · intro b' _ hb'
    have : ¬ b = b' + c i := by
      intro h; apply hb'; rw [h]; cases b' <;> cases c i <;> rfl
    simp [this]
  · simp
  · intro i' _ hi'; simp [Ne.symm hi']
  · simp

/-- Relabel a workspace matrix to `Fin n`. -/
noncomputable def relab (eW : Fin n ≃ W) (U : Matrix W W ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  U.submatrix eW eW

noncomputable def Kmat (eW : Fin n ≃ W) (U : Matrix W W ℂ) :
    Matrix ((ι × Bool) × Fin n) ((ι × Bool) × Fin n) ℂ :=
  Matrix.kronecker (1 : Matrix (ι × Bool) (ι × Bool) ℂ) (relab eW U)

lemma Kmat_unitary (eW : Fin n ≃ W) (U : Matrix W W ℂ) (hU : U ∈ Matrix.unitaryGroup W ℂ) :
    (Kmat (ι := ι) eW U) ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  unfold Kmat relab Matrix.kronecker
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hU, Matrix.submatrix_one_equiv,
    Matrix.one_kronecker_one]

lemma Kmat_embed (i0 : ι) (eW : Fin n ≃ W) (U : Matrix W W ℂ) (ψ : EuclideanSpace ℂ W) :
    act (Kmat eW U) (embed i0 eW ψ) = embed i0 eW (act U ψ) := by
  apply WithLp.ofLp_injective
  funext z
  obtain ⟨q, w⟩ := z
  simp only [ofLp_act, Matrix.mulVec, dotProduct, Kmat, relab, embed,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
  · by_cases h : q = (i0, false)
    · subst h
      simp only [if_true, one_mul]
      exact Equiv.sum_comp eW (fun x => U (eW w) x * WithLp.ofLp ψ x)
    · simp [h]
  · intro q' _ hq'; simp [Ne.symm hq']
  · simp

lemma norm_embed (i0 : ι) (eW : Fin n ≃ W) (ψ : EuclideanSpace ℂ W) :
    ‖embed i0 eW ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [embed]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (i0, false)]
  · simp only [if_true]
    exact Equiv.sum_comp eW (fun x => ‖WithLp.ofLp ψ x‖ ^ 2)
  · intro q _ hq; simp [hq]
  · simp

lemma prob_eq {X : Type} [Fintype X] [DecidableEq X] (ψ : EuclideanSpace ℂ X) (z : X) :
    prob ψ z = ‖WithLp.ofLp ψ z‖ ^ 2 := by
  unfold prob ket
  rw [EuclideanSpace.inner_single_left]; simp

end SimHelpers

/-- Every phase-query algorithm is simulated, query for query, by a standard (XOR-oracle)
query algorithm with a `Fin w` workspace; the measured distribution of the `W` register is
the same. -/
theorem PhaseAlg.simulate {ι W : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype W]
    [DecidableEq W] {T : ℕ} (P : PhaseAlg ι W T) :
    ∃ (w : ℕ) (A : QueryAlg ι Bool (Fin w) T) (proj : (ι × Bool) × Fin w → W),
      ∀ (c : ι → Bool) {β : Type} [DecidableEq β] (out : W → β) (b : β),
        A.outputProb (xorOracle c) (fun z => out (proj z)) b =
          probEvent (P.finalState c) (fun x => out x = b) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  set n := Fintype.card W
  let eW : Fin n ≃ W := (Fintype.equivFin W).symm
  let Dk : Fin (T + 1) → Matrix ((ι × Bool) × Fin n) ((ι × Bool) × Fin n) ℂ := fun k =>
    if h : k.val < T then Dmat i0 eW (P.addr ⟨k.val, h⟩) (P.en ⟨k.val, h⟩) else 1
  have hDu : ∀ k, Dk k ∈ Matrix.unitaryGroup _ ℂ := by
    intro k; simp only [Dk]; split_ifs
    · exact Dmat_unitary _ _ _ _
    · exact one_mem _
  have hDc : ∀ i : Fin T, Dk i.castSucc = Dmat i0 eW (P.addr i) (P.en i) := by
    intro i; simp [Dk, i.isLt]
  have hDl : Dk (Fin.last T) = 1 := by simp [Dk]
  let K : Fin (T + 1) → Matrix ((ι × Bool) × Fin n) ((ι × Bool) × Fin n) ℂ := fun k =>
    Kmat eW (P.U k : Matrix W W ℂ)
  have hKu : ∀ k, K k ∈ Matrix.unitaryGroup _ ℂ := fun k => Kmat_unitary _ _ (P.U k).2
  let Uq : Fin (T + 1) → Matrix ((ι × Bool) × Fin n) ((ι × Bool) × Fin n) ℂ :=
    Fin.cases (Dk 0 * K 0) (fun i => Dk i.succ * K i.succ * star (Dk i.castSucc))
  have hUu : ∀ k, Uq k ∈ Matrix.unitaryGroup _ ℂ := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact mul_mem (hDu 0) (hKu 0)
    · exact mul_mem (mul_mem (hDu _) (hKu _)) (Unitary.star_mem (hDu _))
  let A : QueryAlg ι Bool (Fin n) T :=
    { start := embed i0 eW P.start
      start_unit := by rw [norm_embed]; exact P.start_unit
      U := fun k => ⟨Uq k, hUu k⟩ }
  refine ⟨n, A, fun z => eW z.2, ?_⟩
  intro c β _ out b
  -- invariant
  have hinv : ∀ k : Fin (T + 1), A.stateAt (xorOracle c) k = act (Dk k) (embed i0 eW (P.stateAt c k)) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      simp only [QueryAlg.stateAt, PhaseAlg.stateAt, Fin.induction_zero, A, Uq, Fin.cases_zero]
      rw [act_mul, Kmat_embed]
    | succ i ih =>
      simp only [QueryAlg.stateAt, PhaseAlg.stateAt, Fin.induction_succ] at ih ⊢
      rw [ih]
      simp only [A, Uq, Fin.cases_succ]
      rw [hDc, oracle_embed, ← hDc, act_mul, act_mul, ← act_mul (star (Dk i.castSucc)),
        (Matrix.mem_unitaryGroup_iff'.mp (hDu _)), act_one, Kmat_embed]
  have hfin : A.finalState (xorOracle c) = embed i0 eW (P.finalState c) := by
    unfold QueryAlg.finalState PhaseAlg.finalState
    rw [hinv, hDl, act_one]
  unfold QueryAlg.outputProb probEvent
  rw [hfin]
  simp only [prob_eq, Finset.sum_filter, embed]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (i0, false)]
  · simp only [if_true]
    exact Equiv.sum_comp eW (fun x => if out x = b then ‖WithLp.ofLp (P.finalState c) x‖ ^ 2 else 0)
  · intro q _ hq; simp [hq]
  · simp


end ExactLearningSeparation678.QSim



open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.AA

open QAlgorithms

/-- The component of `ψ` on the basis vectors `w` with `G w = true`. -/
noncomputable def mask {W : Type} [Fintype W] (G : W → Bool) (ψ : EuclideanSpace ℂ W) :
    EuclideanSpace ℂ W :=
  WithLp.toLp 2 (fun w => if G w then WithLp.ofLp ψ w else 0)

/-- The phase flip `|w⟩ ↦ (-1)^{G w} |w⟩`. -/
noncomputable def phaseFlip {W : Type} [Fintype W] [DecidableEq W] (G : W → Bool) :
    Matrix W W ℂ :=
  Matrix.diagonal fun w => if G w then -1 else 1

/-- The reflection `2|ψ⟩⟨ψ| - I`. -/
noncomputable def reflect {W : Type} [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ W) :
    Matrix W W ℂ :=
  (2 : ℂ) • Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) - 1

lemma star_dot_self {W : Type} [Fintype W] (f : W → ℂ) :
    star f ⬝ᵥ f = ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Complex.conj_mul' (f i)

lemma star_dot_self_eq_one {W : Type} [Fintype W] (ψ : EuclideanSpace ℂ W) (hψ : ‖ψ‖ = 1) :
    star (WithLp.ofLp ψ) ⬝ᵥ WithLp.ofLp ψ = 1 := by
  rw [star_dot_self]
  have h := EuclideanSpace.norm_sq_eq ψ
  rw [hψ] at h
  have : (∑ i, ‖WithLp.ofLp ψ i‖ ^ 2 : ℝ) = 1 := by rw [← h]; norm_num
  rw [this]; simp

theorem reflect_mem_unitary {W : Type} [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ W)
    (hψ : ‖ψ‖ = 1) : reflect ψ ∈ Matrix.unitaryGroup W ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hP : star (Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) =
      Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_vecMulVec, star_star]
  have hPP : Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) *
      Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) =
      Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, star_dot_self_eq_one ψ hψ, one_smul]
  unfold reflect
  rw [star_sub, star_smul, hP, star_one]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  set P := Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, hPP, mul_one, one_mul]
  rw [mul_one, show ((2 : ℂ) * 2) = 2 + 2 by norm_num, add_smul]
  abel

theorem phaseFlip_mem_unitary {W : Type} [Fintype W] [DecidableEq W] (G : W → Bool) :
    phaseFlip G ∈ Matrix.unitaryGroup W ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold phaseFlip
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; funext w
  by_cases h : G w <;> simp [h]

/-- `∑ (α on G, β off G) ψ_w |w⟩`. -/
noncomputable def vecAB {W : Type} [Fintype W] (G : W → Bool) (ψ : EuclideanSpace ℂ W)
    (α β : ℝ) : EuclideanSpace ℂ W :=
  WithLp.toLp 2 (fun w => ((if G w then α else β : ℝ) : ℂ) * WithLp.ofLp ψ w)

lemma mask_norm_sq {W : Type} [Fintype W] (G : W → Bool) (ψ : EuclideanSpace ℂ W) :
    ‖mask G ψ‖ ^ 2 = ∑ w, (if G w then ‖WithLp.ofLp ψ w‖ ^ 2 else 0) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : G w <;> simp [mask, h]

lemma dot_weighted {W : Type} [Fintype W] (ψ : EuclideanSpace ℂ W) (k : W → ℝ) :
    star (WithLp.ofLp ψ) ⬝ᵥ (fun w => ((k w : ℝ) : ℂ) * WithLp.ofLp ψ w) =
      ((∑ w, k w * ‖WithLp.ofLp ψ w‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  have := Complex.conj_mul' (WithLp.ofLp ψ w)
  simp only [RCLike.star_def]
  rw [mul_left_comm, this]

lemma grover_step {W : Type} [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ W)
    (G : W → Bool) (α β : ℝ) :
    act (reflect ψ) (act (phaseFlip G) (vecAB G ψ α β)) =
      vecAB G ψ (α + 2 * (β * ‖mask (fun w => !G w) ψ‖ ^ 2 - α * ‖mask G ψ‖ ^ 2))
        (2 * (β * ‖mask (fun w => !G w) ψ‖ ^ 2 - α * ‖mask G ψ‖ ^ 2) - β) := by
  set γ : ℝ := β * ‖mask (fun w => !G w) ψ‖ ^ 2 - α * ‖mask G ψ‖ ^ 2 with hγ
  have hS : WithLp.ofLp (act (phaseFlip G) (vecAB G ψ α β)) =
      fun w => (((if G w then -α else β : ℝ)) : ℂ) * WithLp.ofLp ψ w := by
    funext w
    simp only [act, phaseFlip, vecAB, Matrix.mulVec_diagonal]
    by_cases h : G w <;> simp [h]
  have hdot : star (WithLp.ofLp ψ) ⬝ᵥ WithLp.ofLp (act (phaseFlip G) (vecAB G ψ α β)) =
      (γ : ℂ) := by
    rw [hS, dot_weighted]
    congr 1
    rw [hγ, mask_norm_sq, mask_norm_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : G w <;> simp [h]
  unfold act
  congr 1
  funext w
  simp only [reflect, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec]
  have hS0 : (phaseFlip G).mulVec (WithLp.ofLp (vecAB G ψ α β)) =
      fun w => (((if G w then -α else β : ℝ)) : ℂ) * WithLp.ofLp ψ w := hS
  have hdot0 : star (WithLp.ofLp ψ) ⬝ᵥ (phaseFlip G).mulVec (WithLp.ofLp (vecAB G ψ α β)) =
      (γ : ℂ) := hdot
  rw [hdot0, hS0]
  simp only [Pi.sub_apply, Pi.smul_apply, vecAB, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  by_cases h : G w <;> simp [h] <;> ring

/-- Amplitude amplification: `k` Grover iterations `R_ψ S_G` rotate `ψ` by `2kθ` in the plane
spanned by its good and bad components. -/
theorem aa_iterate {W : Type} [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ W)
    (hψ : ‖ψ‖ = 1) (G : W → Bool) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hG : ‖mask G ψ‖ = Real.sin θ) (k : ℕ) :
    (fun v => act (reflect ψ) (act (phaseFlip G) v))^[k] ψ =
      ((Real.sin ((2 * k + 1) * θ) / Real.sin θ : ℝ) : ℂ) • mask G ψ +
        ((Real.cos ((2 * k + 1) * θ) / Real.cos θ : ℝ) : ℂ) • mask (fun w => !G w) ψ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hs2 : ‖mask G ψ‖ ^ 2 = Real.sin θ ^ 2 := by rw [hG]
  have hc2 : ‖mask (fun w => !G w) ψ‖ ^ 2 = Real.cos θ ^ 2 := by
    have h1 := EuclideanSpace.norm_sq_eq ψ
    rw [hψ] at h1
    have h2 : ‖mask G ψ‖ ^ 2 + ‖mask (fun w => !G w) ψ‖ ^ 2 = 1 := by
      rw [mask_norm_sq, mask_norm_sq, ← Finset.sum_add_distrib]
      rw [one_pow] at h1; rw [h1]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : G w <;> simp [h]
    have := Real.sin_sq_add_cos_sq θ
    linarith
  have hpyth := Real.sin_sq_add_cos_sq θ
  have key : ∀ k : ℕ, (fun v => act (reflect ψ) (act (phaseFlip G) v))^[k] ψ =
      vecAB G ψ (Real.sin ((2 * k + 1) * θ) / Real.sin θ)
        (Real.cos ((2 * k + 1) * θ) / Real.cos θ) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id, CharP.cast_eq_zero, mul_zero, zero_add, one_mul,
        div_self hs.ne', div_self hc.ne']
      unfold vecAB; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, grover_step, hs2, hc2]
      set φ := (2 * (k : ℝ) + 1) * θ with hφ
      have hφ' : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = φ + θ + θ := by rw [hφ]; push_cast; ring
      rw [hφ']
      have e1 : Real.sin (φ + θ + θ) = Real.sin φ + 2 * Real.sin θ *
          (Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ) := by
        rw [Real.sin_add, Real.sin_add, Real.cos_add]
        linear_combination Real.sin φ * hpyth
      have e2 : Real.cos (φ + θ + θ) = 2 * Real.cos θ *
          (Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ) - Real.cos φ := by
        rw [Real.cos_add, Real.sin_add, Real.cos_add]
        linear_combination (-Real.cos φ) * hpyth
      congr 1
      · rw [e1]; field_simp; try ring
      · rw [e2]; field_simp; try ring
  rw [key k]
  unfold vecAB mask
  congr 1
  funext w
  by_cases h : G w <;> simp [h]

end ExactLearningSeparation678.AA



open Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ExactLearningSeparation678.Randomized.Q36G

open QAlgorithms

/-! ### Signs and characters -/

noncomputable def zsgn (x : ZMod 2) : ℂ := (-1 : ℂ) ^ x.val

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zsgn_add (x y : ZMod 2) : zsgn (x + y) = zsgn x * zsgn y := by
  unfold zsgn
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma zsgn_zero : zsgn 0 = 1 := by simp [zsgn]

lemma zsgn_one : zsgn 1 = -1 := by
  unfold zsgn; rw [ZMod.val_one]; simp

lemma zsgn_sub (x y : ZMod 2) : zsgn (x - y) = zsgn x * zsgn y := by
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, zsgn_add]

lemma zsgn_mul_self (x : ZMod 2) : zsgn x * zsgn x = 1 := by
  rw [← zsgn_add]; rcases zmod2_cases x with h | h <;> subst h
  · simp [zsgn_zero]
  · rw [show (1 : ZMod 2) + 1 = 0 by rfl, zsgn_zero]

lemma zsgn_star (x : ZMod 2) : star (zsgn x) = zsgn x := by
  unfold zsgn; simp [star_pow]

lemma norm_zsgn (x : ZMod 2) : ‖zsgn x‖ = 1 := by
  unfold zsgn; simp

lemma ite_eq_zsgn (x : ZMod 2) : (if x = 1 then (-1 : ℂ) else 1) = zsgn x := by
  rcases zmod2_cases x with h | h <;> subst h
  · rw [if_neg (by decide : ¬ ((0 : ZMod 2) = 1)) , zsgn_zero]
  · rw [if_pos rfl, zsgn_one]

lemma prod_zsgn {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, zsgn (f i) = zsgn (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [zsgn_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zsgn_add]

lemma sum_zsgn_hom {V : Type} [AddCommGroup V] [Fintype V] (φ : V →+ ZMod 2)
    (h : ∃ e, φ e ≠ 0) : ∑ x, zsgn (φ x) = 0 := by
  obtain ⟨e, he⟩ := h
  have he1 : φ e = 1 := by
    have : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    exact this _ he
  have hS : ∑ x, zsgn (φ x) = ∑ x, zsgn (φ (x + e)) :=
    (Fintype.sum_equiv (Equiv.addRight e) _ _ (fun x => rfl)).symm
  simp only [map_add, he1, zsgn_add, zsgn_one, mul_neg, mul_one, Finset.sum_neg_distrib] at hS
  have : (2 : ℂ) * ∑ x, zsgn (φ x) = 0 := by rw [two_mul]; nth_rewrite 2 [hS]; ring
  simpa using this

/-! ### Good pairings and Hadamard matrices -/

structure GoodPairing {V : Type} [AddCommGroup V] (p : V → V → ZMod 2) : Prop where
  add_left : ∀ a b x, p (a + b) x = p a x + p b x
  comm : ∀ a x, p a x = p x a
  nondeg : ∀ a, (∀ x, p a x = 0) → a = 0

section Pairing

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] {p : V → V → ZMod 2}

lemma GoodPairing.add_right (hp : GoodPairing p) (a x y : V) : p a (x + y) = p a x + p a y := by
  rw [hp.comm, hp.add_left, hp.comm x, hp.comm y]

lemma GoodPairing.sub_left (hp : GoodPairing p) (a b x : V) : p (a - b) x = p a x - p b x := by
  have h := hp.add_left (a - b) b x
  rw [sub_add_cancel] at h
  rw [h]; ring

lemma GoodPairing.zero_left (hp : GoodPairing p) (x : V) : p 0 x = 0 := by
  have h := hp.add_left 0 0 x
  rw [add_zero] at h
  have : p 0 x + p 0 x = p 0 x + 0 := by rw [← h, add_zero]
  exact (add_left_cancel this)

lemma GoodPairing.charSum (hp : GoodPairing p) (a : V) :
    ∑ x, zsgn (p a x) = if a = 0 then (Fintype.card V : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp [hp.zero_left, zsgn_zero]
  · let φ : V →+ ZMod 2 := AddMonoidHom.mk' (fun x => p a x) (hp.add_right a)
    have : ∃ e, φ e ≠ 0 := by
      by_contra hc; push Not at hc
      exact ha (hp.nondeg a hc)
    exact sum_zsgn_hom φ this

/-- Normalized Hadamard matrix of the pairing. -/
noncomputable def had (p : V → V → ZMod 2) : Matrix V V ℂ :=
  Matrix.of fun α x => ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * zsgn (p α x)

lemma sqrt_card_sq : ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹
    = ((Fintype.card V : ℂ))⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp

lemma card_ne_zero_C : ((Fintype.card V : ℂ)) ≠ 0 := by
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨0⟩
  exact_mod_cast this.ne'

/-- `∑_x (-1)^{p(α,x)} (-1)^{p(x,a)} = |V| [α = a]`. -/
lemma GoodPairing.sum_zsgn_mul (hp : GoodPairing p) (α a : V) :
    ∑ x, zsgn (p α x) * zsgn (p x a) = if α = a then (Fintype.card V : ℂ) else 0 := by
  have : ∀ x, zsgn (p α x) * zsgn (p x a) = zsgn (p (α - a) x) := by
    intro x; rw [hp.sub_left, zsgn_sub, hp.comm x a]
  simp only [this, hp.charSum, sub_eq_zero]

lemma GoodPairing.had_bv (hp : GoodPairing p) (α a : V) :
    ∑ x, had p α x * (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * zsgn (p x a)) =
      if α = a then 1 else 0 := by
  simp only [had, Matrix.of_apply]
  have : ∀ x, ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * zsgn (p α x) *
      (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * zsgn (p x a)) =
      (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹) *
        (zsgn (p α x) * zsgn (p x a)) := fun x => by ring
  simp only [this, ← Finset.mul_sum, hp.sum_zsgn_mul, sqrt_card_sq]
  split_ifs
  · exact inv_mul_cancel₀ card_ne_zero_C
  · simp

lemma GoodPairing.had_mem (hp : GoodPairing p) : had p ∈ Matrix.unitaryGroup V ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext α β
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  have : ∀ x, had p α x * star (had p β x) =
      had p α x * (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * zsgn (p x β)) := by
    intro x
    simp only [had, Matrix.of_apply, star_mul', zsgn_star, star_inv₀, Complex.star_def,
      Complex.conj_ofReal, hp.comm β x]
  simp only [this, hp.had_bv]

end Pairing


/-! ### The binary pairing on `F m` and on `Coeff m` -/

section FieldPairing

variable (m : Size)

noncomputable def dz (v w : F m) : ZMod 2 :=
  ∑ i, (binaryBasis m).repr v i * (binaryBasis m).repr w i

lemma ite_dot (v w : F m) : (if dot m v w then (-1 : ℂ) else 1) = zsgn (dz m v w) := by
  rw [← ite_eq_zsgn]
  unfold dot dz
  simp only [decide_eq_true_eq]

lemma dz_basis (γ : F m) (i : Fin (6 * m.val)) : dz m γ (binaryBasis m i) = (binaryBasis m).repr γ i := by
  simp [dz, Module.Basis.repr_self, Finsupp.single_apply]

lemma dz_good : GoodPairing (dz m) where
  add_left a b x := by
    simp only [dz, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  comm a x := by simp only [dz, mul_comm]
  nondeg a h := by
    apply (binaryBasis m).forall_coord_eq_zero_iff.1
    intro i
    rw [Module.Basis.coord_apply, ← dz_basis]
    exact h _

noncomputable def dzC (B B' : Coeff m) : ZMod 2 := ∑ j, dz m (B j) (B' j)

lemma dz_zero_right (x : F m) : dz m x 0 = 0 := by
  rw [(dz_good m).comm]; exact (dz_good m).zero_left x

lemma dzC_good : GoodPairing (dzC m) where
  add_left a b x := by
    simp only [dzC, Pi.add_apply, (dz_good m).add_left, Finset.sum_add_distrib]
  comm a x := by simp only [dzC, (dz_good m).comm]
  nondeg a h := by
    funext j
    apply (dz_good m).nondeg
    intro y
    have := h (Pi.single j y)
    simp only [dzC] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro b _ hb; simp [Pi.single_apply, hb, dz_zero_right]
    · simp

lemma card_F (m : Size) : Fintype.card (F m) = (t m) ^ 6 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 (6 * m.val) (by have := m.property; omega)]
  simp only [t]; rw [← pow_mul]; ring_nf

lemma card_Label (m : Size) : Fintype.card (Label m) = (t m) ^ 2 := by
  simp only [Label, Fintype.card_fun, ZMod.card, Fintype.card_fin, t]
  rw [← pow_mul]; ring_nf

lemma t_ge (m : Size) : 4 ≤ t m := by
  have := m.property
  simp only [t]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m.val := Nat.pow_le_pow_right (by norm_num) this

noncomputable def HF : Matrix (F m) (F m) ℂ := had (dz m)
noncomputable def HC : Matrix (Coeff m) (Coeff m) ℂ := had (dzC m)

lemma HF_mem : HF m ∈ Matrix.unitaryGroup (F m) ℂ := (dz_good m).had_mem
lemma HC_mem : HC m ∈ Matrix.unitaryGroup (Coeff m) ℂ := (dzC_good m).had_mem

abbrev Rg := F m × F m × Label m
abbrev Wk := Rg m × Bool × Coeff m

open scoped Kronecker

noncomputable def HR : Matrix (Rg m) (Rg m) ℂ := HF m ⊗ₖ (HF m ⊗ₖ (1 : Matrix (Label m) (Label m) ℂ))
noncomputable def Hfull : Matrix (Wk m) (Wk m) ℂ := HR m ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ HC m)
noncomputable def Hfin : Matrix (Wk m) (Wk m) ℂ :=
  (1 : Matrix (Rg m) (Rg m) ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ HC m)

lemma HR_mem : HR m ∈ Matrix.unitaryGroup (Rg m) ℂ :=
  Matrix.kronecker_mem_unitary (HF_mem m) (Matrix.kronecker_mem_unitary (HF_mem m) (one_mem _))
lemma Hfull_mem : Hfull m ∈ Matrix.unitaryGroup (Wk m) ℂ :=
  Matrix.kronecker_mem_unitary (HR_mem m) (Matrix.kronecker_mem_unitary (one_mem _) (HC_mem m))
lemma Hfin_mem : Hfin m ∈ Matrix.unitaryGroup (Wk m) ℂ :=
  Matrix.kronecker_mem_unitary (one_mem _) (Matrix.kronecker_mem_unitary (one_mem _) (HC_mem m))

end FieldPairing


/-! ### Vector helpers -/

section Vec

lemma vext {W : Type} [Fintype W] {u v : EuclideanSpace ℂ W}
    (h : ∀ w, WithLp.ofLp u w = WithLp.ofLp v w) : u = v :=
  WithLp.ofLp_injective 2 (funext h)

lemma act_apply {W : Type} [Fintype W] (M : Matrix W W ℂ) (v : EuclideanSpace ℂ W) (w : W) :
    WithLp.ofLp (act M v) w = ∑ w', M w w' * WithLp.ofLp v w' := by
  simp [act, Matrix.mulVec, dotProduct]

lemma act_mul' {W : Type} [Fintype W] (A B : Matrix W W ℂ) (v : EuclideanSpace ℂ W) :
    act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

lemma act_one' {W : Type} [Fintype W] [DecidableEq W] (v : EuclideanSpace ℂ W) :
    act (1 : Matrix W W ℂ) v = v := by
  simp [act]

lemma act_diag {W : Type} [Fintype W] [DecidableEq W] (d : W → ℂ) (v : EuclideanSpace ℂ W) (w : W) :
    WithLp.ofLp (act (Matrix.diagonal d) v) w = d w * WithLp.ofLp v w := by
  simp [act, Matrix.mulVec_diagonal]

open scoped Kronecker in
lemma act_kron_tensor {I J : Type} [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (u : I → ℂ) (v : J → ℂ) (i : I) (j : J) :
    WithLp.ofLp (act (A ⊗ₖ B) (WithLp.toLp 2 (fun ij : I × J => u ij.1 * v ij.2) :
      EuclideanSpace ℂ (I × J))) (i, j) =
      (∑ i', A i i' * u i') * (∑ j', B j j' * v j') := by
  rw [act_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [Matrix.kronecker_apply]; ring

lemma norm_sq_eq {W : Type} [Fintype W] (v : EuclideanSpace ℂ W) :
    ‖v‖ ^ 2 = ∑ w, ‖WithLp.ofLp v w‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]

lemma norm_eq_one_of {W : Type} [Fintype W] (v : EuclideanSpace ℂ W)
    (h : ∑ w, ‖WithLp.ofLp v w‖ ^ 2 = 1) : ‖v‖ = 1 := by
  rw [EuclideanSpace.norm_eq, h, Real.sqrt_one]

lemma prob_eq' {W : Type} [Fintype W] [DecidableEq W] (v : EuclideanSpace ℂ W) (w : W) :
    prob v w = ‖WithLp.ofLp v w‖ ^ 2 := by
  simp [prob, ket, EuclideanSpace.inner_single_left]

end Vec


/-! ### Fourier sampling of the block state -/

section Fourier

variable (m : Size)

def Lrel (α β s : F m) : Prop := ∀ x, dz m α x = dz m β (x * s)

noncomputable def shat (α β : F m) : F m :=
  if h : β ≠ 0 ∧ ∃ s', Lrel m α β s' then Classical.choose h.2 else 0

lemma dz_sub_right (a x y : F m) : dz m a (x - y) = dz m a x - dz m a y := by
  rw [(dz_good m).comm, (dz_good m).sub_left, (dz_good m).comm x, (dz_good m).comm y]

variable {m}

lemma Lrel_unique {α β s s' : F m} (hβ : β ≠ 0) (h1 : Lrel m α β s) (h2 : Lrel m α β s') :
    s = s' := by
  by_contra hne
  apply hβ
  apply (dz_good m).nondeg
  intro w
  have hd : s - s' ≠ 0 := sub_ne_zero.2 hne
  set x := w / (s - s') with hx
  have hw : x * s - x * s' = w := by rw [← mul_sub, hx, div_mul_cancel₀ _ hd]
  rw [← hw, dz_sub_right, ← h1 x, ← h2 x, sub_self]

lemma shat_eq {α β s : F m} (hβ : β ≠ 0) (h : Lrel m α β s) : shat m α β = s := by
  have hex : β ≠ 0 ∧ ∃ s', Lrel m α β s' := ⟨hβ, s, h⟩
  unfold shat
  rw [dif_pos hex]
  exact Lrel_unique hβ (Classical.choose_spec hex.2) h

lemma Lrel_zero {α s : F m} (h : Lrel m α 0 s) : α = 0 := by
  apply (dz_good m).nondeg
  intro x; rw [h x]; exact (dz_good m).zero_left _

variable (m)

noncomputable def g0 (a : Coeff m) (s : F m) (r : Rg m) : ℂ :=
  if r.2.2 = pTrunc m a (r.2.1 + r.1 * s) then ((Fintype.card (F m) : ℂ))⁻¹ else 0

noncomputable def ghat (a : Coeff m) (s : F m) (r : Rg m) : ℂ :=
  WithLp.ofLp (act (HR m) (WithLp.toLp 2 (g0 m a s) : EuclideanSpace ℂ (Rg m))) r

lemma ghat_formula (a : Coeff m) (s : F m) (α β : F m) (z : Label m) :
    ghat m a s (α, β, z) = ∑ x, ∑ c, HF m α x * HF m β c * g0 m a s (x, c, z) := by
  unfold ghat
  rw [act_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [HR, Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma HF_apply (α x : F m) : HF m α x = ((Real.sqrt (Fintype.card (F m)) : ℝ) : ℂ)⁻¹ * zsgn (dz m α x) := rfl

lemma ghat_eq_zero (a : Coeff m) (s : F m) {α β : F m} (z : Label m) (h : ¬ Lrel m α β s) :
    ghat m a s (α, β, z) = 0 := by
  rw [ghat_formula]
  set q := ((Real.sqrt (Fintype.card (F m)) : ℝ) : ℂ)⁻¹
  have key : ∀ x, ∑ c, HF m α x * HF m β c * g0 m a s (x, c, z) =
      zsgn (dz m α x + dz m β (x * s)) *
        ∑ y, q * q * zsgn (dz m β y) * (if z = pTrunc m a y then ((Fintype.card (F m) : ℂ))⁻¹ else 0) := by
    intro x
    rw [← (Equiv.subRight (x * s)).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.subRight_apply, HF_apply, g0, sub_add_cancel, dz_sub_right, zsgn_sub, zsgn_add]
    ring
  simp only [key, ← Finset.sum_mul]
  let φ : F m →+ ZMod 2 := AddMonoidHom.mk' (fun x => dz m α x + dz m β (x * s)) (by
    intro x y; simp only [add_mul, (dz_good m).add_right]; ring)
  have hne : ∃ e, φ e ≠ 0 := by
    unfold Lrel at h; push Not at h
    obtain ⟨x, hx⟩ := h
    refine ⟨x, fun h0 => hx ?_⟩
    have : dz m α x + dz m β (x * s) = 0 := h0
    have h2 := congrArg (· - dz m β (x * s)) this
    simp only [add_sub_cancel_right, zero_sub, ZMod.neg_eq_self_mod_two] at h2
    exact h2
  have := sum_zsgn_hom φ hne
  simp only [φ, AddMonoidHom.mk'_apply] at this
  rw [this, zero_mul]

lemma ghat_zero (a : Coeff m) (s : F m) (z : Label m) :
    ghat m a s (0, 0, z) = ((Fintype.card (F m) : ℂ))⁻¹ *
      ((Finset.univ.filter (fun y => pTrunc m a y = z)).card : ℂ) := by
  rw [ghat_formula]
  simp only [HF_apply, (dz_good m).zero_left, zsgn_zero, mul_one]
  have hfib : ∀ x : F m, ∑ c, g0 m a s (x, c, z) =
      ((Fintype.card (F m) : ℂ))⁻¹ * ((Finset.univ.filter (fun y => pTrunc m a y = z)).card : ℂ) := by
    intro x
    rw [← (Equiv.subRight (x * s)).sum_comp]
    simp only [Equiv.subRight_apply, g0, sub_add_cancel]
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : pTrunc m a y = z
    · simp [hy]
    · simp [hy, Ne.symm hy]
  simp only [mul_assoc, ← Finset.mul_sum, hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, sqrt_card_sq]
  have := card_ne_zero_C (V := F m)
  field_simp

lemma g0_norm (a : Coeff m) (s : F m) :
    ‖(WithLp.toLp 2 (g0 m a s) : EuclideanSpace ℂ (Rg m))‖ = 1 := by
  apply norm_eq_one_of
  rw [Fintype.sum_prod_type]
  have : ∀ x : F m, ∑ y : F m × Label m, ‖WithLp.ofLp (WithLp.toLp 2 (g0 m a s) :
      EuclideanSpace ℂ (Rg m)) (x, y)‖ ^ 2 = (Fintype.card (F m) : ℝ) * ((Fintype.card (F m) : ℝ))⁻¹ ^ 2 := by
    intro x
    rw [Fintype.sum_prod_type]
    have : ∀ c : F m, ∑ z : Label m, ‖WithLp.ofLp (WithLp.toLp 2 (g0 m a s) :
        EuclideanSpace ℂ (Rg m)) (x, c, z)‖ ^ 2 = ((Fintype.card (F m) : ℝ))⁻¹ ^ 2 := by
      intro c
      simp only [g0]
      rw [Finset.sum_eq_single (pTrunc m a (c + x * s))]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    simp [this]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card (F m) := by exact_mod_cast Fintype.card_pos
  field_simp

lemma ghat_sum_sq (a : Coeff m) (s : F m) : ∑ r, ‖ghat m a s r‖ ^ 2 = 1 := by
  have h := act_norm_of_mem_unitaryGroup (HR_mem m)
    (WithLp.toLp 2 (g0 m a s) : EuclideanSpace ℂ (Rg m))
  rw [g0_norm] at h
  have h2 := norm_sq_eq (act (HR m) (WithLp.toLp 2 (g0 m a s) : EuclideanSpace ℂ (Rg m)))
  rw [h] at h2
  unfold ghat
  linarith

end Fourier


section Mass

variable (m : Size)

lemma ghat_zero_sq (a : Coeff m) (s : F m) :
    ∑ z, ‖ghat m a s (0, 0, z)‖ ^ 2 = fourierFailure m a := by
  unfold fourierFailure
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ghat_zero, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast, card_F]
  push_cast
  have : (0 : ℝ) < (t m : ℝ) := by exact_mod_cast (by have := t_ge m; omega : 0 < t m)
  field_simp

lemma bad_le (a : Coeff m) (s : F m) :
    ∑ r ∈ Finset.univ.filter (fun r : Rg m => ¬ shat m r.1 r.2.1 = s), ‖ghat m a s r‖ ^ 2 ≤
      fourierFailure m a := by
  rw [← ghat_zero_sq, Finset.sum_filter]
  calc ∑ r : Rg m, (if ¬ shat m r.1 r.2.1 = s then ‖ghat m a s r‖ ^ 2 else 0)
      ≤ ∑ r : Rg m, (if r.1 = 0 ∧ r.2.1 = 0 then ‖ghat m a s r‖ ^ 2 else 0) := by
        apply Finset.sum_le_sum
        rintro ⟨α, β, z⟩ _
        by_cases hA : shat m α β = s
        · simp only [hA, not_true_eq_false, if_false]; split_ifs <;> positivity
        · simp only [hA, not_false_eq_true, if_true]
          by_cases hg : ghat m a s (α, β, z) = 0
          · rw [hg]; simp
          · have hL : Lrel m α β s := by
              by_contra hL; exact hg (ghat_eq_zero m a s z hL)
            have hβ : β = 0 := by
              by_contra hβ; exact hA (shat_eq hβ hL)
            subst hβ
            have hα := Lrel_zero hL
            subst hα
            simp
    _ = ∑ z, ‖ghat m a s (0, 0, z)‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : F m)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : F m)]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        · intro b _ hb; simp [hb]
        · simp

lemma good_mass (a : Coeff m) (s : F m) :
    1 - fourierFailure m a ≤
      ∑ r ∈ Finset.univ.filter (fun r : Rg m => shat m r.1 r.2.1 = s), ‖ghat m a s r‖ ^ 2 := by
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Rg m => shat m r.1 r.2.1 = s) (fun r => ‖ghat m a s r‖ ^ 2)
  rw [ghat_sum_sq] at h1
  have h2 := bad_le m a s
  linarith

lemma fourierFailure_le (a : Coeff m) : fourierFailure m a ≤ 1 / (t m : ℝ) := by
  have hfib := (fact_3_3 m a).1
  unfold fourierFailure
  have ht : (0 : ℝ) < (t m : ℝ) := by exact_mod_cast (by have := t_ge m; omega : 0 < t m)
  have hsum : ∑ z : Label m, ((Finset.univ.filter (fun y => pTrunc m a y = z)).card : ℝ) =
      (t m : ℝ) ^ 6 := by
    have := Finset.card_eq_sum_card_fiberwise (f := pTrunc m a) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, card_F] at this
    exact_mod_cast this.symm
  have hle : ∑ z : Label m, ((Finset.univ.filter (fun y => pTrunc m a y = z)).card : ℝ) ^ 2 ≤
      ∑ z : Label m, (t m : ℝ) ^ 5 * ((Finset.univ.filter (fun y => pTrunc m a y = z)).card : ℝ) := by
    apply Finset.sum_le_sum
    intro z _
    have h := hfib z
    have h' : ((Finset.univ.filter (fun y => pTrunc m a y = z)).card : ℝ) ≤ (t m : ℝ) ^ 5 := by
      exact_mod_cast h
    rw [sq]
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  rw [← Finset.mul_sum, hsum] at hle
  rw [div_le_div_iff₀ (by positivity) ht]
  calc _ ≤ (t m : ℝ) ^ 5 * (t m : ℝ) ^ 6 * (t m : ℝ) := by
        exact mul_le_mul_of_nonneg_right hle ht.le
    _ = 1 * (t m : ℝ) ^ 12 := by ring

end Mass


/-! ### Exact amplitude amplification on the blocks -/

section AmpAmp

variable (m : Size)

noncomputable def θ : ℝ := Real.pi / (4 * t m + 2)
noncomputable def σ : ℝ := t m * Real.sin (θ m)
noncomputable def κ : ℝ := Real.sqrt (1 - σ m ^ 2)
noncomputable def uc : ℝ := (Real.sqrt (Fintype.card (Rg m)))⁻¹

lemma t_pos_R : (0 : ℝ) < t m := by exact_mod_cast (by have := t_ge m; omega : 0 < t m)

lemma θ_pos : 0 < θ m := by
  unfold θ; have := t_pos_R m; have := Real.pi_pos; positivity

lemma θ_lt : θ m < Real.pi / 2 := by
  unfold θ; have := t_pos_R m; have := Real.pi_pos
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

lemma t_θ_lt_one : (t m : ℝ) * θ m < 1 := by
  unfold θ; have := t_pos_R m; have := Real.pi_lt_four
  rw [mul_div_assoc', div_lt_one (by positivity)]; nlinarith

lemma sinθ_pos : 0 < Real.sin (θ m) :=
  Real.sin_pos_of_pos_of_lt_pi (θ_pos m) (by linarith [θ_lt m, Real.pi_pos])

lemma σ_pos : 0 < σ m := by unfold σ; have := t_pos_R m; have := sinθ_pos m; positivity

lemma σ_lt_one : σ m < 1 := by
  unfold σ
  have h1 := Real.sin_lt (θ_pos m)
  have := t_pos_R m
  calc (t m : ℝ) * Real.sin (θ m) < (t m : ℝ) * θ m := mul_lt_mul_of_pos_left h1 this
    _ < 1 := t_θ_lt_one m

lemma κ_sq : κ m ^ 2 = 1 - σ m ^ 2 := by
  unfold κ; rw [Real.sq_sqrt]; nlinarith [σ_lt_one m, σ_pos m]

lemma card_Rg : Fintype.card (Rg m) = Fintype.card (F m) * Fintype.card (F m) * (t m) ^ 2 := by
  simp only [Rg, Fintype.card_prod, card_Label]; ring

lemma sqrt_card_Rg : Real.sqrt (Fintype.card (Rg m)) = (Fintype.card (F m) : ℝ) * t m := by
  rw [card_Rg]; push_cast
  rw [show ((Fintype.card (F m) : ℝ) * Fintype.card (F m) * (t m : ℝ) ^ 2) =
    ((Fintype.card (F m) : ℝ) * t m) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

lemma uc_sq : uc m ^ 2 = ((Fintype.card (Rg m) : ℝ))⁻¹ := by
  unfold uc; rw [inv_pow, Real.sq_sqrt (by positivity)]

noncomputable def init : EuclideanSpace ℂ (Wk m) :=
  WithLp.toLp 2 fun w => (uc m : ℂ) * ((if w.2.1 then σ m else κ m : ℝ) : ℂ) *
    (if w.2.2 = 0 then 1 else 0)

lemma init_norm : ‖init m‖ = 1 := by
  apply norm_eq_one_of
  simp only [init]
  rw [Fintype.sum_prod_type]
  have : ∑ ab : Bool × Coeff m, ‖(uc m : ℂ) * ((if ab.1 then σ m else κ m : ℝ) : ℂ) *
      (if ab.2 = 0 then 1 else 0)‖ ^ 2 = uc m ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.sum_eq_single (0 : Coeff m), Finset.sum_eq_single (0 : Coeff m)]
    · simp only [if_true, if_false, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs]
      have : uc m ^ 2 * σ m ^ 2 + uc m ^ 2 * κ m ^ 2 = uc m ^ 2 := by rw [κ_sq]; ring
      simpa using this
    all_goals first | (intro b _ hb; simp [hb]) | simp
  simp only [WithLp.ofLp_toLp, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uc_sq]
  have : (0 : ℝ) < Fintype.card (Rg m) := by exact_mod_cast Fintype.card_pos
  field_simp

/-- The marked set: ancilla on and `z` the marked address of block `(x, c)`. -/
noncomputable def Gm (p : Parameters m) (w : Wk m) : Bool :=
  w.2.1 && concept m p (Sum.inl w.1)

lemma concept_inl (p : Parameters m) (r : Rg m) :
    concept m p (Sum.inl r) = decide (r.2.2 = pTrunc m p.1 (r.2.1 + r.1 * p.2)) := rfl

/-- Explicit block vectors `k ∑_{x,c} |x, c, P(c+xs)⟩ ⊗ |1⟩ ⊗ |0⟩`. -/
noncomputable def blockVec (p : Parameters m) (k : ℂ) : EuclideanSpace ℂ (Wk m) :=
  WithLp.toLp 2 fun w => if w.2.1 = true ∧ w.2.2 = 0 ∧ w.1.2.2 = pTrunc m p.1 (w.1.2.1 + w.1.1 * p.2)
    then k else 0

lemma blockVec_norm_sq (p : Parameters m) (k : ℂ) :
    ‖blockVec m p k‖ ^ 2 = (Fintype.card (F m) : ℝ) * (Fintype.card (F m) : ℝ) * ‖k‖ ^ 2 := by
  rw [norm_sq_eq]
  simp only [blockVec, WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ r : Rg m, ∑ ab : Bool × Coeff m, ‖if ab.1 = true ∧ ab.2 = 0 ∧
      r.2.2 = pTrunc m p.1 (r.2.1 + r.1 * p.2) then k else 0‖ ^ 2 =
      if r.2.2 = pTrunc m p.1 (r.2.1 + r.1 * p.2) then ‖k‖ ^ 2 else 0 := by
    intro r
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.sum_eq_single (0 : Coeff m), Finset.sum_eq_single (0 : Coeff m)]
    · by_cases hr : r.2.2 = pTrunc m p.1 (r.2.1 + r.1 * p.2) <;> simp [hr]
    all_goals first | (intro b _ hb; simp [hb]) | simp
  simp only [h1]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x : F m, ∑ y : F m × Label m,
      (if y.2 = pTrunc m p.1 (y.1 + x * p.2) then ‖k‖ ^ 2 else 0) =
      (Fintype.card (F m) : ℝ) * ‖k‖ ^ 2 := by
    intro x
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma mask_eq (p : Parameters m) :
    AA.mask (Gm m p) (init m) = blockVec m p ((uc m : ℂ) * (σ m : ℂ)) := by
  apply vext; rintro ⟨r, a, B⟩
  simp only [AA.mask, init, blockVec, WithLp.ofLp_toLp]
  have hG : Gm m p (r, a, B) = (a && decide (r.2.2 = pTrunc m p.1 (r.2.1 + r.1 * p.2))) := rfl
  rw [hG]
  cases a <;> by_cases hB : B = 0 <;> by_cases hr : r.2.2 = pTrunc m p.1 (r.2.1 + r.1 * p.2) <;>
    simp [hB, hr]

lemma mask_norm (p : Parameters m) : ‖AA.mask (Gm m p) (init m)‖ = Real.sin (θ m) := by
  have hsq : ‖AA.mask (Gm m p) (init m)‖ ^ 2 = Real.sin (θ m) ^ 2 := by
    rw [mask_eq, blockVec_norm_sq, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, uc_sq, card_Rg]
    push_cast
    unfold σ
    have : (0 : ℝ) < Fintype.card (F m) := by exact_mod_cast Fintype.card_pos
    have := t_pos_R m
    field_simp
  have h0 := sinθ_pos m
  nlinarith [norm_nonneg (AA.mask (Gm m p) (init m))]

/-- The amplified block state `g ⊗ |1⟩ ⊗ |0⟩`. -/
noncomputable def good (p : Parameters m) : EuclideanSpace ℂ (Wk m) :=
  WithLp.toLp 2 fun w => if w.2.1 = true ∧ w.2.2 = 0 then g0 m p.1 p.2 w.1 else 0

noncomputable def grover (p : Parameters m) (v : EuclideanSpace ℂ (Wk m)) : EuclideanSpace ℂ (Wk m) :=
  act (AA.reflect (init m)) (act (AA.phaseFlip (Gm m p)) v)

lemma aa_result (p : Parameters m) : (grover m p)^[t m] (init m) = good m p := by
  have h := AA.aa_iterate (init m) (init_norm m) (Gm m p) (θ m) (θ_pos m) (θ_lt m) (mask_norm m p) (t m)
  have he : (2 * (t m : ℝ) + 1) * θ m = Real.pi / 2 := by
    unfold θ; have := t_pos_R m; field_simp; ring
  rw [he, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_div] at h
  unfold grover; rw [h]
  apply vext; rintro ⟨r, a, B⟩
  simp only [AA.mask, init, good, Gm, concept_inl, g0, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, Complex.ofReal_zero, zero_mul,
    add_zero]
  have hs := sinθ_pos m
  have hF : (0 : ℝ) < Fintype.card (F m) := by exact_mod_cast Fintype.card_pos
  have ht := t_pos_R m
  cases a <;> by_cases hB : B = 0 <;> by_cases hr : r.2.2 = pTrunc m p.1 (r.2.1 + r.1 * p.2) <;>
    simp [hB, hr]
  unfold uc σ
  rw [sqrt_card_Rg]
  push_cast
  have : Complex.sin (θ m : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hs.ne'
  have : ((t m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have : ((Fintype.card (F m) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
  have : ((t m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by have := t_ge m; omega : t m ≠ 0)
  field_simp

end AmpAmp


/-! ### The phase-query learner -/

section Algorithm

lemma stateAt_zero' {ι W : Type} [Fintype W] [DecidableEq W] {T : ℕ} (P : QSim.PhaseAlg ι W T)
    (c : ι → Bool) (h : 0 < T + 1) :
    P.stateAt c ⟨0, h⟩ = act (P.U 0 : Matrix W W ℂ) P.start := rfl

lemma stateAt_succ' {ι W : Type} [Fintype W] [DecidableEq W] {T : ℕ} (P : QSim.PhaseAlg ι W T)
    (c : ι → Bool) (n : ℕ) (h : n + 1 < T + 1) :
    P.stateAt c ⟨n + 1, h⟩ = act (P.U ⟨n + 1, h⟩ : Matrix W W ℂ)
      (act (QSim.phaseOp (P.addr ⟨n, by omega⟩) (P.en ⟨n, by omega⟩) c)
        (P.stateAt c ⟨n, by omega⟩)) := by
  have := Fin.induction_succ (motive := fun _ => EuclideanSpace ℂ W)
    (act (P.U 0 : Matrix W W ℂ) P.start)
    (fun i ψ => act (P.U i.succ : Matrix W W ℂ) (act (QSim.phaseOp (P.addr i) (P.en i) c) ψ))
    ⟨n, by omega⟩
  exact this

variable (m : Size)

def bvIdx (i : Fin (t m + t m)) (h : ¬ i.val < t m) : Fin (t m) :=
  ⟨i.val - t m, by have := i.isLt; omega⟩

noncomputable def alg : QSim.PhaseAlg (Domain m) (Wk m) (t m + t m) where
  start := init m
  start_unit := init_norm m
  U i := if i.val = 0 then 1 else if i.val < t m then
      ⟨AA.reflect (init m), AA.reflect_mem_unitary _ (init_norm m)⟩
    else if i.val = t m then
      ⟨Hfull m * AA.reflect (init m), mul_mem (Hfull_mem m) (AA.reflect_mem_unitary _ (init_norm m))⟩
    else if i.val < t m + t m then 1 else ⟨Hfin m, Hfin_mem m⟩
  addr i w := if h : i.val < t m then Sum.inl w.1 else
    Sum.inr (shat m w.1.1 w.1.2.1, bvIdx m i h, w.2.2 (bvIdx m i h))
  en i w := if i.val < t m then w.2.1 else true

lemma phase1 (p : Parameters m) : ∀ j (hj : j < t m),
    (alg m).stateAt (concept m p) ⟨j, by omega⟩ = (grover m p)^[j] (init m) := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [stateAt_zero']
    simp [alg, act_one']
  | succ j ih =>
    intro hj
    rw [stateAt_succ', ih (by omega), Function.iterate_succ_apply']
    have hU : ((alg m).U ⟨j + 1, by omega⟩ : Matrix (Wk m) (Wk m) ℂ) = AA.reflect (init m) := by
      simp [alg, show j + 1 < t m from hj]
    have hP : QSim.phaseOp ((alg m).addr ⟨j, by omega⟩) ((alg m).en ⟨j, by omega⟩) (concept m p) =
        AA.phaseFlip (Gm m p) := by
      unfold QSim.phaseOp AA.phaseFlip
      congr 1; funext w
      simp [alg, show j < t m by omega, Gm]
    rw [hU, hP]; rfl

noncomputable def psi1 (p : Parameters m) : EuclideanSpace ℂ (Wk m) := act (Hfull m) (good m p)

lemma phase1_end (p : Parameters m) :
    (alg m).stateAt (concept m p) ⟨t m, by omega⟩ = psi1 m p := by
  obtain ⟨n, hn⟩ : ∃ n, t m = n + 1 := ⟨t m - 1, by have := t_ge m; omega⟩
  have e : (⟨t m, by omega⟩ : Fin (t m + t m + 1)) = ⟨n + 1, by omega⟩ := Fin.ext hn
  rw [e, stateAt_succ', phase1 m p n (by omega)]
  have hU : ((alg m).U ⟨n + 1, by omega⟩ : Matrix (Wk m) (Wk m) ℂ) =
      Hfull m * AA.reflect (init m) := by
    simp [alg, show n + 1 ≠ 0 by omega, show ¬ (n + 1 < t m) by omega, show n + 1 = t m by omega,
      show t m ≠ 0 by omega]
  have hP : QSim.phaseOp ((alg m).addr ⟨n, by omega⟩) ((alg m).en ⟨n, by omega⟩) (concept m p) =
      AA.phaseFlip (Gm m p) := by
    unfold QSim.phaseOp AA.phaseFlip
    congr 1; funext w
    simp [alg, show n < t m by omega, Gm]
  rw [hU, hP, act_mul', psi1, ← aa_result m p]
  have key : (grover m p)^[t m] (init m) = grover m p ((grover m p)^[n] (init m)) := by
    rw [← Function.iterate_succ_apply' (f := grover m p)]
    exact congrArg (fun i => (grover m p)^[i] (init m)) hn
  rw [key]; rfl

noncomputable def ph (p : Parameters m) (j : Fin (t m)) (w : Wk m) : ℂ :=
  if concept m p (Sum.inr (shat m w.1.1 w.1.2.1, j, w.2.2 j)) then -1 else 1

lemma phaseOp_bv (p : Parameters m) (j : ℕ) (hj : j < t m) (v : EuclideanSpace ℂ (Wk m)) :
    act (QSim.phaseOp ((alg m).addr ⟨t m + j, by omega⟩) ((alg m).en ⟨t m + j, by omega⟩)
      (concept m p)) v = WithLp.toLp 2 (fun w => ph m p ⟨j, hj⟩ w * WithLp.ofLp v w) := by
  apply vext; intro w
  unfold QSim.phaseOp
  rw [act_diag]
  have hb : bvIdx m ⟨t m + j, by omega⟩ (by simp) = ⟨j, hj⟩ := Fin.ext (by simp [bvIdx])
  simp only [alg, show ¬ (t m + j < t m) by omega, if_false, dif_neg (show ¬ (t m + j < t m) by omega),
    hb, Bool.true_and, ph, WithLp.ofLp_toLp, dite_false]

lemma phase2 (p : Parameters m) : ∀ j (hj : j < t m),
    (alg m).stateAt (concept m p) ⟨t m + j, by omega⟩ =
      WithLp.toLp 2 (fun w => WithLp.ofLp (psi1 m p) w *
        ∏ j' : Fin (t m), (if j'.val < j then ph m p j' w else 1)) := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [show (⟨t m + 0, by omega⟩ : Fin (t m + t m + 1)) = ⟨t m, by omega⟩ from rfl, phase1_end]
    apply vext; intro w; simp
  | succ j ih =>
    intro hj
    rw [show (⟨t m + (j + 1), by omega⟩ : Fin (t m + t m + 1)) = ⟨(t m + j) + 1, by omega⟩ from rfl,
      stateAt_succ']
    have hU : ((alg m).U ⟨t m + j + 1, by omega⟩ : Matrix (Wk m) (Wk m) ℂ) = 1 := by
      simp [alg, show t m + j + 1 ≠ 0 by omega, show ¬ (t m + j + 1 < t m) by omega,
        show t m + j + 1 ≠ t m by omega, show t m + j + 1 < t m + t m by omega]
    rw [hU, act_one', phaseOp_bv m p j (by omega), ih (by omega)]
    apply vext; intro w
    simp only [WithLp.ofLp_toLp]
    have : ∀ j' : Fin (t m), (if j'.val < j + 1 then ph m p j' w else 1) =
        (if j'.val < j then ph m p j' w else 1) * (if j' = ⟨j, by omega⟩ then ph m p j' w else 1) := by
      intro j'
      by_cases h1 : j'.val < j
      · have : j' ≠ ⟨j, by omega⟩ := fun h => by rw [h] at h1; simp at h1
        simp [h1, this, show j'.val < j + 1 by omega]
      · by_cases h2 : j'.val = j
        · have : j' = ⟨j, by omega⟩ := Fin.ext h2
          simp [h1, this]
        · have : j' ≠ ⟨j, by omega⟩ := fun h => h2 (by rw [h])
          simp [h1, this, show ¬ (j'.val < j + 1) by omega]
    rw [Finset.prod_congr rfl (fun j' _ => this j'), Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring

lemma final_eq (p : Parameters m) :
    (alg m).finalState (concept m p) = act (Hfin m) (WithLp.toLp 2 (fun w =>
      WithLp.ofLp (psi1 m p) w * ∏ j' : Fin (t m), ph m p j' w)) := by
  obtain ⟨n, hn⟩ : ∃ n, t m = n + 1 := ⟨t m - 1, by have := t_ge m; omega⟩
  unfold QSim.PhaseAlg.finalState
  have e : (Fin.last (t m + t m)) = ⟨(t m + n) + 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [e, stateAt_succ']
  have hU : ((alg m).U ⟨t m + n + 1, by omega⟩ : Matrix (Wk m) (Wk m) ℂ) = Hfin m := by
    simp [alg, show t m + n + 1 ≠ 0 by omega, show ¬ (t m + n + 1 < t m) by omega,
      show t m + n + 1 ≠ t m by omega, show ¬ (t m + n + 1 < t m + t m) by omega]
  rw [hU, phaseOp_bv m p n (by omega), phase2 m p n (by omega)]
  congr 1
  apply vext; intro w
  simp only [WithLp.ofLp_toLp]
  have : ∀ j' : Fin (t m), ph m p j' w =
      (if j'.val < n then ph m p j' w else 1) * (if j' = ⟨n, by omega⟩ then ph m p j' w else 1) := by
    intro j'
    by_cases h1 : j'.val < n
    · have : j' ≠ ⟨n, by omega⟩ := fun h => by rw [h] at h1; simp at h1
      simp [h1, this]
    · have : j' = ⟨n, by omega⟩ := Fin.ext (by have := j'.isLt; simp; omega)
      simp [h1, this]
  conv_rhs => rw [Finset.prod_congr rfl (fun j' _ => this j')]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

end Algorithm


section Success

variable (m : Size)

open scoped Kronecker

lemma dzC_zero_right (B : Coeff m) : dzC m B 0 = 0 := by
  rw [(dzC_good m).comm]; exact (dzC_good m).zero_left B

lemma psi1_apply (p : Parameters m) (r : Rg m) (a : Bool) (B : Coeff m) :
    WithLp.ofLp (psi1 m p) (r, a, B) = ghat m p.1 p.2 r * ((if a = true then 1 else 0) * HC m B 0) := by
  have hg : good m p = WithLp.toLp 2 (fun ij : Rg m × (Bool × Coeff m) => g0 m p.1 p.2 ij.1 *
      (if ij.2.1 = true ∧ ij.2.2 = 0 then 1 else 0)) := by
    apply vext; rintro ⟨r', a', B'⟩
    simp only [good, WithLp.ofLp_toLp]
    split_ifs <;> simp
  unfold psi1 Hfull
  rw [hg]
  refine (act_kron_tensor (HR m) ((1 : Matrix Bool Bool ℂ) ⊗ₖ HC m) (g0 m p.1 p.2)
    (fun ab : Bool × Coeff m => if ab.1 = true ∧ ab.2 = 0 then 1 else 0) r (a, B)).trans ?_
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (0 : Coeff m), Finset.sum_eq_single (0 : Coeff m)]
  · cases a <;> simp
  all_goals first | (intro b _ hb; simp [hb]) | simp

lemma final_apply (p : Parameters m) (r : Rg m) (hr : shat m r.1 r.2.1 = p.2) :
    WithLp.ofLp ((alg m).finalState (concept m p)) (r, true, p.1) = ghat m p.1 p.2 r := by
  rw [final_eq, act_apply]
  simp only [WithLp.ofLp_toLp, Hfin, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [if_true, one_mul, Bool.false_eq_true, if_false, zero_mul, Finset.sum_const_zero,
      add_zero]
    have hph : ∀ B' : Coeff m, ∏ j' : Fin (t m), ph m p j' (r, true, B') = zsgn (dzC m B' p.1) := by
      intro B'
      unfold dzC
      rw [← prod_zsgn]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [ph, hr]
      show (if (if p.2 = p.2 then dot m (B' j) (p.1 j) else false) = true then (-1 : ℂ) else 1) = _
      rw [if_pos rfl, ite_dot]
    simp only [psi1_apply, hph, if_true, one_mul, HC, had, Matrix.of_apply, dzC_zero_right, zsgn_zero,
      mul_one]
    simp only [Bool.true_eq_false, Bool.false_eq_true, if_false, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
    have hbv := (dzC_good m).had_bv p.1 p.1
    simp only [if_true, had, Matrix.of_apply] at hbv
    rw [← mul_one (ghat m p.1 p.2 r)]
    conv_rhs => rw [← hbv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B' _ => ?_
    ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

noncomputable def outF (w : Wk m) : Domain m → Bool := concept m (w.2.2, shat m w.1.1 w.1.2.1)

lemma success (p : Parameters m) :
    1 - fourierFailure m p.1 ≤
      probEvent ((alg m).finalState (concept m p)) (fun w => outF m w = concept m p) := by
  refine le_trans (good_mass m p.1 p.2) ?_
  unfold probEvent
  let emb : Rg m ↪ Wk m := ⟨fun r => (r, true, p.1), fun r r' h => by simpa using congrArg Prod.fst h⟩
  have hsub : (Finset.univ.filter (fun r : Rg m => shat m r.1 r.2.1 = p.2)).map emb ⊆
      Finset.univ.filter (fun w => outF m w = concept m p) := by
    intro w hw
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨r, hr, rfl⟩ := hw
    show concept m (p.1, shat m r.1 r.2.1) = concept m p
    rw [hr]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by
    rw [prob_eq']; positivity))
  rw [Finset.sum_map]
  apply le_of_eq
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rw [prob_eq']
  show ‖ghat m p.1 p.2 r‖ ^ 2 = ‖WithLp.ofLp ((alg m).finalState (concept m p)) (r, true, p.1)‖ ^ 2
  rw [final_apply m p r hr]

end Success


section BV

variable (m : Size)

noncomputable def ustart : EuclideanSpace ℂ (F m) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt (Fintype.card (F m)) : ℝ) : ℂ)⁻¹

lemma ustart_norm : ‖ustart m‖ = 1 := by
  apply norm_eq_one_of
  simp only [ustart, WithLp.ofLp_toLp, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card (F m) := by exact_mod_cast Fintype.card_pos
  field_simp

noncomputable def bvAlg (s : F m) (j : Fin (t m)) : QSim.PhaseAlg (Domain m) (F m) 1 where
  start := ustart m
  start_unit := ustart_norm m
  U i := if i.val = 0 then 1 else ⟨HF m, HF_mem m⟩
  addr _ B := Sum.inr (s, j, B)
  en _ _ := true

lemma bv_prob (s : F m) (j : Fin (t m)) (a : Coeff m) :
    probEvent ((bvAlg m s j).finalState (concept m (a, s))) (fun x => x = a j) = 1 := by
  have hfin : (bvAlg m s j).finalState (concept m (a, s)) =
      WithLp.toLp 2 (fun α => if α = a j then 1 else 0) := by
    unfold QSim.PhaseAlg.finalState
    rw [show (Fin.last 1) = ⟨0 + 1, by omega⟩ from rfl, stateAt_succ', stateAt_zero']
    have hU1 : ((bvAlg m s j).U ⟨0 + 1, by omega⟩ : Matrix (F m) (F m) ℂ) = HF m := by
      simp [bvAlg]
    have hU0 : ((bvAlg m s j).U 0 : Matrix (F m) (F m) ℂ) = 1 := by simp [bvAlg]
    rw [hU1, hU0, act_one']
    apply vext; intro α
    rw [act_apply]
    simp only [QSim.phaseOp, bvAlg]
    simp only [act_diag, ustart, WithLp.ofLp_toLp, Bool.true_and]
    have hc : ∀ B : F m, (if concept m (a, s) (Sum.inr (s, j, B)) = true then (-1 : ℂ) else 1) =
        zsgn (dz m B (a j)) := by
      intro B
      show (if (if s = s then dot m B (a j) else false) = true then (-1 : ℂ) else 1) = _
      rw [if_pos rfl, ite_dot]
    simp only [hc]
    rw [← (dz_good m).had_bv α (a j)]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [HF]; ring
  rw [hfin]
  unfold probEvent
  rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.sum_singleton, prob_eq']
  simp

end BV

end ExactLearningSeparation678.Randomized.Q36G

open ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.Q36G in
theorem solution : ∃ K : ℝ, 0 < K ∧ ∀ m : Size,
    (Q m : ℝ) ≤ (K + 1) * t m ∧
    (∃ (T₀ w : ℕ) (A : QAlgorithms.QueryAlg (Domain m) Bool (Fin w) (T₀ + t m))
      (out : (Domain m × Bool) × Fin w → (Domain m → Bool)),
      (T₀ : ℝ) ≤ K * t m ∧
      ∀ p : Parameters m,
        A.outputProb (QAlgorithms.xorOracle (concept m p)) out (concept m p) ≥
          1 - 1 / (t m : ℝ)) ∧
    (∀ a : Coeff m, fourierFailure m a ≤ 1 / (t m : ℝ)) ∧
    (∀ (s : F m) (j : Fin (t m)),
      ∃ (w : ℕ) (A : QAlgorithms.QueryAlg (Domain m) Bool (Fin w) 1)
        (out : (Domain m × Bool) × Fin w → F m),
        ∀ a : Coeff m,
          A.outputProb (QAlgorithms.xorOracle (concept m (a, s))) out (a j) = 1) := by
  refine ⟨1, one_pos, fun m => ?_⟩
  have : Nonempty (Domain m) := ⟨Sum.inr (0, ⟨0, by have := t_ge m; omega⟩, 0)⟩
  obtain ⟨w, A, proj, hA⟩ := (alg m).simulate
  have hsucc : ∀ p : Parameters m,
      A.outputProb (QAlgorithms.xorOracle (concept m p)) (fun z => outF m (proj z)) (concept m p) ≥
        1 - 1 / (t m : ℝ) := by
    intro p
    rw [hA (concept m p) (outF m) (concept m p)]
    have h1 := success m p
    have h2 := fourierFailure_le m p.1
    linarith
  have ht4 : (4 : ℝ) ≤ t m := by exact_mod_cast t_ge m
  refine ⟨?_, ⟨t m, w, A, fun z => outF m (proj z), by linarith, hsucc⟩,
    fun a => fourierFailure_le m a, ?_⟩
  · have hle : Q m ≤ t m + t m := by
      unfold Q QAlgorithms.Learning.quantumExactComplexity
      apply Nat.sInf_le
      refine ⟨w, A, fun z => outF m (proj z), ?_⟩
      intro c hc
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hc
      have h := hsucc p
      have : (1 : ℝ) - 1 / (t m : ℝ) ≥ 2 / 3 := by
        rw [ge_iff_le, le_sub_iff_add_le, ← le_sub_iff_add_le']
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have : (Q m : ℝ) ≤ (t m : ℝ) + t m := by exact_mod_cast hle
    linarith
  · intro s j
    obtain ⟨w', A', proj', hA'⟩ := (bvAlg m s j).simulate
    refine ⟨w', A', fun z => proj' z, fun a => ?_⟩
    exact (hA' (concept m (a, s)) id (a j)).trans (bv_prob m s j a)
