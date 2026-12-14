-- Prove2me | solution 1 for BeyondKappaQLS.proposition_13
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T14:11:34.949241+00:00
-- url     : https://prove2.me/submissions/f86b6f67-ba1b-4af4-a1b0-fab00689aafe

import Mathlib
import Definitions.hex_30.hex_2e.Def_BeyondKappaQLS_SVD
import Definitions.hex_ae.hex_92.Def_BeyondKappaQLS_LCU

open Matrix BeyondKappaQLS
set_option maxHeartbeats 800000

noncomputable section

private def vp_bd {K h : Type} [DecidableEq K] (M : K → Matrix h h ℂ) :
    Matrix (K × h) (K × h) ℂ := Matrix.of fun p q =>
  if p.1 = q.1 then M p.1 p.2 q.2 else 0

private theorem vp_bd_mul {K h : Type} [Fintype K] [DecidableEq K] [Fintype h]
    (A B : K → Matrix h h ℂ) :
    vp_bd A * vp_bd B = vp_bd (fun k => A k * B k) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [vp_bd, Matrix.of_apply, Matrix.mul_apply, Prod.fst, Prod.snd]
  by_cases hij : i = j
  · subst j
    simp [ite_mul, mul_ite, eq_comm (a := i)]
  · simp [ite_mul, mul_ite, eq_comm (a := i), hij, Ne.symm hij]

private theorem vp_bd_one {K h : Type} [DecidableEq K] [DecidableEq h] :
    vp_bd (fun _ : K => (1 : Matrix h h ℂ)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [vp_bd, Matrix.one_apply, Prod.ext_iff, ite_and]

private theorem vp_bd_star {K h : Type} [DecidableEq K] (A : K → Matrix h h ℂ) :
    (vp_bd A)ᴴ = vp_bd (fun k => (A k)ᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i=j
  · subst j; simp [vp_bd, Matrix.conjTranspose_apply]
  · simp [vp_bd, Matrix.conjTranspose_apply, hij, Ne.symm hij]

private theorem vp_block_bd {K h : Type} [Fintype K] [DecidableEq K] [Fintype h] [DecidableEq h]
    (ψ : K → ℂ) (A : K → Matrix h h ℂ) :
    blockOf ψ (vp_bd A) = ∑ k, (star (ψ k) * ψ k) • A k := by
  ext i j
  simp [blockOf, vp_bd, mul_ite, ite_mul, mul_assoc, mul_left_comm, Matrix.sum_apply, mul_comm]

private def vp_diagSign {K h : Type} [DecidableEq h] (act : K → Bool) (S : Finset h)
    (flip : Bool) (k : K) : Matrix h h ℂ :=
  Matrix.diagonal fun i =>
    if act k then (if (decide (i ∈ S) == flip) then (1:ℂ) else -1) else 1

private theorem vp_diagSign_eq {K h : Type} [DecidableEq h] (act : K → Bool)
    (S : Finset h) (flip : Bool) (k : K) :
    vp_diagSign act S flip k =
      if act k then (if flip then (2:ℂ) • coordProj S - 1 else 1 - (2:ℂ) • coordProj S)
      else 1 := by
  ext i j
  by_cases hik : i=j <;> by_cases hs : i ∈ S <;> cases flip <;> cases h : act k <;>
    simp_all [vp_diagSign, coordProj, Matrix.one_apply] <;> norm_num

private theorem vp_diagSign_unitary {K h : Type} [Fintype K] [DecidableEq K]
    [Fintype h] [DecidableEq h] (act : K → Bool) (S : Finset h) (flip : Bool) :
    vp_bd (vp_diagSign act S flip) ∈ unitaryGroup (K×h) ℂ := by
  let M := vp_bd (vp_diagSign act S flip)
  have hB (k : K) : (vp_diagSign act S flip k)ᴴ * vp_diagSign act S flip k = 1 := by
    unfold vp_diagSign
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases h : act k <;> by_cases hS : decide (i ∈ S) = flip <;> simp [h,hS]
  have hC (k : K) : vp_diagSign act S flip k * (vp_diagSign act S flip k)ᴴ = 1 := by
    unfold vp_diagSign
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases h : act k <;> by_cases hS : decide (i ∈ S) = flip <;> simp [h,hS]
  change star M * M = 1 ∧ M * star M = 1
  change (vp_bd _)ᴴ * vp_bd _ = 1 ∧ vp_bd _ * (vp_bd _)ᴴ = 1
  rw [vp_bd_star, vp_bd_mul, vp_bd_mul]
  simp only [hB,hC,vp_bd_one,and_self]

private theorem vp_foldl_initial {K h : Type} [Fintype K] [DecidableEq K]
    [Fintype h] [DecidableEq h] (U : Fin 2 → Matrix h h ℂ) (l : List (LStep K h))
    (A : Matrix (K×h) (K×h) ℂ) :
    l.foldl (fun M s => s.toMatrix U * M) A = evalLSteps l U * A := by
  induction l generalizing A with
  | nil => simp [evalLSteps]
  | cons s l ih =>
    change l.foldl (fun M s => s.toMatrix U * M) (s.toMatrix U * A) =
      (l.foldl (fun M s => s.toMatrix U * M) (s.toMatrix U * 1)) * A
    rw [ih, ih, Matrix.mul_one, Matrix.mul_assoc]

private theorem vp_eval_append {K h : Type} [Fintype K] [DecidableEq K] [Fintype h] [DecidableEq h]
    (U : Fin 2 → Matrix h h ℂ) (l r : List (LStep K h)) :
    evalLSteps (l ++ r) U = evalLSteps r U * evalLSteps l U := by
  unfold evalLSteps
  rw [List.foldl_append, vp_foldl_initial, evalLSteps]

private def vp_control_reflection {K h : Type} [Fintype K] [DecidableEq K] [Fintype h] [DecidableEq h]
    (j : Fin 2) (S : Finset h) (act : K → Bool) (flip : Bool) : List (LStep K h) :=
  [.call j true, .gate (vp_bd (vp_diagSign act S flip)), .call j false]

private theorem vp_eval_reflection {K h : Type} [Fintype K] [DecidableEq K] [Fintype h] [DecidableEq h]
    (U : Fin 2 → Matrix h h ℂ) (j : Fin 2) (S : Finset h) (act : K → Bool) (flip : Bool) :
    evalLSteps (vp_control_reflection j S act flip) U =
      vp_bd (fun k => U j * vp_diagSign act S flip k * (U j)ᴴ) := by
  change (vp_bd (fun _ : K => U j)) * (vp_bd (vp_diagSign act S flip) *
    (vp_bd (fun _ : K => (U j)ᴴ) * 1)) = _
  rw [Matrix.mul_one, vp_bd_mul, vp_bd_mul]
  simp only [Matrix.mul_assoc]

private theorem vp_num_control_reflection {K h : Type} [Fintype K] [DecidableEq K] [Fintype h]
    [DecidableEq h] (j : Fin 2) (S : Finset h) (act : K → Bool) (flip : Bool) (q : Fin 2)
    (a : Bool) :
    numCalls (vp_control_reflection j S act flip) q a = if j=q then 1 else 0 := by
  cases a <;> by_cases h : j=q <;> simp [numCalls, vp_control_reflection, LStep.isCall, h]

private def vp_lcu_dist (m : ℕ) (k : Fin (2*m+1)) : ℕ :=
  if k.val < m then m-k.val else k.val-m

private def vp_lcu_layer {h : Type} [Fintype h] [DecidableEq h]
    (S₀ S₁ : Finset h) (m j : ℕ) : List (LStep (Fin (2*m+1)) h) :=
  vp_control_reflection 0 S₀ (fun k => decide (j < vp_lcu_dist m k ∧ k.val < m)) true ++
  vp_control_reflection 1 S₁ (fun k => decide (j < vp_lcu_dist m k)) false ++
  vp_control_reflection 0 S₀ (fun k => decide (j < vp_lcu_dist m k ∧ ¬ k.val < m)) true

private def vp_lcu_program {h : Type} [Fintype h] [DecidableEq h]
    (S₀ S₁ : Finset h) (m : ℕ) : ℕ → List (LStep (Fin (2*m+1)) h)
  | 0 => []
  | j+1 => vp_lcu_program S₀ S₁ m j ++ vp_lcu_layer S₀ S₁ m j

private theorem vp_lcu_proj_adj {h : Type} [Fintype h] [DecidableEq h]
    (U : Matrix h h ℂ) (S : Finset h) : (isoProj U S)ᴴ = isoProj U S := by
  have h : (coordProj S : Matrix h h ℂ)ᴴ = coordProj S := by
    unfold coordProj
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i∈S <;> simp [hi]
  simp only [isoProj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h,
    Matrix.mul_assoc]

private theorem vp_conj_diagSign {K h : Type} [DecidableEq h] [Fintype h]
    (U : Matrix h h ℂ) (hU : U*Uᴴ=1) (S : Finset h)
    (act : K → Bool) (flip : Bool) (k : K) :
    U * vp_diagSign act S flip k * Uᴴ =
      if act k then (if flip then (2:ℂ) • isoProj U S - 1 else 1 - (2:ℂ) • isoProj U S)
      else 1 := by
  rw [vp_diagSign_eq]
  by_cases h : act k <;> cases flip <;>
    simp [h, isoProj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hU]

private theorem vp_eval_lcu_layer {h : Type} [Fintype h] [DecidableEq h] (U : Fin 2 → Matrix h h ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1) (S₀ S₁ : Finset h) (m j : ℕ) :
    let W := walkOp (isoProj (U 0) S₀) (isoProj (U 1) S₁)
    evalLSteps (vp_lcu_layer S₀ S₁ m j) U = vp_bd (fun k =>
      if j < vp_lcu_dist m k then (if k.val < m then Wᴴ else W) else 1) := by
  dsimp only
  rw [vp_lcu_layer, vp_eval_append, vp_eval_append,
    vp_eval_reflection, vp_eval_reflection, vp_eval_reflection, vp_bd_mul, vp_bd_mul]
  congr 1
  funext k
  rw [vp_conj_diagSign _ (hU 0), vp_conj_diagSign _ (hU 1), vp_conj_diagSign _ (hU 0)]
  have hs₀ : ((2:ℂ) • isoProj (U 0) S₀ - 1)ᴴ = (2:ℂ) • isoProj (U 0) S₀ - 1 := by
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, vp_lcu_proj_adj]
  have hs₁ : (1 - (2:ℂ) • isoProj (U 1) S₁)ᴴ = 1 - (2:ℂ) • isoProj (U 1) S₁ := by
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, vp_lcu_proj_adj]
  by_cases h : j < vp_lcu_dist m k <;> by_cases h' : k.val < m <;>
    simp [h,h',walkOp,Matrix.mul_assoc,Matrix.conjTranspose_mul,hs₀,hs₁]

private theorem vp_eval_lcu_program {h : Type} [Fintype h] [DecidableEq h] (U : Fin 2 → Matrix h h ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1) (S₀ S₁ : Finset h) (m n : ℕ) :
    let W := walkOp (isoProj (U 0) S₀) (isoProj (U 1) S₁)
    evalLSteps (vp_lcu_program S₀ S₁ m n) U = vp_bd (fun k =>
      (if k.val < m then Wᴴ else W) ^ min n (vp_lcu_dist m k)) := by
  dsimp only
  induction n with
  | zero => simp [vp_lcu_program, evalLSteps, vp_bd_one]
  | succ n ih =>
    rw [vp_lcu_program, vp_eval_append, vp_eval_lcu_layer U hU, ih, vp_bd_mul]
    congr 1
    funext k
    by_cases hs : n < vp_lcu_dist m k
    · rw [if_pos hs, min_eq_left (Nat.le_of_lt_succ (by omega : n < vp_lcu_dist m k + 1)),
        min_eq_left (by omega : n+1 ≤ vp_lcu_dist m k), pow_succ']
    · rw [if_neg hs, Matrix.one_mul, min_eq_right (by omega : vp_lcu_dist m k ≤ n),
        min_eq_right (by omega : vp_lcu_dist m k ≤ n+1)]

private theorem vp_lcu_count {h : Type} [Fintype h] [DecidableEq h]
    (S₀ S₁ : Finset h) (m n : ℕ) (q : Fin 2) (adj : Bool) :
    numCalls (vp_lcu_program S₀ S₁ m n) q adj =
      n * ((if (0:Fin 2)=q then 1 else 0) + (if (1:Fin 2)=q then 1 else 0) + (if (0:Fin 2)=q then 1 else 0)) := by
  induction n with
  | zero => simp [vp_lcu_program,numCalls]
  | succ n ih =>
    have happ (l r : List (LStep (Fin (2*m+1)) h)) :
        numCalls (l++r) q adj = numCalls l q adj + numCalls r q adj :=
      List.countP_append
    rw [vp_lcu_program, happ, ih]
    simp only [vp_lcu_layer, happ, vp_num_control_reflection]
    ring

private theorem vp_lcu_gate_control {K h : Type} [Fintype K] [DecidableEq K] [Fintype h]
    [DecidableEq h] (j : Fin 2) (S : Finset h) (act : K → Bool) (flip : Bool)
    (V : Matrix (K×h) (K×h) ℂ) :
    LStep.gate V ∈ vp_control_reflection j S act flip → V ∈ unitaryGroup (K×h) ℂ := by
  intro hv
  have he : V = vp_bd (vp_diagSign act S flip) := by
    simpa [vp_control_reflection] using hv
  rw [he]
  exact vp_diagSign_unitary act S flip

private theorem vp_lcu_gate_program {h : Type} [Fintype h] [DecidableEq h]
    (S₀ S₁ : Finset h) (m n : ℕ) (V : Matrix (Fin (2*m+1) × h) (Fin (2*m+1) × h) ℂ) :
    LStep.gate V ∈ vp_lcu_program S₀ S₁ m n → V ∈ unitaryGroup (Fin (2*m+1)×h) ℂ := by
  induction n with
  | zero => simp [vp_lcu_program]
  | succ n ih =>
    intro hg
    simp only [vp_lcu_program, vp_lcu_layer, List.mem_append] at hg
    rcases hg with hn | hl
    · exact ih hn
    · rcases hl with hfirst | h₂
      · rcases hfirst with h₀ | h₁
        · exact vp_lcu_gate_control _ _ _ _ V h₀
        · exact vp_lcu_gate_control _ _ _ _ V h₁
      · exact vp_lcu_gate_control _ _ _ _ V h₂

private theorem vp_coord_proj_idem {h : Type} [Fintype h] [DecidableEq h] (S : Finset h) :
    (coordProj S : Matrix h h ℂ) * coordProj S = coordProj S := by
  unfold coordProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i∈S <;> simp [hi]

private theorem vp_lcu_proj {h : Type} [Fintype h] [DecidableEq h] (U : Matrix h h ℂ)
    (hU : Uᴴ * U = 1) (S : Finset h) : IsStarProjection (isoProj U S) := by
  refine ⟨?_, vp_lcu_proj_adj U S⟩
  change isoProj U S * isoProj U S = isoProj U S
  calc
    _ = U * coordProj S * (Uᴴ*U) * coordProj S * Uᴴ := by simp [isoProj, Matrix.mul_assoc]
    _ = _ := by
      rw [hU,Matrix.mul_one,Matrix.mul_assoc U, vp_coord_proj_idem]
      rfl

private theorem vp_lcu_walk_unitary {h : Type} [Fintype h] [DecidableEq h]
    (P Q : Matrix h h ℂ) (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    walkOp P Q ∈ unitary (Matrix h h ℂ) := by
  have h₀ : ((2:ℂ) • P - 1) ∈ unitary (Matrix h h ℂ) := by
    simpa only [two_smul,two_mul] using hP.two_mul_sub_one_mem_unitary
  let R := (2:ℂ) • Q - 1
  have h₁ : R ∈ unitary (Matrix h h ℂ) := by
    simpa only [R,two_smul,two_mul] using hQ.two_mul_sub_one_mem_unitary
  have h₂ : (1 - (2:ℂ) • Q) ∈ unitary (Matrix h h ℂ) := by
    rw [show 1-(2:ℂ) • Q = -R from (neg_sub _ _).symm]
    exact (-(⟨R,h₁⟩ : unitary (Matrix h h ℂ))).prop
  exact (unitary _).mul_mem h₀ h₂

private theorem vp_lcu_unitary_inv {h : Type} [Fintype h] [DecidableEq h]
    (W : Matrix h h ℂ) (hw : W ∈ unitary (Matrix h h ℂ)) : Wᴴ = W⁻¹ := by
  let u := Unitary.toUnits (⟨W,hw⟩ : unitary (Matrix h h ℂ))
  rw [Matrix.nonsing_inv_eq_ringInverse, show W = (u : Matrix h h ℂ) from rfl, Ring.inverse_unit]
  rfl

private theorem vp_lcu_sum_int {h : Type} [Fintype h] [DecidableEq h] (W : Matrix h h ℂ) (m : ℕ) :
    (∑ i : Fin (2*m+1), W ^ ((i.val:ℤ)-(m:ℤ))) =
      ∑ i ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), W ^ i := by
  refine Finset.sum_bij (fun i _ => (i.val:ℤ)-(m:ℤ)) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ hij
    apply Fin.ext
    omega
  · intro z hz
    rw [Finset.mem_Icc] at hz
    let i : Fin (2*m+1) := ⟨(z+(m:ℤ)).toNat, by omega⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    dsimp [i]
    omega
  · intro i _
    rfl

theorem solution (h : Type) [Fintype h] [DecidableEq h] (S₀ S₁ : Finset h) (m : ℕ) :
    ∃ (k : ℕ) (ψ : Fin k → ℂ) (steps : List (LStep (Fin k) h)),
      vnorm ψ = 1 ∧
      (∀ s ∈ steps, ∀ V, s = LStep.gate V → V ∈ unitaryGroup (Fin k × h) ℂ) ∧
      numCalls steps 1 false = m ∧ numCalls steps 1 true = m ∧
      numCalls steps 0 false ≤ 2 * m ∧ numCalls steps 0 true ≤ 2 * m ∧
      ∀ U₀ U₁ : Matrix h h ℂ, U₀ ∈ unitaryGroup h ℂ → U₁ ∈ unitaryGroup h ℂ →
        blockOf ψ (evalLSteps steps ![U₀, U₁]) =
          dirichletOp m (walkOp (isoProj U₀ S₀) (isoProj U₁ S₁)) := by
  classical
  let d := 2*m+1
  let r := (Real.sqrt (d:ℝ))⁻¹
  let ψ : Fin d → ℂ := fun _ => (r:ℂ)
  let step := vp_lcu_program S₀ S₁ m m
  have hd : 0 < (d:ℝ) := by dsimp [d]; positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : r^2 = (d:ℝ)⁻¹ := by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt hd.le]
  have hψ : vnorm ψ = 1 := by
    have hh : vnorm ψ ^ 2 = 1 := by
      change ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin d))‖^2 = 1
      rw [EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_toLp, ψ, Complex.norm_real, Real.norm_of_nonneg hr0, hr2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hd.ne'
    have hq : vnorm ψ ^ 2 = (1:ℝ)^2 := by rwa [one_pow]
    exact (sq_eq_sq₀ (show 0 ≤ vnorm ψ from norm_nonneg _) zero_le_one).mp hq
  have hstar (i : Fin d) : star (ψ i) * ψ i = (2*m+1:ℂ)⁻¹ := by
    change star (r:ℂ) * (r:ℂ) = (2*m+1:ℂ)⁻¹
    rw [Complex.star_def,Complex.conj_ofReal,← pow_two,← Complex.ofReal_pow,hr2]
    simp [d]
  refine ⟨d,ψ,step,hψ,?_,?_,?_,?_,?_,?_⟩
  · intro s hs V hV
    subst s
    exact vp_lcu_gate_program S₀ S₁ m m V hs
  · simpa [step] using vp_lcu_count S₀ S₁ m m 1 false
  · simpa [step] using vp_lcu_count S₀ S₁ m m 1 true
  · have h := vp_lcu_count S₀ S₁ m m 0 false
    simp [step] at h ⊢
    omega
  · have h := vp_lcu_count S₀ S₁ m m 0 true
    simp [step] at h ⊢
    omega
  · intro U₀ U₁ h₀ h₁
    let U : Fin 2 → Matrix h h ℂ := ![U₀,U₁]
    have hu (j : Fin 2) : U j ∈ unitary (Matrix h h ℂ) := by
      fin_cases j
      · exact h₀
      · exact h₁
    let P := isoProj (U 0) S₀
    let Q := isoProj (U 1) S₁
    let W := walkOp P Q
    have hW : W ∈ unitary (Matrix h h ℂ) :=
      vp_lcu_walk_unitary P Q (vp_lcu_proj _ (Unitary.star_mul_self_of_mem (hu 0)) S₀)
        (vp_lcu_proj _ (Unitary.star_mul_self_of_mem (hu 1)) S₁)
    have hwInv := vp_lcu_unitary_inv W hW
    have hexp (i : Fin d) :
        (if i.val < m then Wᴴ else W) ^ min m (vp_lcu_dist m i) = W ^ ((i.val:ℤ)-(m:ℤ)) := by
      have hib : i.val < 2*m+1 := i.isLt
      have hm : vp_lcu_dist m i ≤ m := by unfold vp_lcu_dist; split_ifs <;> omega
      rw [min_eq_right hm]
      by_cases hi : i.val < m
      · have h : (i.val:ℤ)-(m:ℤ) = -(↑(m-i.val):ℤ) := by omega
        rw [if_pos hi, vp_lcu_dist, if_pos hi, h, Matrix.zpow_neg_natCast, hwInv, Matrix.inv_pow']
      · have h : (i.val:ℤ)-(m:ℤ) = (↑(i.val-m):ℤ) := by omega
        rw [if_neg hi, vp_lcu_dist, if_neg hi, h, zpow_natCast]
    change blockOf ψ (evalLSteps step U) = dirichletOp m W
    rw [show evalLSteps step U =
      vp_bd (fun i : Fin d => (if i.val < m then Wᴴ else W) ^ min m (vp_lcu_dist m i)) from
        vp_eval_lcu_program U (fun j => Unitary.mul_star_self_of_mem (hu j)) S₀ S₁ m m,
      vp_block_bd]
    simp only [hstar,hexp]
    rw [← Finset.smul_sum, vp_lcu_sum_int]
    rfl
