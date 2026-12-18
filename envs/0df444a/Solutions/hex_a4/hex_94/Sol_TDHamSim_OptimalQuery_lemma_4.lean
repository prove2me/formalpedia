-- Prove2me | solution 1 for TDHamSim.OptimalQuery.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:27:00.937513+00:00
-- url     : https://prove2.me/submissions/4757a1c1-390f-41d0-ac42-67472f985d6d

import Mathlib
import Definitions.hex_d2.hex_97.Def_TDHamSim_OptimalQuery_Reuse
import Theorems.hex_eb.hex_21.Thm_TDHamSim_QueryOptimal_lemma_3

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix.Norms.L2Operator
open TDHamSim.OptimalQuery
open TDHamSim.QueryOptimal

example {ι κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ) (v : Ket κ) :
    act M v = Matrix.toEuclideanLin M v := rfl

section reuse

variable {E P : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup P] [Module ℂ P]

/-- The register state before reuse call `k`. -/
private def stK (N : ℕ) (c : ℂ) (ψ : E) (Dl : E →ₗ[ℂ] E) (Cl : P →ₗ[ℂ] E) (z : ℕ → P) (k : ℕ) :
    ReuseState N E P :=
  fun r => (if r.val < k then c • Dl ψ + Cl (z r.val) else c • ψ,
    if r.val = k % N then z k else 0)

private lemma finRotate_val {N : ℕ} [NeZero N] (i : Fin N) :
    ((finRotate N) i).val = (i.val + 1) % N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos N)).symm⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h; simp
  · have : i.val < n := by
      have := i.isLt
      have hne : i.val ≠ n := fun h' => h (Fin.ext h')
      omega
    rw [Nat.mod_eq_of_lt (by omega)]

private lemma call_step {N : ℕ} [NeZero N] (Sc : E × P → E × P) (Oq : P → P)
    (Dl : E →ₗ[ℂ] E) (Cl : P →ₗ[ℂ] E) (Bl : E →ₗ[ℂ] P) (Al : P →ₗ[ℂ] P)
    (hSc : ∀ u z, Sc (u, Oq z) = (Dl u + Cl z, Bl u + Al z)) (hO0 : Oq 0 = 0)
    (c : ℂ) (ψ : E) (z : ℕ → P) (hz : ∀ k, z (k + 1) = c • Bl ψ + Al (z k))
    (ℓ : ℕ) (hℓ : ℓ < N) :
    reuseCall Sc Oq ⟨ℓ, hℓ⟩ (stK N c ψ Dl Cl z ℓ) = stK N c ψ Dl Cl z (ℓ + 1) := by
  funext r
  simp only [reuseCall, Function.comp, shiftTilde, updateAt, queryAll, stK]
  have hmodℓ : ℓ % N = ℓ := Nat.mod_eq_of_lt hℓ
  refine Prod.ext ?_ ?_
  · -- public part
    simp only []
    by_cases hr : r = ⟨ℓ, hℓ⟩
    · subst hr
      simp only [if_true, lt_irrefl, if_false, hmodℓ, hSc, map_smul]
      simp
    · rw [if_neg hr]
      simp only []
      have hne : r.val ≠ ℓ := fun h => hr (Fin.ext h)
      by_cases hlt : r.val < ℓ
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  · -- private part
    simp only []
    set r' := (finRotate N).symm r with hr'
    have hrr : r = finRotate N r' := by rw [hr']; simp
    by_cases hq : r' = ⟨ℓ, hℓ⟩
    · rw [if_pos hq]
      have hv : r.val = (ℓ + 1) % N := by rw [hrr, finRotate_val, hq]
      rw [if_pos hv]
      rw [hq]
      simp only [lt_irrefl, if_false, hmodℓ, if_true, hSc, map_smul]
      rw [hz ℓ]
    · rw [if_neg hq]
      have hne : r'.val ≠ ℓ := fun h => hq (Fin.ext h)
      have hv : r.val ≠ (ℓ + 1) % N := by
        intro h
        apply hne
        have h1 : ((finRotate N) r').val = (ℓ + 1) % N := by rw [← hrr]; exact h
        rw [finRotate_val] at h1
        have h2 := r'.isLt
        -- (r' + 1) % N = (ℓ + 1) % N with r', ℓ < N
        rcases Nat.lt_or_ge (r'.val + 1) N with h3 | h3
        · rcases Nat.lt_or_ge (ℓ + 1) N with h4 | h4
          · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h1; omega
          · have : ℓ + 1 = N := by omega
            rw [this, Nat.mod_self, Nat.mod_eq_of_lt h3] at h1; omega
        · have : r'.val + 1 = N := by omega
          rw [this, Nat.mod_self] at h1
          rcases Nat.lt_or_ge (ℓ + 1) N with h4 | h4
          · rw [Nat.mod_eq_of_lt h4] at h1; omega
          · omega
      rw [if_neg hv]
      simp only [hmodℓ]
      rw [if_neg hne, hO0]


private lemma fold_calls {N : ℕ} [NeZero N] (Sc : E × P → E × P) (Oq : P → P)
    (Dl : E →ₗ[ℂ] E) (Cl : P →ₗ[ℂ] E) (Bl : E →ₗ[ℂ] P) (Al : P →ₗ[ℂ] P)
    (hSc : ∀ u z, Sc (u, Oq z) = (Dl u + Cl z, Bl u + Al z)) (hO0 : Oq 0 = 0)
    (c : ℂ) (ψ : E) (z : ℕ → P) (hz : ∀ k, z (k + 1) = c • Bl ψ + Al (z k)) :
    ∀ k (hk : k ≤ N), (List.ofFn (fun i : Fin k => reuseCall Sc Oq (Fin.castLE hk i))).foldl
      (fun acc T => T ∘ acc) id (stK N c ψ Dl Cl z 0) = stK N c ψ Dl Cl z k := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have e : (fun i : Fin k => reuseCall Sc Oq (Fin.castLE hk (Fin.castSucc i))) =
        (fun i : Fin k => reuseCall Sc Oq (Fin.castLE (Nat.le_of_succ_le hk) i)) := by
      funext i
      congr 1
    rw [e]
    simp only [Function.comp]
    rw [ih (Nat.le_of_succ_le hk)]
    have e2 : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := rfl
    rw [e2]
    exact call_step Sc Oq Dl Cl Bl Al hSc hO0 c ψ z hz k hk

private lemma reuseP_eq {N : ℕ} [NeZero N] (Sc : E × P → E × P) (Oq : P → P)
    (Dl : E →ₗ[ℂ] E) (Cl : P →ₗ[ℂ] E) (Bl : E →ₗ[ℂ] P) (Al : P →ₗ[ℂ] P)
    (hSc : ∀ u z, Sc (u, Oq z) = (Dl u + Cl z, Bl u + Al z)) (hO0 : Oq 0 = 0)
    (F : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (hF0 : ∀ k, F k 0 = c) (hc : star c = c) (ψ : E) :
    TDHamSim.OptimalQuery.reuseP Sc Oq F ψ = ∑ l : Fin N, c • (c • Dl ψ +
      Cl (c • ∑ i ∈ Finset.range l.val, (Al ^ i) (Bl ψ))) := by
  set z : ℕ → P := fun k => c • ∑ i ∈ Finset.range k, (Al ^ i) (Bl ψ) with hzdef
  have hz : ∀ k, z (k + 1) = c • Bl ψ + Al (z k) := by
    intro k
    simp only [hzdef]
    rw [Finset.sum_range_succ', map_smul, map_sum]
    simp only [pow_zero, Module.End.one_apply, smul_add]
    rw [add_comm]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ', Module.End.mul_apply]
  have hz0 : z 0 = 0 := by simp [hzdef]
  have hinit : prepTilde F (fun k : Fin N => if k = 0 then (ψ, (0 : P)) else 0) =
      stK N c ψ Dl Cl z 0 := by
    funext k
    simp only [prepTilde, stK, Nat.not_lt_zero, if_false, Nat.zero_mod]
    refine Prod.ext ?_ ?_
    · simp only []
      rw [Finset.sum_eq_single (0 : Fin N)]
      · simp [hF0]
      · intro b _ hb
        simp [hb]
      · simp
    · simp only []
      by_cases hk : k = 0
      · subst hk; simp [hz0]
      · have : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp [hk, this]
  unfold TDHamSim.OptimalQuery.reuseP TDHamSim.OptimalQuery.reuseV
  simp only [Function.comp]
  rw [hinit]
  have hfold := fold_calls Sc Oq Dl Cl Bl Al hSc hO0 c ψ z hz N le_rfl
  have e : (fun i : Fin N => reuseCall Sc Oq (Fin.castLE le_rfl i)) =
      (fun ℓ : Fin N => reuseCall Sc Oq ℓ) := by
    funext i
    rfl
  rw [e] at hfold
  rw [hfold]
  simp only [prepTilde, stK, Matrix.conjTranspose_apply, hF0, hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_pos l.isLt]

end reuse

section cay

variable {J a n : ℕ}

private noncomputable def blk (x : Ket (Priv J a n)) (j : Fin J) : Ket (Bits a × Bits n) :=
  WithLp.toLp 2 (fun p => x (j, p))

private noncomputable def setBlk (x : Ket (Priv J a n)) (j : Fin J) (b : Ket (Bits a × Bits n)) :
    Ket (Priv J a n) :=
  WithLp.toLp 2 (fun q => if q.1 = j then b q.2 else x q)

private noncomputable def leftP {ι κ : Type} (y : Ket (Sum ι κ)) : Ket ι :=
  WithLp.toLp 2 (fun i => y (Sum.inl i))

private noncomputable def rightP {ι κ : Type} (y : Ket (Sum ι κ)) : Ket κ :=
  WithLp.toLp 2 (fun i => y (Sum.inr i))

private lemma join_left_right {ι κ : Type} (y : Ket (Sum ι κ)) : join (leftP y) (rightP y) = y := by
  ext i
  cases i <;> rfl

private lemma leftP_join {ι κ : Type} (u : Ket ι) (v : Ket κ) : leftP (join u v) = u := by
  ext i; rfl

private lemma rightP_join {ι κ : Type} (u : Ket ι) (v : Ket κ) : rightP (join u v) = v := by
  ext i; rfl

private lemma update_act (w : ℝ) (j : Fin J) (u : Ket (Bits n)) (x : Ket (Priv J a n)) :
    act (update J a n w j) (join u x) =
      join (leftP (act (localR a n w) (join u (blk x j))))
        (setBlk x j (rightP (act (localR a n w) (join u (blk x j))))) := by
  ext i
  rcases i with p | ⟨i, p⟩
  · simp only [act, join, leftP, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, localR, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, update, blk,
      WithLp.ofLp_toLp, PiLp.toLp_apply]
    congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : p = q
      · subst h; simp
      · simp [h, Matrix.one_apply_ne h]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun q _ => ?_
        simp
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro q _
        simp [hb]
      · simp
  · simp only [act, join, setBlk, rightP, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, localR, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      update, blk, WithLp.ofLp_toLp, PiLp.toLp_apply]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, Matrix.smul_apply, smul_eq_mul]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro q _
        simp [Ne.symm hb]
      · simp
    · simp only [hij, if_false, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [if_true]
        rw [Finset.sum_eq_single p]
        · simp
        · intro b _ hb
          simp [Matrix.one_apply_ne (Ne.symm hb)]
        · simp
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro q _
        simp [Ne.symm hb]
      · simp


private lemma act_mul {ι κ ν : Type} [Fintype κ] [Fintype ν] (A : Matrix ι κ ℂ)
    (B : Matrix κ ν ℂ) (v : Ket ν) : act (A * B) v = act A (act B v) := by
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

private lemma act_one {ι : Type} [Fintype ι] [DecidableEq ι] (v : Ket ι) :
    act (1 : Matrix ι ι ℂ) v = v := by
  simp only [act, Matrix.one_mulVec, WithLp.toLp_ofLp]

private lemma hamT_blk (O : Fin J → Mat (Bits a × Bits n)) (y : Ket (Priv J a n)) (k : Fin J) :
    blk (act (hamT O) y) k = act (O k) (blk y k) := by
  ext p
  simp only [blk, act, hamT, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, PiLp.toLp_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro q _
    simp [Ne.symm hb]
  · simp

private lemma gamma_blk (H : ℝ → Mat (Bits n)) (α T : ℝ) (O : Fin J → Mat (Bits a × Bits n))
    (ψ : Ket (Bits n)) (k : Fin J) :
    blk (act (gamma H α T O) ψ) k =
      act (catalyst α (stepWeight α T J) (H (grid J T k)) (O k))
        (act (cayleyPrefix H α T J k) ψ) := by
  rw [← act_mul]
  ext p
  simp only [blk, act, gamma, WithLp.ofLp_toLp, PiLp.toLp_apply]
  rfl

private lemma cayleyPrefix_succ (H : ℝ → Mat (Bits n)) (α T : ℝ) (k : ℕ) :
    cayleyPrefix H α T J (k + 1) =
      cayley α (stepWeight α T J) (H (grid J T k)) * cayleyPrefix H α T J k := by
  simp only [cayleyPrefix, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
    List.map_nil, List.foldl_cons, List.foldl_nil]

private lemma cayleyPrefix_zero (H : ℝ → Mat (Bits n)) (α T : ℝ) :
    cayleyPrefix H α T J 0 = 1 := by
  simp [cayleyPrefix]

private noncomputable def xk (O : Fin J → Mat (Bits a × Bits n)) (g : Ket (Priv J a n)) (k : ℕ) :
    Ket (Priv J a n) :=
  WithLp.toLp 2 (fun q => if q.1.val < k then g q else act (hamT O) g q)

private noncomputable def Pk (w : ℝ) (k : ℕ) (hk : k ≤ J) : Mat (Space J a n) :=
  (List.ofFn (fun i : Fin k => update J a n w (Fin.castLE hk i))).foldl (fun acc R => R * acc) 1

private lemma Pk_succ (w : ℝ) (k : ℕ) (hk : k + 1 ≤ J) :
    Pk (a := a) (n := n) w (k + 1) hk = update J a n w ⟨k, hk⟩ * Pk w k (Nat.le_of_succ_le hk) := by
  unfold Pk
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rfl

private lemma state_k (H : ℝ → Mat (Bits n)) (α T : ℝ) (O : Fin J → Mat (Bits a × Bits n))
    (hR : ∀ (k : Fin J) (v : Ket (Bits n)),
      act (localR a n (stepWeight α T J))
        (join v (act (O k) (act (catalyst α (stepWeight α T J) (H (grid J T k)) (O k)) v))) =
      join (act (cayley α (stepWeight α T J) (H (grid J T k))) v)
        (act (catalyst α (stepWeight α T J) (H (grid J T k)) (O k)) v))
    (ψ : Ket (Bits n)) :
    ∀ k (hk : k ≤ J), act (Pk (stepWeight α T J) k hk)
      (join ψ (act (hamT O) (act (gamma H α T O) ψ))) =
      join (act (cayleyPrefix H α T J k) ψ) (xk O (act (gamma H α T O) ψ) k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h1 : Pk (a := a) (n := n) (stepWeight α T J) 0 hk = 1 := rfl
    have hx : xk O (act (gamma H α T O) ψ) 0 = act (hamT O) (act (gamma H α T O) ψ) := by
      ext q
      simp [xk]
    rw [h1, act_one, cayleyPrefix_zero, act_one, hx]
  | succ k ih =>
    intro hk
    rw [Pk_succ, act_mul, ih (Nat.le_of_succ_le hk), update_act]
    have hb : blk (xk O (act (gamma H α T O) ψ) k) ⟨k, hk⟩ =
        act (O ⟨k, hk⟩) (act (catalyst α (stepWeight α T J) (H (grid J T k)) (O ⟨k, hk⟩))
          (act (cayleyPrefix H α T J k) ψ)) := by
      have e1 := gamma_blk H α T O ψ ⟨k, hk⟩
      have e2 := hamT_blk O (act (gamma H α T O) ψ) ⟨k, hk⟩
      simp only [Fin.val_mk] at e1
      rw [← e1, ← e2]
      ext p
      simp [blk, xk]
    rw [hb]
    have := hR ⟨k, hk⟩ (act (cayleyPrefix H α T J k) ψ)
    simp only [Fin.val_mk] at this
    rw [this, leftP_join, rightP_join]
    congr 1
    · rw [cayleyPrefix_succ, act_mul]
    · ext q
      simp only [setBlk, xk, WithLp.ofLp_toLp, PiLp.toLp_apply, Sum.elim_inr]
      by_cases hq : q.1 = ⟨k, hk⟩
      · rw [if_pos hq]
        have hlt : q.1.val < k + 1 := by rw [hq]; simp
        rw [if_pos hlt]
        have e1 := gamma_blk H α T O ψ ⟨k, hk⟩
        simp only [Fin.val_mk] at e1
        have := congrArg (fun v : Ket (Bits a × Bits n) => v q.2) e1
        simp only [blk, PiLp.toLp_apply] at this
        rw [← this, ← hq]
      · rw [if_neg hq]
        have hne : q.1.val ≠ k := fun h => hq (Fin.ext h)
        by_cases hlt : q.1.val < k
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]


private lemma querySum_act (O : Fin J → Mat (Bits a × Bits n)) (u : Ket (Bits n))
    (z : Ket (Priv J a n)) : act (querySum O) (join u z) = join u (act (hamT O) z) := by
  ext i
  rcases i with p | q
  · simp [act, querySum, join, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
  · simp [act, querySum, join, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private lemma transducer_id (H : ℝ → Mat (Bits n)) (α T : ℝ) (O : Fin J → Mat (Bits a × Bits n))
    (hR : ∀ (k : Fin J) (v : Ket (Bits n)),
      act (localR a n (stepWeight α T J))
        (join v (act (O k) (act (catalyst α (stepWeight α T J) (H (grid J T k)) (O k)) v))) =
      join (act (cayley α (stepWeight α T J) (H (grid J T k))) v)
        (act (catalyst α (stepWeight α T J) (H (grid J T k)) (O k)) v))
    (ψ : Ket (Bits n)) :
    act (transducer (stepWeight α T J) O) (join ψ (act (gamma H α T O) ψ)) =
      join (act (cayleyProduct H α T J) ψ) (act (gamma H α T O) ψ) := by
  unfold transducer
  rw [act_mul, querySum_act]
  have hU : updates J a n (stepWeight α T J) = Pk (stepWeight α T J) J le_rfl := by
    unfold updates Pk
    rfl
  rw [hU, state_k H α T O hR ψ J le_rfl]
  have hx : xk O (act (gamma H α T O) ψ) J = act (gamma H α T O) ψ := by
    ext q
    simp [xk, q.1.isLt]
  rw [hx]
  rfl

/-- The public-to-public block `D` of `S`. -/
private noncomputable def Dm (w : ℝ) (O : Fin J → Mat (Bits a × Bits n)) : Mat (Bits n) :=
  fun x y => transducer w O (Sum.inl x) (Sum.inl y)

/-- The public-to-private block `B` of `S`. -/
private noncomputable def Bm (w : ℝ) (O : Fin J → Mat (Bits a × Bits n)) : Matrix (Priv J a n) (Bits n) ℂ :=
  fun x y => transducer w O (Sum.inr x) (Sum.inl y)

private lemma S_act (w : ℝ) (O : Fin J → Mat (Bits a × Bits n)) (u : Ket (Bits n))
    (z : Ket (Priv J a n)) :
    act (transducer w O) (join u z) =
      join (act (Dm w O) u + act (crossBlock w O) z) (act (Bm w O) u + act (privateBlock w O) z) := by
  ext i
  rcases i with p | q
  · simp [act, join, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Dm, crossBlock]
  · simp [act, join, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Bm, privateBlock]

private lemma splitAct_eq (w : ℝ) (O : Fin J → Mat (Bits a × Bits n)) (u : Ket (Bits n))
    (z : Ket (Priv J a n)) :
    splitAct (updates J a n w) (u, act (hamT O) z) =
      (act (Dm w O) u + act (crossBlock w O) z, act (Bm w O) u + act (privateBlock w O) z) := by
  unfold splitAct
  simp only []
  rw [← querySum_act, ← act_mul]
  have : updates J a n w * querySum O = transducer w O := rfl
  rw [this, S_act]
  rfl

private lemma mat_ext_act {ι κ : Type} [Fintype κ] [DecidableEq κ] (M M' : Matrix ι κ ℂ)
    (h : ∀ v : Ket κ, act M v = act M' v) : M = M' := by
  ext x y
  have := congrArg (fun v : Ket ι => v x) (h (EuclideanSpace.single y 1))
  simpa [act, Matrix.mulVec_single_one] using this

private lemma act_add {ι κ : Type} [Fintype κ] (M M' : Matrix ι κ ℂ) (v : Ket κ) :
    act (M + M') v = act M v + act M' v := by
  simp only [act, Matrix.add_mulVec, WithLp.toLp_add]


private lemma act_zero' {ι κ : Type} [Fintype κ] (M : Matrix ι κ ℂ) : act M 0 = 0 := by
  ext i
  simp [act]

private lemma act_smul' {ι κ : Type} [Fintype κ] (M : Matrix ι κ ℂ) (c : ℂ) (v : Ket κ) :
    act M (c • v) = c • act M v := by
  ext i
  simp [act, Matrix.mulVec_smul]

private lemma act_sum' {ι κ β : Type} [Fintype κ] (M : Matrix ι κ ℂ) (s : Finset β)
    (f : β → Ket κ) : act M (∑ b ∈ s, f b) = ∑ b ∈ s, act M (f b) := by
  ext i
  simp [act, Matrix.mulVec_sum]

private lemma toEL_pow {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (i : ℕ)
    (v : Ket ι) : ((Matrix.toEuclideanLin M) ^ i) v = act (M ^ i) v := by
  induction i generalizing v with
  | zero => simp [act_one]
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', act_mul]
    rfl

end cay


section mainlemma

private lemma act_smulM {ι κ : Type} [Fintype κ] (c : ℂ) (M : Matrix ι κ ℂ) (v : Ket κ) :
    act (c • M) v = c • act M v := by
  ext i
  simp [act, Matrix.smul_mulVec]

private lemma act_sumM {ι κ β : Type} [Fintype κ] (s : Finset β) (M : β → Matrix ι κ ℂ)
    (v : Ket κ) : act (∑ b ∈ s, M b) v = ∑ b ∈ s, act (M b) v := by
  ext i
  simp [act, Matrix.sum_mulVec]

private lemma main_identity {J n a : ℕ} (N : ℕ) [NeZero N] (H : ℝ → Mat (Bits n))
    (O : Fin J → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hT : 0 < T) (hJpos : 0 < J) (hw : stepWeight α T J ≤ 1)
    (hH : IsHamiltonian H α β T) (hO : IsHAMT H α T O)
    (F : Matrix (Fin N) (Fin N) ℂ) (hF : IsUniformPrep F) :
    cayleyProduct H α T J - cayleyReuseP N (stepWeight α T J) O F =
      crossBlock (stepWeight α T J) O * G N (privateBlock (stepWeight α T J) O) *
        gamma H α T O := by
  have hw0 : 0 < stepWeight α T J := by unfold stepWeight; positivity
  have hR : ∀ (k : Fin J) (v : Ket (Bits n)),
      act (localR a n (stepWeight α T J))
        (join v (act (O k) (act (catalyst α (stepWeight α T J) (H (grid J T k)) (O k)) v))) =
      join (act (cayley α (stepWeight α T J) (H (grid J T k))) v)
        (act (catalyst α (stepWeight α T J) (H (grid J T k)) (O k)) v) := by
    intro k v
    have hgrid : grid J T k ∈ Set.Icc 0 T := by
      unfold grid
      have hk := k.isLt
      constructor
      · positivity
      · rw [div_le_iff₀ (by exact_mod_cast hJpos)]
        have : (k : ℝ) ≤ J := by exact_mod_cast hk.le
        nlinarith
    obtain ⟨hHerm, hnorm⟩ := hH.1 _ hgrid
    obtain ⟨hOh, hOu, hOb⟩ := hO k
    exact (TDHamSim.QueryOptimal.lemma_3 (H (grid J T k)) (O k) α (stepWeight α T J) hα hw0 hw
      hHerm hnorm hOh hOu hOb).2 v
  have hid1 : Dm (stepWeight α T J) O + crossBlock (stepWeight α T J) O * gamma H α T O =
      cayleyProduct H α T J := by
    apply mat_ext_act
    intro ψ
    have h := transducer_id H α T O hR ψ
    rw [S_act] at h
    have h1 := congrArg leftP h
    rw [leftP_join, leftP_join] at h1
    rw [act_add, act_mul, h1]
  have hid2 : Bm (stepWeight α T J) O + privateBlock (stepWeight α T J) O * gamma H α T O =
      gamma H α T O := by
    apply mat_ext_act
    intro ψ
    have h := transducer_id H α T O hR ψ
    rw [S_act] at h
    have h1 := congrArg rightP h
    rw [rightP_join, rightP_join] at h1
    rw [act_add, act_mul, h1]
  set w := stepWeight α T J with hwdef
  set Dq := Dm w O
  set Cq := crossBlock w O
  set Bq := Bm w O
  set Aq := privateBlock w O
  set Γ := gamma H α T O
  set c : ℂ := ((Real.sqrt N : ℝ) : ℂ)⁻¹ with hc
  have hcc : star c = c := by rw [hc, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hc2 : c * c = (N : ℂ)⁻¹ := by
    rw [hc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  have hP : ∀ v : Ket (Bits n), TDHamSim.OptimalQuery.reuseP (splitAct (updates J a n w))
      (act (hamT O)) F v = act (Dq + (N : ℂ)⁻¹ • ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range l,
        Cq * Aq ^ i * Bq) v := by
    intro v
    rw [reuseP_eq (splitAct (updates J a n w)) (act (hamT O))
      (Matrix.toEuclideanLin Dq) (Matrix.toEuclideanLin Cq)
      (Matrix.toEuclideanLin Bq) (Matrix.toEuclideanLin Aq)
      (fun u z => splitAct_eq w O u z) (act_zero' _) F c (fun k => hF.2 k) hcc v]
    simp only [toEL_pow]
    change ∑ l : Fin N, c • (c • act Dq v + act Cq
      (c • ∑ i ∈ Finset.range l.val, act (Aq ^ i) (act Bq v))) = _
    have e1 : ∀ l : ℕ, c • (c • act Dq v + act Cq (c • ∑ i ∈ Finset.range l, act (Aq ^ i) (act Bq v)))
        = (N : ℂ)⁻¹ • act Dq v + (N : ℂ)⁻¹ • ∑ i ∈ Finset.range l, act (Cq * Aq ^ i * Bq) v := by
      intro l
      rw [act_smul', act_sum', smul_add, smul_smul, smul_smul, hc2]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [act_mul, act_mul]
    rw [Fin.sum_univ_eq_sum_range (fun l => c • (c • act Dq v + act Cq
      (c • ∑ i ∈ Finset.range l, act (Aq ^ i) (act Bq v))))]
    simp only [e1]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, act_add, act_smulM,
      act_sumM]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hNc, one_smul, ← Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [act_sumM]
  have hPm : cayleyReuseP N w O F = Dq + (N : ℂ)⁻¹ • ∑ l ∈ Finset.range N,
      ∑ i ∈ Finset.range l, Cq * Aq ^ i * Bq := by
    ext x y
    have := congrArg (fun u : Ket (Bits n) => u x) (hP (EuclideanSpace.single y 1))
    unfold cayleyReuseP reuseMat
    simp only [Matrix.of_apply]
    rw [this]
    simp [act, Matrix.mulVec, dotProduct, EuclideanSpace.single_apply]
  have hB : Bq = Γ - Aq * Γ := by
    rw [eq_sub_iff_add_eq, hid2]
  rw [hPm, ← hid1, hB]
  have htel : ∀ l, ∑ i ∈ Finset.range l, Cq * Aq ^ i * (Γ - Aq * Γ) =
      Cq * Γ - Cq * Aq ^ l * Γ := by
    intro l
    have : ∀ i, Cq * Aq ^ i * (Γ - Aq * Γ) = Cq * Aq ^ i * Γ - Cq * Aq ^ (i + 1) * Γ := by
      intro i
      rw [Matrix.mul_sub, pow_succ]
      simp only [Matrix.mul_assoc]
    simp only [this]
    rw [Finset.sum_range_sub' (fun i => Cq * Aq ^ i * Γ)]
    simp
  simp only [htel]
  unfold G
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul, inv_mul_cancel₀ hNc, one_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_assoc]
  abel

end mainlemma

/-- Lemma 4 (Reuse error identity), arXiv:2608.06094v1, p. 16: for every reuse length `N ≥ 1` and
every unitary `F_N` with uniform first column, the operator `P_N` computed from the reuse circuit
(27)–(28) of the one-query Cayley transducer satisfies `U^C − P_N = C G_N(A) Γ`. -/
theorem solution {n a : ℕ} (m N : ℕ) [NeZero N] (H : ℝ → Mat (Bits n))
    (O : Fin (2 ^ m) → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hw : stepWeight α T (2 ^ m) ≤ 1)
    (hH : IsHamiltonian H α β T) (hO : IsHAMT H α T O)
    (F : Matrix (Fin N) (Fin N) ℂ) (hF : IsUniformPrep F) :
    cayleyProduct H α T (2 ^ m) - cayleyReuseP N (stepWeight α T (2 ^ m)) O F =
      crossBlock (stepWeight α T (2 ^ m)) O * G N (privateBlock (stepWeight α T (2 ^ m)) O) *
        gamma H α T O := by
  exact main_identity N H O α β T hα hT (by positivity) hw hH hO F hF