-- Prove2me | solution 1 for SignFreeOracle.Separation.Diag.conversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:59:30.960521+00:00
-- url     : https://prove2.me/submissions/f3c270c1-b885-4fce-98c9-144334ef8053

import Definitions.hex_03.hex_5e.Def_SignFreeOracle_Separation_Diag
import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments

set_option autoImplicit false

namespace SignFreeOracle.Separation.Diag.CONVaux

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation DynOracleConn

section PT
variable {Q A R S : Type}

def bind : ProbeTree Q A R → (R → ProbeTree Q A S) → ProbeTree Q A S
  | .done r, f => f r
  | .probe q k, f => .probe q (fun a => bind (k a) f)

theorem run_bind (t : ProbeTree Q A R) (f : R → ProbeTree Q A S) (O : Q → A) :
    (bind t f).run O = (f (t.run O)).run O := by
  induction t with
  | done r => rfl
  | probe q k ih => simp only [bind, ProbeTree.run]; exact ih _

theorem transcript_bind (t : ProbeTree Q A R) (f : R → ProbeTree Q A S) (O : Q → A) :
    (bind t f).transcript O = t.transcript O ++ (f (t.run O)).transcript O := by
  induction t with
  | done r => rfl
  | probe q k ih => simp only [bind, ProbeTree.transcript, ProbeTree.run, ih, List.cons_append]

theorem cost_bind (t : ProbeTree Q A R) (f : R → ProbeTree Q A S) (O : Q → A) :
    (bind t f).cost O = t.cost O + (f (t.run O)).cost O := by
  simp only [ProbeTree.cost, transcript_bind, List.length_append]

theorem cost_done (r : R) (O : Q → A) : (ProbeTree.done r : ProbeTree Q A R).cost O = 0 := rfl

theorem cost_probe (q : Q) (k : A → ProbeTree Q A R) (O : Q → A) :
    (ProbeTree.probe q k).cost O = (k (O q)).cost O + 1 := by
  simp [ProbeTree.cost, ProbeTree.transcript]

def probeAll : List Q → ProbeTree Q A (List A)
  | [] => .done []
  | q :: qs => .probe q (fun a => bind (probeAll qs) (fun l => .done (a :: l)))

theorem run_probeAll (qs : List Q) (O : Q → A) : (probeAll qs).run O = qs.map O := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [probeAll, ProbeTree.run, run_bind, ih, List.map_cons]

theorem cost_probeAll (qs : List Q) (O : Q → A) : (probeAll qs).cost O = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [probeAll, cost_probe, cost_bind, ih, cost_done]; simp

end PT

section OTMsim
variable {Q A : Type}

def simCfg (M : OTM) (ans : Str → ProbeTree Q A Bool) : ℕ → M.Cfg → ProbeTree Q A M.Cfg
  | 0, c => .done c
  | T + 1, c =>
    if c.state = 3 then
      bind (ans (OTM.readBits c.query c.qhi)) (fun b => simCfg M ans T (M.step (fun _ => b) c))
    else simCfg M ans T (M.step (fun _ => false) c)

theorem step_eq_const (M : OTM) (O : Oracle) (c : M.Cfg) :
    M.step O c = M.step (fun _ => O (OTM.readBits c.query c.qhi)) c := by
  unfold OTM.step; rfl

theorem step_eq_false (M : OTM) (O : Oracle) (c : M.Cfg) (h : ¬ c.state = 3) :
    M.step O c = M.step (fun _ => false) c := by
  unfold OTM.step
  simp only [h, ↓reduceIte]

theorem step_qh_le (M : OTM) (O : Oracle) (c : M.Cfg) (h : c.qh ≤ c.qhi) :
    (M.step O c).qh ≤ (M.step O c).qhi ∧ (M.step O c).qhi ≤ c.qhi + 1 := by
  unfold OTM.step
  by_cases h1 : c.state = 1 ∨ c.state = 2
  · rw [if_pos h1]; exact ⟨h, by show c.qhi ≤ c.qhi + 1; omega⟩
  · rw [if_neg h1]
    by_cases h2 : c.state = 3
    · rw [if_pos h2]; exact ⟨h, by show c.qhi ≤ c.qhi + 1; omega⟩
    · rw [if_neg h2]
      have h3 := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.isLt
      dsimp only
      refine ⟨le_max_right _ _, max_le (by omega) ?_⟩
      omega

theorem readBits_length_le {g : ℕ} (tape : ℤ → Fin (g + 3)) (hi : ℤ) :
    (OTM.readBits tape hi).length ≤ (hi + 1).toNat := by
  unfold OTM.readBits List.reduceOption
  refine (List.length_filterMap_le _ _).trans ((List.takeWhile_prefix _).length_le.trans ?_)
  simp

theorem simCfg_run (M : OTM) (ans : Str → ProbeTree Q A Bool) (P : Q → A) (O : Oracle)
    (h : ∀ s, (ans s).run P = O s) : ∀ T c, (simCfg M ans T c).run P = (M.step O)^[T] c := by
  intro T
  induction T with
  | zero => intro c; rfl
  | succ T ih =>
    intro c
    rw [Function.iterate_succ_apply]
    by_cases hc : c.state = 3
    · rw [simCfg, if_pos hc, run_bind, ih, h, ← step_eq_const]
    · rw [simCfg, if_neg hc, ih, ← step_eq_false M O c hc]

theorem simCfg_cost (M : OTM) (ans : Str → ProbeTree Q A Bool) (P : Q → A) (C : ℕ) :
    ∀ (T : ℕ) (c : M.Cfg), c.qh ≤ c.qhi →
    (∀ s : Str, s.length ≤ (c.qhi + T).toNat → (ans s).cost P ≤ C) →
    (simCfg M ans T c).cost P ≤ T * C := by
  intro T
  induction T with
  | zero => intro c _ _; simp [simCfg, cost_done]
  | succ T ih =>
    intro c hc hans
    by_cases h3 : c.state = 3
    · rw [simCfg, if_pos h3, cost_bind]
      have h1 := hans (OTM.readBits c.query c.qhi) ((readBits_length_le _ _).trans (by push_cast; omega))
      obtain ⟨hq1, hq2⟩ := step_qh_le M (fun _ => (ans (OTM.readBits c.query c.qhi)).run P) c hc
      have h2 := ih _ hq1 (fun s hs => hans s (hs.trans (by omega)))
      rw [Nat.succ_mul]; omega
    · rw [simCfg, if_neg h3]
      obtain ⟨hq1, hq2⟩ := step_qh_le M (fun _ => false) c hc
      have h2 := ih _ hq1 (fun s hs => hans s (hs.trans (by omega)))
      rw [Nat.succ_mul]; omega

end OTMsim

theorem parseNat_length : ∀ (s r : Str) (a : ℕ), parseNat s = some (a, r) → r.length < s.length
  | [], r, a, h => by simp [parseNat] at h
  | false :: rest, r, a, h => by
      simp only [parseNat, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp
  | true :: rest, r, a, h => by
      simp only [parseNat, Option.map_eq_some_iff] at h
      obtain ⟨⟨a', r'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      have := parseNat_length rest r' a' h1
      simp; omega

def cfgAcc {M : OTM} (c : M.Cfg) : Bool :=
  decide ((if c.state = 1 then some true else if c.state = 2 then some false else none) = some true)

noncomputable def simTree {Q A : Type} (ans : Str → ProbeTree Q A Bool) (rest : Str) :
    ProbeTree Q A Bool :=
  match parseNat rest with
  | none => .done false
  | some (i, rest1) =>
    match parseNat rest1 with
    | none => .done false
    | some (k, rest2) =>
      if k + (maEnum i).witnessLength.eval k + (maEnum i).randomLength.eval k +
          ((maEnum i).clock.eval k) ^ 2 ≤ rest2.length then
        bind (simCfg (maEnum i).machine ans ((maEnum i).clock.eval k)
          ((maEnum i).machine.init (tup [rest2.take k,
            (rest2.drop k).take ((maEnum i).witnessLength.eval k),
            (rest2.drop (k + (maEnum i).witnessLength.eval k)).take
              ((maEnum i).randomLength.eval k)])))
          (fun c => .done (cfgAcc c))
      else .done false

theorem simTree_run {Q A : Type} (ans : Str → ProbeTree Q A Bool) (P : Q → A) (O : Oracle)
    (h : ∀ s, (ans s).run P = O s) (rest : Str) : (simTree ans rest).run P = simAnswer O rest := by
  unfold simTree simAnswer
  rcases h1 : parseNat rest with _ | ⟨i, rest1⟩
  · rfl
  · dsimp only
    rcases h2 : parseNat rest1 with _ | ⟨k, rest2⟩
    · rfl
    · dsimp only
      split_ifs with hc
      · rw [run_bind, simCfg_run _ _ _ _ h]; rfl
      · rfl

theorem simTree_cost {Q A : Type} (ans : Str → ProbeTree Q A Bool) (D : ℕ)
    (hans : ∀ s P, (ans s).cost P ≤ D * s.length ^ 2) (rest : Str) (P : Q → A) :
    (simTree ans rest).cost P ≤ D * rest.length ^ 2 := by
  unfold simTree
  rcases h1 : parseNat rest with _ | ⟨i, rest1⟩
  · simp [cost_done]
  · dsimp only
    rcases h2 : parseNat rest1 with _ | ⟨k, rest2⟩
    · simp [cost_done]
    · dsimp only
      have l1 := parseNat_length _ _ _ h1
      have l2 := parseNat_length _ _ _ h2
      split_ifs with hc
      · rw [cost_bind, cost_done, add_zero]
        have hT : ((maEnum i).clock.eval k) ^ 2 ≤ rest.length := by omega
        refine (simCfg_cost _ _ P (D * ((maEnum i).clock.eval k) ^ 2) _ _ (le_refl _) ?_).trans ?_
        · intro s hs
          simp only [OTM.init, zero_add, Int.toNat_natCast] at hs
          exact (hans s P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2))
        · have h4 : (maEnum i).clock.eval k ≤ rest.length :=
            (Nat.le_self_pow two_ne_zero _).trans hT
          have h5 := Nat.mul_le_mul h4 hT
          calc (maEnum i).clock.eval k * (D * (maEnum i).clock.eval k ^ 2)
              = D * ((maEnum i).clock.eval k * (maEnum i).clock.eval k ^ 2) := by ring
            _ ≤ D * (rest.length * rest.length) := Nat.mul_le_mul_left _ h5
            _ = D * rest.length ^ 2 := by ring
      · simp [cost_done]

def bitSel (m e j : ℕ) {N : ℕ} (r : Fin N × ℕ × Bool) : Bool :=
  if j < m then r.1.val.testBit j
  else if j < m + e then r.2.1.testBit (j - m)
  else if j = m + e then r.2.2 else false

def parseGraph (m : ℕ) (rest : Str) : Option (Fin (2 ^ m) × ℕ × ℕ × ℕ) :=
  match parseNat rest with
  | none => none
  | some (e, rest1) =>
    if m + e ≤ rest1.length then
      match parseNat (rest1.drop (m + e)) with
      | none => none
      | some (j, tail) =>
        if tail = [] then
          some (labelOfBits m (rest1.take m), labelValue ((rest1.drop m).take e), e, j)
        else none
    else none

theorem graphAnswer_eq (m : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (rest : Str) : graphAnswer m G π rest =
      (parseGraph m rest).elim false
        (fun p => bitSel m p.2.2.1 p.2.2.2 (walkStep G π p.1 p.2.1)) := by
  unfold graphAnswer parseGraph
  rcases h1 : parseNat rest with _ | ⟨e, rest1⟩
  · rfl
  · dsimp only
    split_ifs with hc
    · rcases h2 : parseNat (rest1.drop (m + e)) with _ | ⟨j, tail⟩
      · rfl
      · dsimp only
        by_cases ht : tail = []
        · simp only [ht, ↓reduceIte]; rfl
        · simp only [ht, ↓reduceIte]; rfl
    · rfl

noncomputable def walkTree {m : ℕ} (n : ℕ) (x : Fin (2 ^ m)) (i : ℕ) :
    ProbeTree (Fin (2 ^ m) × ℕ) (Fin (2 ^ m)) (Fin (2 ^ m) × ℕ × Bool) :=
  .probe (x, i) (fun y => bind (probeAll ((List.range (2 * n)).map (fun j => (y, j))))
    (fun L => .done (if y = x then (x, i, true) else (y, L.idxOf x, false))))

theorem walkTree_cost {m : ℕ} (n : ℕ) (x : Fin (2 ^ m)) (i : ℕ) (P : Fin (2 ^ m) × ℕ → Fin (2 ^ m)) :
    (walkTree n x i).cost P = 2 * n + 1 := by
  rw [walkTree, cost_probe, cost_bind, cost_probeAll, cost_done]
  simp

theorem anyGraphQuery_eq {m : ℕ} (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (x : Fin (2 ^ m)) (i : ℕ) : anyGraphQuery G π (x, i) = (neighborList G π x).getD i x := rfl

theorem graphQuery_eq {m : ℕ} (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (x : Fin (2 ^ m)) (i : ℕ) : graphQuery G π x i = (neighborList G π x).getD i x := rfl

theorem mem_neighborList {m : ℕ} (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (x y : Fin (2 ^ m)) : y ∈ neighborList G π x ↔ G.Adj (π.symm x) (π.symm y) := by
  unfold neighborList
  simp [Finset.mem_sort, Finset.mem_filter]

theorem neighborList_length_le {m : ℕ} (G : SimpleGraph (Fin (2 ^ m)))
    (π : Equiv.Perm (Fin (2 ^ m))) (y : Fin (2 ^ m)) :
    (neighborList G π y).length ≤ maxDegree G := by
  classical
  unfold maxDegree
  have h1 : (neighborList G π y).length = Nat.card {u // G.Adj (π.symm y) u} := by
    unfold neighborList
    rw [Finset.length_sort, Nat.card_eq_fintype_card]
    rw [← Fintype.card_congr (π.symm.subtypeEquiv (p := fun z => G.Adj (π.symm y) (π.symm z))
      (q := fun u => G.Adj (π.symm y) u) (fun z => Iff.rfl))]
    rw [Fintype.card_subtype]
  rw [h1]
  exact le_ciSup (f := fun v => Nat.card {u // G.Adj v u}) (Set.finite_range _).bddAbove (π.symm y)

theorem walkTree_run {m : ℕ} (n : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (hdeg : maxDegree G ≤ 2 * n) (x : Fin (2 ^ m)) (i : ℕ) :
    (walkTree n x i).run (anyGraphQuery G π) = walkStep G π x i := by
  simp only [walkTree, ProbeTree.run, run_bind, run_probeAll]
  unfold walkStep
  dsimp only
  rw [graphQuery_eq, ← anyGraphQuery_eq]
  split_ifs with hy
  · rfl
  · congr 2
    set y := anyGraphQuery G π (x, i) with hydef
    have hlen : (neighborList G π y).length ≤ 2 * n := (neighborList_length_le G π y).trans hdeg
    have hyx : y ∈ neighborList G π x := by
      have hi : i < (neighborList G π x).length := by
        by_contra hlt
        push Not at hlt
        apply hy
        rw [hydef, anyGraphQuery_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlt]; rfl
      rw [hydef, anyGraphQuery_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some]
      exact List.getElem_mem hi
    have hx : x ∈ neighborList G π y := by
      rw [mem_neighborList] at hyx ⊢
      exact hyx.symm
    have hL : (List.range (2 * n)).map (fun j => anyGraphQuery G π (y, j)) =
        neighborList G π y ++ List.replicate (2 * n - (neighborList G π y).length) y := by
      apply List.ext_getElem
      · simp; omega
      · intro j h1 h2
        simp only [List.getElem_map, List.getElem_range, anyGraphQuery_eq]
        rw [List.getElem_append]
        split_ifs with hj
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        · simp only [List.getElem_replicate, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by omega)]; rfl
    rw [List.map_map] at *
    simp only [Function.comp_def] at hL ⊢
    rw [hL, List.idxOf_append_of_mem hx]

noncomputable def graphTree (m n : ℕ) (rest : Str) :
    ProbeTree (Fin (2 ^ m) × ℕ) (Fin (2 ^ m)) Bool :=
  (parseGraph m rest).elim (.done false)
    (fun p => bind (walkTree n p.1 p.2.1) (fun r => .done (bitSel m p.2.2.1 p.2.2.2 r)))

theorem graphTree_run (m n : ℕ) (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m)))
    (hdeg : maxDegree G ≤ 2 * n) (rest : Str) :
    (graphTree m n rest).run (anyGraphQuery G π) = graphAnswer m G π rest := by
  rw [graphAnswer_eq]; unfold graphTree
  rcases parseGraph m rest with _ | ⟨x, i, e, j⟩
  · rfl
  · simp only [Option.elim, run_bind, walkTree_run n G π hdeg]; rfl

theorem graphTree_cost (m n : ℕ) (rest : Str) (P : Fin (2 ^ m) × ℕ → Fin (2 ^ m)) :
    (graphTree m n rest).cost P ≤ 2 * n + 1 := by
  unfold graphTree
  rcases parseGraph m rest with _ | ⟨x, i, e, j⟩
  · simp [cost_done]
  · simp only [Option.elim, cost_bind, walkTree_cost, cost_done]; omega

noncomputable def answerTree (m n : ℕ) (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) :
    Str → ProbeTree (Fin (2 ^ m) × ℕ) (Fin (2 ^ m)) Bool :=
  (measure List.length).wf.fix (fun s rec =>
    match parseNat s with
    | none => .done false
    | some (0, rest) =>
      simTree (fun s' => if h : s'.length < s.length then rec s' h else .done false) rest
    | some (m' + 1, rest) =>
      if m' + 1 = m then graphTree m n rest
      else .done (graphAnswer (m' + 1) (Gs (m' + 1)) (πs (m' + 1)) rest))

theorem answerTree_eq (m n : ℕ) (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (s : Str) :
    answerTree m n Gs πs s =
    match parseNat s with
    | none => .done false
    | some (0, rest) =>
      simTree (fun s' => if s'.length < s.length then answerTree m n Gs πs s' else .done false) rest
    | some (m' + 1, rest) =>
      if m' + 1 = m then graphTree m n rest
      else .done (graphAnswer (m' + 1) (Gs (m' + 1)) (πs (m' + 1)) rest) := by
  unfold answerTree
  rw [WellFounded.fix_eq]
  rfl

theorem joinedOracle_eq (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (s : Str) :
    joinedOracle Gs πs s =
    match parseNat s with
    | none => false
    | some (0, rest) =>
      simAnswer (fun s' => if s'.length < s.length then joinedOracle Gs πs s' else false) rest
    | some (m + 1, rest) => graphAnswer (m + 1) (Gs (m + 1)) (πs (m + 1)) rest := by
  unfold joinedOracle
  rw [WellFounded.fix_eq]
  rfl

theorem answerTree_run (m n : ℕ) (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (G : SimpleGraph (Fin (2 ^ m)))
    (π : Equiv.Perm (Fin (2 ^ m))) (hdeg : maxDegree G ≤ 2 * n) (s : Str) :
    (answerTree m n Gs πs s).run (anyGraphQuery G π) =
      joinedOracle (Function.update Gs m G) (Function.update πs m π) s := by
  induction' hs : s.length using Nat.strong_induction_on with L ih generalizing s
  rw [answerTree_eq, joinedOracle_eq]
  rcases h : parseNat s with _ | ⟨_ | m', rest⟩
  · rfl
  · dsimp only
    apply simTree_run
    intro s'
    split_ifs with hl
    · exact ih _ (hs ▸ hl) s' rfl
    · rfl
  · dsimp only
    split_ifs with hm
    · subst hm
      rw [Function.update_self, Function.update_self]
      exact graphTree_run _ n G π hdeg rest
    · rw [Function.update_of_ne hm, Function.update_of_ne hm]; rfl

theorem answerTree_cost (m n : ℕ) (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) (s : Str) (P : Fin (2 ^ m) × ℕ → Fin (2 ^ m)) :
    (answerTree m n Gs πs s).cost P ≤ (2 * n + 1) * s.length ^ 2 := by
  induction' hs : s.length using Nat.strong_induction_on with L ih generalizing s P
  rw [answerTree_eq]
  rcases h : parseNat s with _ | ⟨_ | m', rest⟩
  · simp [cost_done]
  · dsimp only
    have hl := parseNat_length _ _ _ h
    refine (simTree_cost _ (2 * n + 1) ?_ rest P).trans ?_
    · intro s' P'
      split_ifs with hl'
      · exact ih _ (hs ▸ hl') s' P' rfl
      · simp [cost_done]
    · subst hs; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl.le 2)
  · dsimp only
    have hl := parseNat_length _ _ _ h
    split_ifs
    · refine (graphTree_cost _ _ _ _).trans ?_
      have h1 : 1 ≤ L := by omega
      have h2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ h1
      nlinarith
    · simp [cost_done]

theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end SignFreeOracle.Separation.Diag.CONVaux

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
  SignFreeOracle.Separation.Diag DynOracleConn SignFreeOracle.Separation.Diag.CONVaux

theorem solution (V : MAVerifier) : ∃ p q : Polynomial ℕ, ∀ n m : ℕ, 1 ≤ m → n ≤ m →
    V.witnessLength.eval n ≤ p.eval m ∧
    ∀ (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m))) (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))),
    ∃ A : RandomQuery (Fin (2 ^ m) × ℕ) (Fin (2 ^ m)) (Bits (p.eval m)),
      A.budget (q.eval m) ∧
      ∀ (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m))), maxDegree G ≤ 2 * n →
      ∀ w : Bits (p.eval m),
        A.accept (anyGraphQuery G π) w =
          V.accept (joinedOracle (Function.update Gs m G) (Function.update πs m π))
            (List.replicate n false) ((List.ofFn w).take (V.witnessLength.eval n)) := by
  refine ⟨V.witnessLength, (2 * Polynomial.X + 1) * V.clock ^ 3,
    fun n m _ hnm => ⟨eval_mono _ hnm, fun Gs πs => ?_⟩⟩
  refine ⟨⟨V.randomLength.eval n, fun w r => bind (simCfg V.machine (answerTree m n Gs πs)
      (V.clock.eval n)
      (V.machine.init (tup [List.replicate n false, (List.ofFn w).take (V.witnessLength.eval n),
        List.ofFn r]))) (fun c => .done (cfgAcc c))⟩, ?_, ?_⟩
  · intro w r P
    dsimp only
    rw [cost_bind, cost_done, add_zero]
    refine (simCfg_cost _ _ P ((2 * n + 1) * (V.clock.eval n) ^ 2) _ _ (le_refl _) ?_).trans ?_
    · intro s hs
      simp only [OTM.init, zero_add, Int.toNat_natCast] at hs
      exact (answerTree_cost m n Gs πs s P).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2))
    · have hT : V.clock.eval n ≤ V.clock.eval m := eval_mono _ hnm
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      calc V.clock.eval n * ((2 * n + 1) * V.clock.eval n ^ 2)
          = (2 * n + 1) * V.clock.eval n ^ 3 := by ring
        _ ≤ (2 * m + 1) * V.clock.eval m ^ 3 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hT 3)
  · intro G π hdeg w
    unfold RandomQuery.accept MAVerifier.accept
    rw [List.length_replicate]
    dsimp only
    congr 2
    congr 1
    apply Finset.filter_congr
    intro r _
    rw [run_bind, simCfg_run _ _ _ _ (answerTree_run m n Gs πs G π hdeg)]
    simp only [ProbeTree.run, cfgAcc, decide_eq_true_eq]
    exact Iff.rfl
