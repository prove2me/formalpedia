-- Prove2me | solution 1 for BNS2000.theorem_4_3_and_4_4
-- status  : ACCEPTED   (disprove)
-- author  : @kmehltretter82
-- created : 2026-11-29T19:01:00.187999+00:00
-- url     : https://prove2.me/submissions/b6a96511-5b71-4f52-b6d6-12e716eca9e8

import Definitions.hex_02.hex_e9.Def_BNS2000_Terms

open BNS2000

private def appHead : Term → Term
  | .app r _ => appHead r
  | t => t

private theorem appHead_appMany (t : Term) (rs : List Term) :
    appHead (Term.appMany t rs) = appHead t := by
  induction rs generalizing t <;> simp_all [Term.appMany, appHead]

private def kappaHead : Term → Term
  | .kappa r => kappaHead r
  | t => t

private theorem kappaHead_repeat (t : Term) (k : Nat) :
    kappaHead (kappaRepeat k t) = kappaHead t := by
  induction k <;> simp_all [kappaRepeat, kappaHead]

private theorem appHead_kappa_var (x : Var) (k : Nat) :
    appHead (kappaRepeat k (.var x)) = kappaRepeat k (.var x) := by
  cases k <;> rfl

private def bad : Term := .kappa (.kappa (.bang (.bang (.const .zero))))

private def HasSupportedHead (t : Term) : Prop :=
  (∃ x : Var, kappaHead (appHead t) = .var x) ∨
  (∃ s : Term, appHead t = .kappa (.bang s)) ∨
  (∃ c : Const, appHead t = .const c) ∨
  (∃ s : Term, appHead t = .bang s) ∨
  (∃ x : Var, ∃ s : Term, appHead t = .lam x s)

private theorem eval_supported {t out : Term} {env : List (Var × Term)} {st gr ml : Nat}
    (h : NFEval t env out st gr ml) : HasSupportedHead t := by
  cases h <;> simp [HasSupportedHead, appHead_appMany, appHead_kappa_var, kappaHead_repeat, appHead, kappaHead]

private theorem bad_no_eval (out : Term) (env : List (Var × Term)) (st gr ml : Nat) :
    ¬ NFEval bad env out st gr ml := by
  intro h
  have := eval_supported h
  simp [HasSupportedHead, bad, appHead, kappaHead] at this

private def subterms : Term → List Term
  | .var x => [.var x]
  | .const c => [.const c]
  | .lam x r => .lam x r :: subterms r
  | .app r s => .app r s :: (subterms r ++ subterms s)
  | .bang r => .bang r :: subterms r
  | .kappa r => .kappa r :: subterms r

private theorem subterm_mem {u t : Term} (h : IsSubterm u t) : u ∈ subterms t := by
  rcases h with ⟨p, hp⟩
  induction t generalizing p with
  | var x => cases p <;> simp_all [subtermAt, subterms]
  | const c => cases p <;> simp_all [subtermAt, subterms]
  | lam x r ih | bang r ih | kappa r ih =>
    cases p with
    | nil => simp_all [subtermAt, subterms]
    | cons i p =>
      cases i <;> simp_all [subtermAt, subterms]
      exact Or.inr (ih p hp)
  | app r s ihr ihs =>
    cases p with
    | nil => simp_all [subtermAt, subterms]
    | cons i p =>
      cases i with
      | zero =>
        simp_all [subtermAt, subterms]
        exact Or.inr (Or.inl (ihr p hp))
      | succ i =>
        cases i <;> simp_all [subtermAt, subterms]
        exact Or.inr (Or.inr (ihs p hp))

private theorem bad_typed : HasType bad .iota :=
  HasType.kappa (HasType.kappa (HasType.bang (HasType.bang (HasType.const .zero rfl))))

private theorem bad_R : SatisfiesR bad := by
  intro u hu _ v hv
  have hmem := subterm_mem hu
  simp [subterms, bad] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
    simp [freeVars, freeVarOccurrences] at hv

private theorem bad_no_lam (x : Var) (s : Term) : ¬ IsSubterm (.lam x s) bad := by
  intro h
  have hmem := subterm_mem h
  simp [subterms, bad] at hmem

private theorem bad_RS : IsRSTerm bad := by
  refine ⟨⟨⟨.iota, bad_typed⟩, bad_R, ?_⟩, ?_, ?_⟩
  · intro x s h
    exact (bad_no_lam x s h).elim
  · simp [AllVarsSafeOrGround, allVars, bad]
  · constructor
    · simp [bad, freeVars, freeVarOccurrences]
    · intro x s h
      exact (bad_no_lam x s h).elim

theorem solution : ¬ (
    (∀ (t : Term) (τ : Ty) (env : List (Var × Term)),
      IsRSTerm t →
      isRFree t = true →
      HasType t τ →
      τ.isGround = true →
      IsNumeralEnv env →
      (∀ v ∈ freeVars t, v ∈ env.map Prod.fst) →
      ∃ (out : Term) (steps regs maxLen : Nat),
        NFEval t env out steps regs maxLen ∧
        IsNormalFormOf (substEnv t env) out ∧
        isNumeral out = true ∧
        steps ≤ 2 * termLength t ∧
        regs ≤ termLength t + env.length ∧
        maxLen ≤ termLength t + maxEnvTermLength env) ∧
    (∀ (t : Term) (τ : Ty),
      IsRSTerm t →
      isRFree t = true →
      IsClosed t →
      HasType t τ →
      τ.isGround = true →
      ∃ (out : Term) (steps regs maxLen : Nat),
        NFEval t [] out steps regs maxLen ∧
        IsNormalFormOf t out ∧
        isNumeral out = true ∧
        steps ≤ 2 * termLength t ∧
        regs ≤ termLength t ∧
        maxLen ≤ termLength t)) := by
  intro h
  obtain ⟨out, st, gr, ml, heval, _⟩ := h.2 bad .iota bad_RS rfl rfl bad_typed rfl
  exact bad_no_eval out [] st gr ml heval
