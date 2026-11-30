-- Prove2me | solution 1 for BergerSchwichtenberg1991V2.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-29T19:04:36.309838+00:00
-- url     : https://prove2.me/submissions/835fbef1-bd01-41cb-805c-de41b9f1c8b4

import Definitions.hex_ec.hex_03.Def_BergerSchwichtenberg1991V2_Models
import Theorems.hex_96.hex_7a.Thm_BergerSchwichtenberg1991V2_lemma_4

set_option autoImplicit false

open BergerSchwichtenberg1991V2

universe u

private theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split <;> omega

private theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split <;> omega

private theorem named_le_maxNamedId {n : Nat} {ρ : Ty} {t : Term}
    (h : (⟨.named n, ρ⟩ : Var) ∈ freeVarOccurrences t) : n ≤ maxNamedId t := by
  induction t with
  | var w =>
    have hw : (⟨.named n, ρ⟩ : Var) = w := by simpa [freeVarOccurrences] using h
    rw [← hw]
    exact Nat.le_refl n
  | app r s ihr ihs =>
    simp [freeVarOccurrences] at h
    simp only [maxNamedId]
    cases h with
    | inl hr => exact Nat.le_trans (ihr hr) (nat_le_max_left _ _)
    | inr hs => exact Nat.le_trans (ihs hs) (nat_le_max_right _ _)
  | lam w body ih =>
    rw [freeVarOccurrences, List.mem_filter] at h
    have hle := ih h.1
    cases w with
    | mk wname wty =>
      cases wname with
      | named m =>
        simp only [maxNamedId]
        exact Nat.le_trans hle (nat_le_max_right _ _)
      | indexed _ =>
        simp only [maxNamedId]
        exact hle

private theorem maxNamedId_le_maxNamedIdList {t : Term} {ts : List Term} (ht : t ∈ ts) :
    maxNamedId t ≤ maxNamedIdList ts := by
  induction ts with
  | nil => cases ht
  | cons u rest ih =>
    simp only [maxNamedIdList]
    cases ht with
    | head => exact nat_le_max_left _ _
    | tail _ hrest => exact Nat.le_trans (ih hrest) (nat_le_max_right _ _)

private theorem mem_foldr_freeVarOccurrences {v : Var} {t : Term} {ts : List Term}
    (ht : t ∈ ts) (hv : v ∈ freeVarOccurrences t) :
    v ∈ ts.foldr (fun u acc => freeVarOccurrences u ++ acc) [] := by
  induction ts with
  | nil => cases ht
  | cons u rest ih =>
    simp only [List.foldr]
    cases ht with
    | head => exact List.mem_append_left _ hv
    | tail _ hrest => exact List.mem_append_right _ (ih hrest)

private theorem applySubst_lam_spec (θ : Substitution) (v : Var) (body : Term) :
    ∃ v' : Var,
      v'.ty = v.ty ∧
      applySubst θ (.lam v body) = .lam v' (applySubst (updateSubst θ v (.var v')) body) ∧
      ∀ y ∈ freeVarOccurrences body, y ≠ v → v' ∉ freeVarOccurrences (θ y) := by
  let fvBody := (freeVars body).filter (· != v)
  let imgTerms := fvBody.map θ
  let imgFVs := imgTerms.foldr (fun t acc => freeVarOccurrences t ++ acc) []
  have himg : ∀ y ∈ freeVarOccurrences body, y ≠ v → θ y ∈ imgTerms := by
    intro y hy hyv
    have hy_fv : y ∈ freeVars body := List.mem_eraseDups.2 hy
    have hy_filt : y ∈ fvBody := by
      rw [List.mem_filter]
      exact ⟨hy_fv, by simpa using hyv⟩
    exact List.mem_map_of_mem (f := θ) hy_filt
  rw [applySubst]
  dsimp only
  by_cases hmem : v ∈ imgFVs
  · rw [if_pos hmem]
    let freshId :=
      Nat.max (maxNamedId body) (Nat.max (maxNamedId (.var v)) (maxNamedIdList imgTerms)) + 1
    let v' : Var := ⟨.named freshId, v.ty⟩
    refine ⟨v', rfl, rfl, ?_⟩
    intro y hy hyv hv'
    have hθy : θ y ∈ imgTerms := himg y hy hyv
    have h1 : freshId ≤ maxNamedId (θ y) := named_le_maxNamedId hv'
    have h2 : maxNamedId (θ y) ≤ maxNamedIdList imgTerms := maxNamedId_le_maxNamedIdList hθy
    have h3 : maxNamedIdList imgTerms ≤ Nat.max (maxNamedId (.var v)) (maxNamedIdList imgTerms) :=
      nat_le_max_right _ _
    have h4 :
        Nat.max (maxNamedId (.var v)) (maxNamedIdList imgTerms) ≤
          Nat.max (maxNamedId body) (Nat.max (maxNamedId (.var v)) (maxNamedIdList imgTerms)) :=
      nat_le_max_right _ _
    have hfresh :
        freshId =
          Nat.max (maxNamedId body) (Nat.max (maxNamedId (.var v)) (maxNamedIdList imgTerms)) + 1 :=
      rfl
    omega
  · rw [if_neg hmem]
    refine ⟨v, rfl, rfl, ?_⟩
    intro y hy hyv hv_occ
    exact hmem (mem_foldr_freeVarOccurrences (himg y hy hyv) hv_occ)

private theorem shift_term_eq (k : Index) (t : Term)
    (scope₁ scope₂ : List (Var × Index)) (p : Index)
    (hscope : ∀ z ∈ freeVarOccurrences t,
      (∃ q : Index, binderPath z scope₁ = some q ∧ binderPath z scope₂ = some (zeroIdx ++ q)) ∨
      (binderPath z scope₁ = none ∧ binderPath z scope₂ = none)) :
    nameBindings (k ++ zeroIdx) p (abstractBindings scope₁ p t) =
      nameBindings k (zeroIdx ++ p) (abstractBindings scope₂ (zeroIdx ++ p) t) := by
  induction t generalizing scope₁ scope₂ p with
  | var z =>
    have hz := hscope z (by simp [freeVarOccurrences])
    simp only [abstractBindings]
    rcases hz with ⟨q, hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
    · rw [hb₁, hb₂]
      simp only [nameBindings, List.append_assoc]
    · rw [hb₁, hb₂]
      rfl
  | app u₁ u₂ ih₁ ih₂ =>
    simp only [abstractBindings, nameBindings]
    have h₁ := ih₁ scope₁ scope₂ (p ++ zeroIdx) (fun z hz =>
      hscope z (List.mem_append_left _ hz))
    have h₂ := ih₂ scope₁ scope₂ (p ++ oneIdx) (fun z hz =>
      hscope z (List.mem_append_right _ hz))
    rw [List.append_assoc zeroIdx p zeroIdx, List.append_assoc zeroIdx p oneIdx]
    rw [h₁, h₂]
  | lam z₀ u ih =>
    simp only [abstractBindings, nameBindings]
    have hinv : ∀ z ∈ freeVarOccurrences u,
        (∃ q : Index,
          binderPath z ((z₀, p) :: scope₁) = some q ∧
          binderPath z ((z₀, zeroIdx ++ p) :: scope₂) = some (zeroIdx ++ q)) ∨
        (binderPath z ((z₀, p) :: scope₁) = none ∧
         binderPath z ((z₀, zeroIdx ++ p) :: scope₂) = none) := by
      intro z hz
      by_cases hzz₀ : z = z₀
      · subst hzz₀
        exact Or.inl ⟨p, by simp [binderPath], by simp [binderPath]⟩
      · have hz_lam : z ∈ freeVarOccurrences (.lam z₀ u) := by
          rw [freeVarOccurrences, List.mem_filter]
          exact ⟨hz, by simpa using hzz₀⟩
        simp only [binderPath, hzz₀, ite_false]
        exact hscope z hz_lam
    have hu := ih ((z₀, p) :: scope₁) ((z₀, zeroIdx ++ p) :: scope₂) (p ++ zeroIdx) hinv
    rw [List.append_assoc k zeroIdx p, List.append_assoc zeroIdx p zeroIdx]
    exact congrArg (Term.lam (indexedVar z₀.ty (k ++ (zeroIdx ++ p)))) hu

private inductive SubstVarRel (k : Index) (w : Var)
    (scope₁ scope₂ : List (Var × Index)) (θ₁ θ₂ : Substitution) (y : Var) : Prop where
  | bound (v₁ v₂ : Var) (q : Index) :
      θ₁ y = .var v₁ →
      θ₂ y = .var v₂ →
      v₁.ty = v₂.ty →
      binderPath v₁ scope₁ = some q →
      binderPath v₂ scope₂ = some (zeroIdx ++ q) →
      SubstVarRel k w scope₁ scope₂ θ₁ θ₂ y
  | outer :
      θ₁ y = .var (indexedVar w.ty k) →
      θ₂ y = .var w →
      binderPath (indexedVar w.ty k) scope₁ = none →
      binderPath w scope₂ = some [] →
      SubstVarRel k w scope₁ scope₂ θ₁ θ₂ y
  | freeTerm (t : Term) :
      θ₁ y = t →
      θ₂ y = t →
      (∀ z ∈ freeVarOccurrences t, binderPath z scope₁ = none ∧ binderPath z scope₂ = none) →
      SubstVarRel k w scope₁ scope₂ θ₁ θ₂ y

private theorem applySubst_shift_eq (k : Index) (w : Var) (body : Term)
    (scope₁ scope₂ : List (Var × Index)) (p : Index) (θ₁ θ₂ : Substitution)
    (hrel : ∀ y ∈ freeVarOccurrences body, SubstVarRel k w scope₁ scope₂ θ₁ θ₂ y) :
    nameBindings (k ++ zeroIdx) p (abstractBindings scope₁ p (applySubst θ₁ body)) =
      nameBindings k (zeroIdx ++ p) (abstractBindings scope₂ (zeroIdx ++ p) (applySubst θ₂ body)) := by
  induction body generalizing scope₁ scope₂ p θ₁ θ₂ with
  | var y =>
    have hy := hrel y (by simp [freeVarOccurrences])
    rw [applySubst, applySubst]
    cases hy with
    | bound v₁ v₂ q h₁ h₂ hty hb₁ hb₂ =>
      rw [h₁, h₂]
      simp only [abstractBindings, hb₁, hb₂, nameBindings, hty, List.append_assoc]
    | outer h₁ h₂ hb₁ hb₂ =>
      rw [h₁, h₂]
      simp only [abstractBindings, hb₁, hb₂, nameBindings, List.append_nil]
    | freeTerm t h₁ h₂ hfree =>
      rw [h₁, h₂]
      exact shift_term_eq k t scope₁ scope₂ p (fun z hz => Or.inr (hfree z hz))
  | app s₁ s₂ ih₁ ih₂ =>
    rw [applySubst, applySubst]
    simp only [abstractBindings, nameBindings]
    have h₁ := ih₁ scope₁ scope₂ (p ++ zeroIdx) θ₁ θ₂ (fun y hy =>
      hrel y (List.mem_append_left _ hy))
    have h₂ := ih₂ scope₁ scope₂ (p ++ oneIdx) θ₁ θ₂ (fun y hy =>
      hrel y (List.mem_append_right _ hy))
    rw [List.append_assoc zeroIdx p zeroIdx, List.append_assoc zeroIdx p oneIdx]
    rw [h₁, h₂]
  | lam v sub ih =>
    obtain ⟨v₁, hv₁_ty, hlam₁, hfresh₁⟩ := applySubst_lam_spec θ₁ v sub
    obtain ⟨v₂, hv₂_ty, hlam₂, hfresh₂⟩ := applySubst_lam_spec θ₂ v sub
    rw [hlam₁, hlam₂]
    simp only [abstractBindings, nameBindings]
    let scope₁' := (v₁, p) :: scope₁
    let scope₂' := (v₂, zeroIdx ++ p) :: scope₂
    let θ₁' := updateSubst θ₁ v (.var v₁)
    let θ₂' := updateSubst θ₂ v (.var v₂)
    have hrel' : ∀ y ∈ freeVarOccurrences sub, SubstVarRel k w scope₁' scope₂' θ₁' θ₂' y := by
      intro y hy
      by_cases hyv : y = v
      · subst hyv
        refine SubstVarRel.bound v₁ v₂ p ?_ ?_ (hv₁_ty.trans hv₂_ty.symm) ?_ ?_
        · simp [θ₁', updateSubst]
        · simp [θ₂', updateSubst]
        · simp [scope₁', binderPath]
        · simp [scope₂', binderPath]
      · have hy_lam : y ∈ freeVarOccurrences (.lam v sub) := by
          rw [freeVarOccurrences, List.mem_filter]
          exact ⟨hy, by simpa using hyv⟩
        have h₁_ne : θ₁' y = θ₁ y := by simp [θ₁', updateSubst, hyv]
        have h₂_ne : θ₂' y = θ₂ y := by simp [θ₂', updateSubst, hyv]
        have hnf₁ : v₁ ∉ freeVarOccurrences (θ₁ y) := hfresh₁ y hy hyv
        have hnf₂ : v₂ ∉ freeVarOccurrences (θ₂ y) := hfresh₂ y hy hyv
        cases hrel y hy_lam with
        | bound u₁ u₂ q hu₁ hu₂ huty hb₁ hb₂ =>
          have hu₁v₁ : u₁ ≠ v₁ := by
            intro heq; subst heq; rw [hu₁] at hnf₁; simp [freeVarOccurrences] at hnf₁
          have hu₂v₂ : u₂ ≠ v₂ := by
            intro heq; subst heq; rw [hu₂] at hnf₂; simp [freeVarOccurrences] at hnf₂
          exact SubstVarRel.bound u₁ u₂ q (h₁_ne.trans hu₁) (h₂_ne.trans hu₂) huty
            (by simp [scope₁', binderPath, hu₁v₁, hb₁])
            (by simp [scope₂', binderPath, hu₂v₂, hb₂])
        | outer hu₁ hu₂ hb₁ hb₂ =>
          have hxk_ne : indexedVar w.ty k ≠ v₁ := by
            intro heq; rw [hu₁, ← heq] at hnf₁; simp [freeVarOccurrences] at hnf₁
          have hw_ne : w ≠ v₂ := by
            intro heq; subst heq; rw [hu₂] at hnf₂; simp [freeVarOccurrences] at hnf₂
          exact SubstVarRel.outer (h₁_ne.trans hu₁) (h₂_ne.trans hu₂)
            (by simp [scope₁', binderPath, hxk_ne, hb₁])
            (by simp [scope₂', binderPath, hw_ne, hb₂])
        | freeTerm t hu₁ hu₂ hfree =>
          refine SubstVarRel.freeTerm t (h₁_ne.trans hu₁) (h₂_ne.trans hu₂) ?_
          intro z hz
          have ⟨hb₁, hb₂⟩ := hfree z hz
          have hzv₁ : z ≠ v₁ := by
            intro heq; subst heq; rw [hu₁] at hnf₁; exact hnf₁ hz
          have hzv₂ : z ≠ v₂ := by
            intro heq; subst heq; rw [hu₂] at hnf₂; exact hnf₂ hz
          exact ⟨by simp [scope₁', binderPath, hzv₁, hb₁],
                 by simp [scope₂', binderPath, hzv₂, hb₂]⟩
    have hsub := ih scope₁' scope₂' (p ++ zeroIdx) θ₁' θ₂' hrel'
    rw [hv₁_ty, hv₂_ty, List.append_assoc k zeroIdx p, List.append_assoc zeroIdx p zeroIdx]
    exact congrArg (Term.lam (indexedVar v.ty (k ++ (zeroIdx ++ p)))) hsub

private theorem emb_applySubst_lam (θ : Substitution) (x : Var) (body : Term) (k : Index) :
    Term.lam (indexedVar x.ty k)
      (EMB (applySubst (updateSubst θ x (.var (indexedVar x.ty k))) body) (appendIdx k zeroIdx)) =
    EMB (applySubst θ (.lam x body)) k := by
  obtain ⟨w, hw_ty, hlam, hfresh⟩ := applySubst_lam_spec θ x body
  rw [hlam]
  simp only [EMB, alphaRename, abstractBindings, nameBindings, appendIdx, List.nil_append,
    List.append_nil, hw_ty]
  apply congrArg (Term.lam (indexedVar x.ty k))
  have hrel : ∀ y ∈ freeVarOccurrences body,
      SubstVarRel k w [] [(w, [])]
        (updateSubst θ x (.var (indexedVar w.ty k)))
        (updateSubst θ x (.var w)) y := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      refine SubstVarRel.outer ?_ ?_ rfl ?_
      · simp [updateSubst]
      · simp [updateSubst]
      · simp [binderPath]
    · refine SubstVarRel.freeTerm (θ y) ?_ ?_ ?_
      · simp [updateSubst, hyx]
      · simp [updateSubst, hyx]
      · intro z hz
        have hzw : z ≠ w := by
          intro heq; subst heq; exact hfresh y hy hyx hz
        exact ⟨rfl, by simp [binderPath, hzw]⟩
  have hbody := applySubst_shift_eq k w body [] [(w, [])] []
    (updateSubst θ x (.var (indexedVar w.ty k)))
    (updateSubst θ x (.var w)) hrel
  rw [hw_ty] at hbody
  simpa [List.append_nil] using hbody

private theorem neutral_hasType_eq {τ₁ τ₂ : Ty} {t : Term}
    (hn : IsLongBetaNeutral τ₁ t) (ht : HasType t τ₂) : τ₁ = τ₂ := by
  induction t generalizing τ₁ τ₂ with
  | var y =>
    cases hn
    cases ht
    rfl
  | app u v ihu _ =>
    cases hn with
    | app hnu _ =>
      cases ht with
      | app htu _ =>
        have h := ihu hnu htu
        injection h with _ hcod
  | lam _ _ _ => cases hn

private theorem f_extract_congr (M : AdmissibleModel.{u}) {f f' : M.Dom M.tyF}
    (hf : M.eqM M.tyF f f') : M.eqM .base (M.f_extract f) (M.f_extract f') :=
  M.appM_congr (M.eqM_refl _ M.extract) (M.appM_congr (M.eqM_refl _ M.funOp) hf)

private theorem f_app_congr (M : AdmissibleModel.{u}) {f f' g g' : M.Dom M.tyF}
    (hf : M.eqM M.tyF f f') (hg : M.eqM M.tyF g g') :
    M.eqM M.tyF (M.f_app f g) (M.f_app f' g') :=
  M.appM_congr (M.eqM_refl _ M.emb)
    (M.appM_congr
      (M.appM_congr (M.eqM_refl _ M.appCode) (f_extract_congr M hf))
      (f_extract_congr M hg))

private theorem normal_of_baseNeutral (M : AdmissibleModel.{u}) {r : Term} (θ : Substitution)
    (ht : HasType r .base)
    (hneut_eq : M.eqM .base (M.eval ht (M.etaSubst θ))
      (M.appM (M.psi .base) (M.appM M.emb (M.codeTerm (applySubst θ r))))) :
    M.eqM M.tyF
      (M.appM (M.phi .base) (M.eval ht (M.etaSubst θ)))
      (M.appM M.emb (M.codeTerm (applySubst θ r))) ∧
    (∀ hbase : Ty.base = .base,
      M.eqM .base
        (hbase ▸ M.eval ht (M.etaSubst θ))
        (M.codeTerm (EXTRACT (EMB (applySubst θ r))))) := by
  let u := applySubst θ r
  have h4 := lemma_4 M
  have heval_fext : M.eqM .base (M.eval ht (M.etaSubst θ))
      (M.f_extract (M.appM M.emb (M.codeTerm u))) :=
    M.eqM_trans _ hneut_eq (M.psi_base (M.appM M.emb (M.codeTerm u)))
  refine ⟨?_, ?_⟩
  · exact M.eqM_trans _
      (M.appM_congr (M.eqM_refl _ M.emb) heval_fext)
      (h4.2.1 u)
  · intro hbase
    rw [Subsingleton.elim hbase rfl]
    exact M.eqM_trans _ heval_fext (h4.1 u)

private theorem lemma_5_main (M : AdmissibleModel.{u}) :
    ∀ (r : Term) (ρ : Ty) (θ : Substitution),
      (IsLongBetaNeutral ρ r →
        ∀ ht : HasType r ρ,
          M.eqM ρ (M.eval ht (M.etaSubst θ))
            (M.appM (M.psi ρ) (M.appM M.emb (M.codeTerm (applySubst θ r))))) ∧
      (IsLongBetaNormal ρ r →
        ∀ ht : HasType r ρ,
          M.eqM M.tyF
            (M.appM (M.phi ρ) (M.eval ht (M.etaSubst θ)))
            (M.appM M.emb (M.codeTerm (applySubst θ r))) ∧
          (∀ hbase : ρ = .base,
            M.eqM .base
              (hbase ▸ M.eval ht (M.etaSubst θ))
              (M.codeTerm (EXTRACT (EMB (applySubst θ r)))))) := by
  intro r
  induction r with
  | var y =>
    intro ρ θ
    have hneut_case : IsLongBetaNeutral ρ (.var y) →
        ∀ ht : HasType (.var y) ρ,
          M.eqM ρ (M.eval ht (M.etaSubst θ))
            (M.appM (M.psi ρ) (M.appM M.emb (M.codeTerm (applySubst θ (.var y))))) := by
      intro _ ht
      cases ht
      rw [applySubst]
      exact M.eval_var y (M.etaSubst θ)
    refine ⟨hneut_case, ?_⟩
    intro hnorm ht
    cases hnorm with
    | baseNeutral hneut =>
      exact normal_of_baseNeutral M θ ht (hneut_case hneut ht)
  | app t s iht ihs =>
    intro ρ θ
    have hneut_case : IsLongBetaNeutral ρ (.app t s) →
        ∀ ht : HasType (.app t s) ρ,
          M.eqM ρ (M.eval ht (M.etaSubst θ))
            (M.appM (M.psi ρ) (M.appM M.emb (M.codeTerm (applySubst θ (.app t s))))) := by
      intro hneut ht
      cases hneut with
      | @app _ _ σ₁ _ hneut_t hnorm_s =>
        cases ht with
        | @app _ _ σ₂ _ ht_t ht_s =>
          have hσ : Ty.arr σ₁ ρ = Ty.arr σ₂ ρ := neutral_hasType_eq hneut_t ht_t
          injection hσ with hσ_eq _
          subst hσ_eq
          have ht_eq := (iht (.arr σ₁ ρ) θ).1 hneut_t ht_t
          have hs_eq := ((ihs σ₁ θ).2 hnorm_s ht_s).1
          have h1 := M.eval_app ht_t ht_s (M.etaSubst θ)
          have h2 := M.appM_congr ht_eq (M.eqM_refl _ (M.eval ht_s (M.etaSubst θ)))
          have h3 := M.psi_arr σ₁ ρ
            (M.appM M.emb (M.codeTerm (applySubst θ t)))
            (M.eval ht_s (M.etaSubst θ))
          have h4 := M.appM_congr (M.eqM_refl _ (M.psi ρ))
            (f_app_congr M (M.eqM_refl _ (M.appM M.emb (M.codeTerm (applySubst θ t)))) hs_eq)
          have h5 := M.appM_congr (M.eqM_refl _ (M.psi ρ))
            ((lemma_4 M).2.2.1 (applySubst θ t) (applySubst θ s))
          rw [applySubst]
          exact M.eqM_trans _ h1
            (M.eqM_trans _ h2
              (M.eqM_trans _ h3
                (M.eqM_trans _ h4 h5)))
    refine ⟨hneut_case, ?_⟩
    intro hnorm ht
    cases hnorm with
    | baseNeutral hneut =>
      exact normal_of_baseNeutral M θ ht (hneut_case hneut ht)
  | lam x body ih =>
    intro ρ θ
    refine ⟨(by intro hneut; cases hneut), ?_⟩
    intro hnorm ht
    cases hnorm with
    | baseNeutral hneut =>
      exact False.elim ((fun {τ} (h : IsLongBetaNeutral τ (.lam x body)) => by cases h) hneut)
    | @lam _ σ _ hnorm_body =>
      refine ⟨?_, fun hbase => by cases hbase⟩
      cases ht with
      | lam _ ht_body =>
        let a := M.eval (.lam x ht_body) (M.etaSubst θ)
        obtain ⟨step, hstep_app, hphi_eq⟩ := M.phi_arr x.ty σ a
        refine M.eqM_trans _ hphi_eq ((lemma_4 M).2.2.2 step (applySubst θ (.lam x body)) ?_)
        intro k
        let xk := indexedVar x.ty k
        let θ' := updateSubst θ x (.var xk)
        let val_k := M.appM (M.psi x.ty) (M.appM M.emb (M.codeTerm (.var xk)))
        have hstep_k := hstep_app (M.codeIdx k)
        have hmvar_eq : M.eqM x.ty
            (M.appM (M.psi x.ty) (M.appM M.emb (M.appM (M.mvar x.ty) (M.codeIdx k))))
            val_k :=
          M.appM_congr (M.eqM_refl _ (M.psi x.ty))
            (M.appM_congr (M.eqM_refl _ M.emb) (M.law_mvar x.ty k))
        have ha_arg : M.eqM σ
            (M.appM a (M.appM (M.psi x.ty) (M.appM M.emb (M.appM (M.mvar x.ty) (M.codeIdx k)))))
            (M.eval ht_body (M.etaSubst θ')) := by
          have henv : M.updateEnv (M.etaSubst θ) x val_k = M.etaSubst θ' := by
            funext y
            by_cases hyx : y = x
            · subst hyx
              simp [LambdaModel.updateEnv, AdmissibleModel.etaSubst, θ', updateSubst, val_k, xk]
            · simp [LambdaModel.updateEnv, AdmissibleModel.etaSubst, θ', updateSubst, hyx]
          refine M.eqM_trans _ (M.appM_congr (M.eqM_refl _ a) hmvar_eq) ?_
          rw [← henv]
          exact M.eval_lam x ht_body (M.etaSubst θ) val_k
        have hbody_ih := ((ih σ θ').2 hnorm_body ht_body).1
        have hphi_body : M.eqM M.tyF
            (M.appM (M.phi σ)
              (M.appM a (M.appM (M.psi x.ty) (M.appM M.emb (M.appM (M.mvar x.ty) (M.codeIdx k))))))
            (M.appM M.emb (M.codeTerm (applySubst θ' body))) :=
          M.eqM_trans _ (M.appM_congr (M.eqM_refl _ (M.phi σ)) ha_arg) hbody_ih
        have hfun_body : M.eqM .base
            (M.appM
              (M.appM M.funOp
                (M.appM (M.phi σ)
                  (M.appM a (M.appM (M.psi x.ty) (M.appM M.emb (M.appM (M.mvar x.ty) (M.codeIdx k)))))))
              (M.appM (M.appM M.append (M.codeIdx k)) (M.codeIdx zeroIdx)))
            (M.codeTerm (EMB (applySubst θ' body) (appendIdx k zeroIdx))) :=
          M.eqM_trans _
            (M.appM_congr
              (M.appM_congr (M.eqM_refl _ M.funOp) hphi_body)
              (M.law_append k zeroIdx))
            (M.law_fun (applySubst θ' body) (appendIdx k zeroIdx))
        have habst_k : M.eqM .base (M.appM step (M.codeIdx k))
            (M.codeTerm (.lam xk (EMB (applySubst θ' body) (appendIdx k zeroIdx)))) :=
          M.eqM_trans _ hstep_k
            (M.eqM_trans _
              (M.appM_congr (M.eqM_refl _ (M.appM (M.abst x.ty) (M.codeIdx k))) hfun_body)
              (M.law_abst x.ty k (EMB (applySubst θ' body) (appendIdx k zeroIdx))))
        rw [← emb_applySubst_lam θ x body k]
        exact habst_k

theorem solution (M : AdmissibleModel.{u}) {ρ : Ty} {r : Term} (θ : Substitution)
    (ht : HasType r ρ) (hnorm : IsLongBetaNormal ρ r) (_hθ : IsWellTypedSubst θ) :
    M.eqM M.tyF
      (M.appM (M.phi ρ) (M.eval ht (M.etaSubst θ)))
      (M.appM M.emb (M.codeTerm (applySubst θ r))) ∧
    (∀ hbase : ρ = .base,
      M.eqM .base
        (hbase ▸ M.eval ht (M.etaSubst θ))
        (M.codeTerm (EXTRACT (EMB (applySubst θ r))))) :=
  (lemma_5_main M r ρ θ).2 hnorm ht
