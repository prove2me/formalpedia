-- Prove2me | solution 1 for AehligSchwichtenberg2002V2.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T15:43:23.557311+00:00
-- url     : https://prove2.me/submissions/91131b53-b852-40f2-b544-8aa9e29b551e

import Mathlib
import Definitions.hex_97.hex_09.Def_AehligSchwichtenberg2002V2_Syntax

section -- LambdaToken


namespace AehligSchwichtenberg2002V2

/-- Free occurrences are contained in any typing context. This works with
the platform's set-extensional unions, including nonminimal contexts. -/
theorem type_free_occ_subset {Γ : Context} {t : Term} {τ : Ty} (h : HasType Γ t τ) :
    ∀ v ∈ freeVarOccurrences t, v ∈ Γ := by
  induction h with
  | var x hu =>
    intro v hv
    have hvx : v = x := by simpa [freeVarOccurrences] using hv
    subst v
    exact (hu.2 x).2 (Or.inr (by simp))
  | const => simp [freeVarOccurrences]
  | lam x hu _ ih =>
    intro v hv
    have h := (hu v).1 (ih v (List.mem_filter.mp hv).1)
    have hn : v ≠ x := by simpa using (List.mem_filter.mp hv).2
    exact h.resolve_right (by simpa using hn)
  | app hu _ _ ih₁ ih₂ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    exact (hu.2 v).2 (hv.imp (ih₁ v) (ih₂ v))
  | pair _ _ ih₁ ih₂ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    exact hv.elim (ih₁ v) (ih₂ v)
  | projLeft _ ih =>
    intro v hv
    apply ih
    simpa [freeVarOccurrences] using hv
  | projRight _ ih =>
    intro v hv
    apply ih
    simpa [freeVarOccurrences] using hv
  | boolElim hu _ _ _ ih₁ ih₂ ih₃ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    exact (hu.2 v).2 (hv.imp (ih₁ v) (fun h => h.elim (ih₂ v) (ih₃ v)))
  | tensorElim x y _ hbody hu _ _ ih₁ ih₂ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append, List.mem_filter, bne_iff_ne] at hv
    apply (hu.2 v).2
    rcases hv with hv | ⟨⟨hv, hy⟩, hx⟩
    · exact Or.inl (ih₁ v hv)
    · apply Or.inr
      exact ((hbody.2 v).1 (ih₂ v hv)).resolve_right (by simp [hx,hy])
  | listElim _ _ ih₁ ih₂ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    exact hv.elim (ih₁ v) (fun hv₂ => False.elim (List.not_mem_nil (ih₂ v hv₂)))

private def ValidTy : Ty → Prop
  | .diamond => False
  | .bool => True
  | .lolli σ τ => ValidTy σ → ValidTy τ
  | .tensor σ τ => ValidTy σ ∧ ValidTy τ
  | .prod σ τ => ValidTy σ ∧ ValidTy τ
  | .list _ => True

/-- Interpret token type as false. Types are inhabited symbolically when all
actual free variables are inhabited in this model. -/
private theorem typing_sound_free {Γ : Context} {t : Term} {τ : Ty} (ht : HasType Γ t τ) :
    (∀ v ∈ freeVarOccurrences t, ValidTy v.ty) → ValidTy τ := by
  induction ht with
  | var x _ =>
    intro h
    exact h x (by simp [freeVarOccurrences])
  | const _ c =>
    intro _
    cases c <;> simp [Constructor.ty, ValidTy]
    exact And.intro
  | lam x _ _ ih =>
    intro h hx
    apply ih
    intro v hv
    by_cases he : v = x
    · simpa [he] using hx
    · exact h v (by simp [freeVarOccurrences, hv, he])
  | app _ _ _ ihf iha =>
    intro h
    exact (ihf (fun v hv => h v (by simp [freeVarOccurrences,hv])))
      (iha (fun v hv => h v (by simp [freeVarOccurrences,hv])))
  | pair _ _ ih₁ ih₂ =>
    intro h
    exact ⟨ih₁ (fun v hv => h v (by simp [freeVarOccurrences,hv])),
           ih₂ (fun v hv => h v (by simp [freeVarOccurrences,hv]))⟩
  | projLeft _ ih =>
    intro h
    exact (ih (fun v hv => h v (by simp [freeVarOccurrences,hv]))).1
  | projRight _ ih =>
    intro h
    exact (ih (fun v hv => h v (by simp [freeVarOccurrences,hv]))).2
  | boolElim _ _ _ _ _ ih _ =>
    intro h
    exact ih (fun v hv => h v (by simp [freeVarOccurrences,hv]))
  | tensorElim x y _ _ _ _ _ ih₁ ih₂ =>
    intro h
    have hxy := ih₁ (fun v hv => h v (by simp [freeVarOccurrences,hv]))
    apply ih₂
    intro v hv
    by_cases hx : v = x
    · simpa [hx] using hxy.1
    · by_cases hy : v = y
      · simpa [hy] using hxy.2
      · exact h v (by simp [freeVarOccurrences,hv,hx,hy])
  | listElim =>
    exact fun _ h => h

theorem token_has_free_variable {Γ : Context} {t : Term} (ht : HasType Γ t .diamond) :
    Γ ≠ [] ∧ freeVars t ≠ [] := by
  constructor
  · intro hz
    exact typing_sound_free ht (fun v hv => False.elim
      (List.not_mem_nil (hz ▸ type_free_occ_subset ht v hv)))
  · intro hz
    apply typing_sound_free ht
    intro v hv
    have h : v ∈ freeVars t := by simpa [freeVars] using hv
    exact False.elim (List.not_mem_nil (hz ▸ h))

end AehligSchwichtenberg2002V2

end

section -- LambdaContext


namespace AehligSchwichtenberg2002V2

private def leftCtx (Γ S : Context) : Context := Γ.filter (fun v => !S.contains v)
private def rightCtx (Γ S : Context) : Context := Γ.filter S.contains

private theorem leftCtx_mem {v : Var} {Γ S : Context} :
    v ∈ leftCtx Γ S ↔ v ∈ Γ ∧ v ∉ S := by simp [leftCtx]

private theorem rightCtx_mem {v : Var} {Γ S : Context} :
    v ∈ rightCtx Γ S ↔ v ∈ Γ ∧ v ∈ S := by simp [rightCtx]

private theorem partitionCtx (Γ S : Context) :
    IsDisjointCtxUnion (leftCtx Γ S) (rightCtx Γ S) Γ := by
  constructor
  · intro v hl hr
    exact (leftCtx_mem.mp hl).2 (rightCtx_mem.mp hr).2
  · intro v
    rw [leftCtx_mem,rightCtx_mem]
    by_cases hv : v ∈ S <;> simp [hv]

theorem union_append (Γ₁ Γ₂ : Context) : IsCtxUnion Γ₁ Γ₂ (Γ₁ ++ Γ₂) := by
  intro v
  simp only [List.mem_append]

theorem free_tensor_binders {v x y : Var} {s : Term} :
    v ∈ freeVarOccurrences (.lam x (.lam y s)) ↔
      v ∈ freeVarOccurrences s ∧ v ≠ x ∧ v ≠ y := by
  simp [freeVarOccurrences, and_assoc, and_comm]

/-- A typable term can be typed in any context containing its free
occurrences. For tensor elimination, extra context entries that would
conflict with the continuation binders are allocated to the scrutinee. -/
theorem type_in_context_of_free_occurrences {Γ : Context} {t : Term} {τ : Ty}
    (h : HasType Γ t τ) (Δ : Context)
    (hΔ : ∀ v ∈ freeVarOccurrences t, v ∈ Δ) : HasType Δ t τ := by
  induction h generalizing Δ with
  | var x hu =>
    have hx := hΔ x (by simp [freeVarOccurrences])
    apply HasType.var (Γ := leftCtx Δ [x]) x
    refine ⟨?_,?_⟩
    · intro v hl hr
      exact (leftCtx_mem.mp hl).2 hr
    · intro v
      rw [leftCtx_mem]
      have hv : v ∈ [x] → v ∈ Δ := by
        intro hm
        have h : v = x := by simpa using hm
        simpa [h] using hx
      tauto
  | const _ c => exact .const Δ c
  | lam x hu ht ih =>
    apply HasType.lam (Γ' := Δ ++ [x]) x (union_append Δ [x])
    apply ih
    intro v hv
    by_cases hx : v = x
    · simp [hx]
    · exact List.mem_append_left _ (hΔ v (by simp [freeVarOccurrences,hv,hx]))
  | @app Γ₁ Γ₂ Γ t s τ ρ hu ht hs iht ihs =>
    let S := freeVarOccurrences s
    refine .app (partitionCtx Δ S) (iht _ ?_) (ihs _ ?_)
    · intro v hv
      refine leftCtx_mem.mpr ⟨hΔ v (by simp [freeVarOccurrences,hv]), ?_⟩
      exact fun hvs => hu.1 v (type_free_occ_subset ht v hv) (type_free_occ_subset hs v hvs)
    · intro v hv
      exact rightCtx_mem.mpr ⟨hΔ v (by simp [freeVarOccurrences,hv]), hv⟩
  | pair ht hs iht ihs =>
    exact .pair (iht _ (fun v hv => hΔ v (by simp [freeVarOccurrences,hv])))
      (ihs _ (fun v hv => hΔ v (by simp [freeVarOccurrences,hv])))
  | projLeft h ih =>
    exact .projLeft (ih _ (fun v hv => hΔ v (by simp [freeVarOccurrences,hv])))
  | projRight h ih =>
    exact .projRight (ih _ (fun v hv => hΔ v (by simp [freeVarOccurrences,hv])))
  | @boolElim Γ₁ Γ₂ Γ t s r τ hu ht hs hr iht ihs ihr =>
    let S := freeVarOccurrences s ++ freeVarOccurrences r
    refine .boolElim (partitionCtx Δ S) (iht _ ?_) (ihs _ ?_) (ihr _ ?_)
    · intro v hv
      refine leftCtx_mem.mpr ⟨hΔ v (by simp [freeVarOccurrences,hv]),?_⟩
      intro hvr
      have hm := (List.mem_append.mp hvr).elim (type_free_occ_subset hs v) (type_free_occ_subset hr v)
      exact hu.1 v (type_free_occ_subset ht v hv) hm
    · intro v hv
      exact rightCtx_mem.mpr ⟨hΔ v (by simp [freeVarOccurrences,hv]),List.mem_append_left _ hv⟩
    · intro v hv
      exact rightCtx_mem.mpr ⟨hΔ v (by simp [freeVarOccurrences,hv]),List.mem_append_right _ hv⟩
  | @tensorElim Γ₁ Γ₂ Γ₂' Γ t s x y σ hxy hctx hu ht hs iht ihs =>
    let S := freeVarOccurrences (.lam x (.lam y s))
    let R := rightCtx Δ S
    have hbind : IsDisjointCtxUnion R [x,y] (R ++ [x,y]) := by
      refine ⟨?_,union_append _ _⟩
      intro v hv hb
      have hfree := free_tensor_binders.mp (rightCtx_mem.mp hv).2
      simp [hfree.2.1,hfree.2.2] at hb
    refine .tensorElim x y hxy hbind (partitionCtx Δ S) (iht _ ?_) (ihs _ ?_)
    · intro v hv
      refine leftCtx_mem.mpr ⟨hΔ v (List.mem_append_left _ hv),?_⟩
      intro hsfree
      have hm := free_tensor_binders.mp hsfree
      have hc : v ∈ Γ₂ := ((hctx.2 v).1 (type_free_occ_subset hs v hm.1)).resolve_right
        (by simp [hm.2.1,hm.2.2])
      exact hu.1 v (type_free_occ_subset ht v hv) hc
    · intro v hv
      by_cases hx : v = x
      · simp [hx]
      · by_cases hy : v = y
        · simp [hy]
        · have hf : v ∈ S := free_tensor_binders.mpr ⟨hv,hx,hy⟩
          exact List.mem_append_left _ (rightCtx_mem.mpr ⟨hΔ v (List.mem_append_right _ hf),hf⟩)
  | listElim ht hs iht ihs =>
    exact .listElim (iht _ (fun v hv => hΔ v (List.mem_append_left _ hv))) hs

theorem type_in_free_occurrence_context {Γ : Context} {t : Term} {τ : Ty}
    (ht : HasType Γ t τ) : HasType (freeVarOccurrences t) t τ :=
  type_in_context_of_free_occurrences ht _ (fun _ h => h)

end AehligSchwichtenberg2002V2

end

section -- LambdaSubstFree


namespace AehligSchwichtenberg2002V2

theorem free_id_le_max {t : Term} {v : Var} (h : v ∈ freeVarOccurrences t) :
    v.id ≤ maxVarId t := by
  induction t with
  | var w =>
    have he : v = w := by simpa [freeVarOccurrences] using h
    simp [maxVarId, he]
  | const c => simp [freeVarOccurrences] at h
  | lam w body ih =>
    have h' := ih (List.mem_filter.mp h).1
    exact h'.trans (Nat.le_max_right _ _)
  | pair r s ihr ihs =>
    rcases List.mem_append.mp h with hr | hs
    · exact (ihr hr).trans (Nat.le_max_left _ _)
    · exact (ihs hs).trans (Nat.le_max_right _ _)
  | app r s ihr ihs =>
    rcases List.mem_append.mp h with hr | hs
    · exact (ihr hr).trans (Nat.le_max_left _ _)
    · exact (ihs hs).trans (Nat.le_max_right _ _)
  | brace t ih => exact ih h

theorem free_fresh {t : Term} {v : Var} (h : maxVarId t < v.id) :
    v ∉ freeVarOccurrences t :=
  fun hmem => (not_le_of_gt h) (free_id_le_max hmem)

set_option maxHeartbeats 800000 in
theorem mem_free_rename {t : Term} {x y v : Var} (hf : maxVarId t < y.id) :
    v ∈ freeVarOccurrences (renameFreeVar t x y) ↔
      (v ∈ freeVarOccurrences t ∧ v ≠ x) ∨ (v = y ∧ x ∈ freeVarOccurrences t) := by
  induction t with
  | var w =>
    by_cases he : w = x
    · simp [renameFreeVar,freeVarOccurrences,he]
    · simp [renameFreeVar,freeVarOccurrences,he,Ne.symm he]
      intro hv
      exact hv ▸ he
  | const c => simp [renameFreeVar,freeVarOccurrences]
  | lam w b ih =>
    by_cases he : w = x
    · subst w
      simp [renameFreeVar,freeVarOccurrences]
    · have hb : maxVarId b < y.id := (Nat.le_max_right _ _).trans_lt hf
      have hwy : w ≠ y :=
        fun eq => (Nat.ne_of_lt ((Nat.le_max_left w.id (maxVarId b)).trans_lt hf))
          (congrArg Var.id eq)
      simp only [renameFreeVar, beq_iff_eq, he, if_false, freeVarOccurrences, List.mem_filter,
                 bne_iff_ne]
      rw [ih hb]
      by_cases hw : v = w
      · subst v
        simp [he,hwy]
      · simp [hw, Ne.symm he] <;> tauto
  | pair r s ihr ihs =>
    have hr : maxVarId r < y.id := (Nat.le_max_left _ _).trans_lt hf
    have hs : maxVarId s < y.id := (Nat.le_max_right _ _).trans_lt hf
    simp only [renameFreeVar,freeVarOccurrences,List.mem_append]
    constructor
    · intro h
      rcases h with h | h
      · rcases (ihr hr).mp h with ⟨h,hv⟩ | ⟨hv,h⟩
        · exact Or.inl ⟨Or.inl h,hv⟩
        · exact Or.inr ⟨hv,Or.inl h⟩
      · rcases (ihs hs).mp h with ⟨h,hv⟩ | ⟨hv,h⟩
        · exact Or.inl ⟨Or.inr h,hv⟩
        · exact Or.inr ⟨hv,Or.inr h⟩
    · intro h
      rcases h with ⟨(hl|hr'),hv⟩ | ⟨hv,(hl|hr')⟩
      · exact Or.inl ((ihr hr).mpr (Or.inl ⟨hl,hv⟩))
      · exact Or.inr ((ihs hs).mpr (Or.inl ⟨hr',hv⟩))
      · exact Or.inl ((ihr hr).mpr (Or.inr ⟨hv,hl⟩))
      · exact Or.inr ((ihs hs).mpr (Or.inr ⟨hv,hr'⟩))
  | app r s ihr ihs =>
    have hr : maxVarId r < y.id := (Nat.le_max_left _ _).trans_lt hf
    have hs : maxVarId s < y.id := (Nat.le_max_right _ _).trans_lt hf
    simp only [renameFreeVar,freeVarOccurrences,List.mem_append]
    constructor
    · intro h
      rcases h with h | h
      · rcases (ihr hr).mp h with ⟨h,hv⟩ | ⟨hv,h⟩
        · exact Or.inl ⟨Or.inl h,hv⟩
        · exact Or.inr ⟨hv,Or.inl h⟩
      · rcases (ihs hs).mp h with ⟨h,hv⟩ | ⟨hv,h⟩
        · exact Or.inl ⟨Or.inr h,hv⟩
        · exact Or.inr ⟨hv,Or.inr h⟩
    · intro h
      rcases h with ⟨(hl|hr'),hv⟩ | ⟨hv,(hl|hr')⟩
      · exact Or.inl ((ihr hr).mpr (Or.inl ⟨hl,hv⟩))
      · exact Or.inr ((ihs hs).mpr (Or.inl ⟨hr',hv⟩))
      · exact Or.inl ((ihr hr).mpr (Or.inr ⟨hv,hl⟩))
      · exact Or.inr ((ihs hs).mpr (Or.inr ⟨hv,hr'⟩))
  | brace t ih =>
    exact ih hf

/-- Fresh renaming agrees with substituting a singleton variable. -/
theorem subst_var_eq_rename {t : Term} {x y : Var} (hy : maxVarId t < y.id) (bound : Nat) :
    substAux bound t x (.var y) = renameFreeVar t x y := by
  induction t generalizing bound with
  | var v => simp [substAux,renameFreeVar]
  | const => simp [substAux,renameFreeVar]
  | lam a t ih =>
    have ha : a ≠ y :=
      fun eq => (Nat.ne_of_lt ((Nat.le_max_left a.id (maxVarId t)).trans_lt hy))
        (congrArg Var.id eq)
    have ht : maxVarId t < y.id := (Nat.le_max_right _ _).trans_lt hy
    by_cases hax : a = x
    · simp [substAux,renameFreeVar,hax]
    · simp [substAux,renameFreeVar,hax,freeVarOccurrences,ha,ih ht]
  | app r s ihr ihs =>
    have a : maxVarId r < y.id := (Nat.le_max_left _ _).trans_lt hy
    have b : maxVarId s < y.id := (Nat.le_max_right _ _).trans_lt hy
    simp [substAux,renameFreeVar,ihr a,ihs b]
  | pair r s ihr ihs =>
    have a : maxVarId r < y.id := (Nat.le_max_left _ _).trans_lt hy
    have b : maxVarId s < y.id := (Nat.le_max_right _ _).trans_lt hy
    simp [substAux,renameFreeVar,ihr a,ihs b]
  | brace r ih => simp [substAux,renameFreeVar,ih hy]

/-- Free-variable membership after the exact platform substitution. The
support of the argument is added only when the substituted name was free. -/
theorem mem_free_subst_aux (t : Term) (bound : Nat) (x v : Var) (s : Term) :
    v ∈ freeVarOccurrences (substAux bound t x s) ↔
      (v ∈ freeVarOccurrences t ∧ v ≠ x) ∨
        (x ∈ freeVarOccurrences t ∧ v ∈ freeVarOccurrences s) := by
  induction t using (measure rawSize).wf.induction generalizing bound with
  | h t ih =>
    cases t with
    | var w =>
      by_cases hw : w = x
      · simp [substAux,freeVarOccurrences,hw]
      · simp [substAux,freeVarOccurrences,hw,Ne.symm hw]
        intro hv
        exact hv ▸ hw
    | const c => simp [substAux,freeVarOccurrences]
    | pair a b =>
      have ha : rawSize a < rawSize (.pair a b) := by simp [rawSize]
      have hb : rawSize b < rawSize (.pair a b) := by simp [rawSize]
      simp only [substAux,freeVarOccurrences,List.mem_append,ih a ha bound,ih b hb bound]
      tauto
    | app a b =>
      have ha : rawSize a < rawSize (.app a b) := by simp [rawSize]
      have hb : rawSize b < rawSize (.app a b) := by simp [rawSize]
      simp only [substAux,freeVarOccurrences,List.mem_append,ih a ha bound,ih b hb bound]
      tauto
    | brace a =>
      have ha : rawSize a < rawSize (.brace a) := by simp [rawSize]
      simpa only [substAux,freeVarOccurrences] using (ih a ha bound)
    | lam a b =>
      by_cases hax : a = x
      · subst a
        simp [substAux,freeVarOccurrences]
      · by_cases has : a ∈ freeVarOccurrences s
        · let f := Nat.max bound (Nat.max (maxVarId b) (Nat.max (maxVarId s) x.id)) + 1
          let y : Var := ⟨f,a.ty⟩
          have hyb : maxVarId b < y.id := Nat.lt_succ_of_le
            ((Nat.le_max_left (maxVarId b) _).trans (Nat.le_max_right bound _))
          have hys : maxVarId s < y.id := Nat.lt_succ_of_le
            ((Nat.le_max_left (maxVarId s) x.id).trans
              ((Nat.le_max_right (maxVarId b) _).trans (Nat.le_max_right bound _)))
          have hyx : y ≠ x := by
            intro he
            have hh : x.id < y.id := Nat.lt_succ_of_le
              ((Nat.le_max_right (maxVarId s) x.id).trans
                ((Nat.le_max_right (maxVarId b) _).trans (Nat.le_max_right bound _)))
            exact (Nat.ne_of_lt hh) (congrArg Var.id he.symm)
          have hya : y ≠ a := by
            intro he
            have h := free_id_le_max has
            rw [← he] at h
            omega
          have hsz : rawSize (renameFreeVar b a y) < rawSize (.lam a b) := by
            simp [rawSize,renameFreeVar_rawSize]
          rw [substAux, if_neg (by simpa using hax), if_pos has]
          change v ∈ freeVarOccurrences (.lam y (substAux f (renameFreeVar b a y) x s)) ↔ _
          simp only [freeVarOccurrences,List.mem_filter,bne_iff_ne,ih _ hsz f]
          rw [mem_free_rename hyb, mem_free_rename hyb]
          have hxs : x ≠ y := Ne.symm hyx
          have hxa : x ≠ a := Ne.symm hax
          by_cases he : v = y
          · subst v
            simp [free_fresh hyb,free_fresh hys]
          · by_cases hev : v = a
            · subst v
              simp [Ne.symm hya,hax,hxa,hxs]
            · simp [he,hev,hxs,hxa] <;> tauto
        · have hb : rawSize b < rawSize (.lam a b) := by simp [rawSize]
          rw [substAux, if_neg (by simpa using hax), if_neg has]
          simp only [freeVarOccurrences,List.mem_filter,bne_iff_ne,ih b hb (Nat.max bound a.id)]
          by_cases hva : v = a
          · subst v
            simp [has]
          · simp [hva, Ne.symm hax] <;> tauto

end AehligSchwichtenberg2002V2

end

section -- LambdaBinderShape


namespace AehligSchwichtenberg2002V2

theorem subst_one_binder_shape (bound : Nat) (a x : Var) (r s : Term) :
    ∃ a' r', substAux bound (.lam a r) x s = .lam a' r' ∧ a'.ty = a.ty ∧
      (a' = a ∨ bound < a'.id) := by
  by_cases hax : a = x
  · exact ⟨a,r,by simp [substAux,hax],rfl,Or.inl rfl⟩
  · by_cases has : a ∈ freeVarOccurrences s
    · let f := Nat.max bound (Nat.max (maxVarId r) (Nat.max (maxVarId s) x.id)) + 1
      let a' : Var := ⟨f,a.ty⟩
      exact ⟨a', substAux f (renameFreeVar r a a') x s, by simp [substAux,hax,has,f,a'],
        rfl, Or.inr (Nat.lt_succ_of_le (Nat.le_max_left bound _))⟩
    · exact ⟨a, substAux (Nat.max bound a.id) r x s, by simp [substAux,hax,has],
        rfl,Or.inl rfl⟩

/-- Substitution preserves the two distinct binders that the tensor typing rule
requires. The lower bound on fresh identifiers handles the inner binder. -/
theorem subst_tensor_binder_shape (bound : Nat) (a b x : Var) (r s : Term)
    (hab : a ≠ b) :
    ∃ a' b' r', substAux bound (.lam a (.lam b r)) x s = .lam a' (.lam b' r') ∧
      a'.ty = a.ty ∧ b'.ty = b.ty ∧ a' ≠ b' := by
  by_cases hax : a = x
  · exact ⟨a,b,r,by simp [substAux,hax],rfl,rfl,hab⟩
  · by_cases has : a ∈ freeVarOccurrences s
    · let f := Nat.max bound (Nat.max (maxVarId (.lam b r)) (Nat.max (maxVarId s) x.id)) + 1
      let a' : Var := ⟨f,a.ty⟩
      obtain ⟨b',r',hsub,hty,hnew⟩ := subst_one_binder_shape f b x (renameFreeVar r a a') s
      refine ⟨a',b',r',?_,rfl,hty,?_⟩
      · rw [substAux, if_neg (by simpa using hax), if_pos has]
        change Term.lam a' (substAux f (renameFreeVar (.lam b r) a a') x s) = _
        simp [renameFreeVar, Ne.symm hab, hsub]
      · intro he
        rcases hnew with h | h
        · have hf : b.id < a'.id := Nat.lt_succ_of_le
            ((Nat.le_max_left b.id (maxVarId r)).trans
              ((Nat.le_max_left (maxVarId (.lam b r)) _).trans (Nat.le_max_right bound _)))
          rw [he,h] at hf
          omega
        · have hf : f = a'.id := rfl
          rw [hf,he] at h
          omega
    · obtain ⟨b',r',hsub,hty,hnew⟩ := subst_one_binder_shape (Nat.max bound a.id) b x r s
      refine ⟨a,b',r',?_,rfl,hty,?_⟩
      · rw [substAux, if_neg (by simpa using hax), if_neg has, hsub]
      · intro he
        rcases hnew with h | h
        · exact hab (he.trans h)
        · rw [← he] at h
          exact (not_lt_of_ge (Nat.le_max_right bound a.id)) h

end AehligSchwichtenberg2002V2

end

section -- LambdaSubstTyping


namespace AehligSchwichtenberg2002V2

private def Typable (t : Term) (τ : Ty) : Prop :=
  ∃ Γ : Context, HasType Γ t τ

private theorem typedIn {t : Term} {τ : Ty} (h : Typable t τ) (Γ : Context)
    (hf : ∀ v ∈ freeVarOccurrences t, v ∈ Γ) : HasType Γ t τ :=
  let ⟨_,hp⟩ := h
  type_in_context_of_free_occurrences hp Γ hf

private theorem typeFree {t : Term} {τ : Ty} (h : Typable t τ) :
    HasType (freeVarOccurrences t) t τ :=
  typedIn h _ (fun _ hv => hv)

private theorem typeSingletonVar (x : Var) : Typable (.var x) x.ty := by
  refine ⟨[x], .var (Γ := []) x ⟨?_,?_⟩⟩
  · intro v hv
    exact (List.not_mem_nil hv).elim
  · intro v
    simp

private theorem typeLam {x : Var} {t : Term} {τ : Ty} (h : Typable t τ) :
    Typable (.lam x t) (.lolli x.ty τ) := by
  let F := freeVarOccurrences (.lam x t)
  refine ⟨F, .lam x (union_append F [x]) (typedIn h _ ?_)⟩
  intro v hv
  by_cases hx : v = x
  · simp [hx]
  · apply List.mem_append_left
    simp [F,freeVarOccurrences,hv,hx]

private theorem typePair {r s : Term} {τ ρ : Ty} (hr : Typable r τ) (hs : Typable s ρ) :
    Typable (.pair r s) (.prod τ ρ) :=
  ⟨_, .pair (typedIn hr (freeVarOccurrences r ++ freeVarOccurrences s) (fun _ => List.mem_append_left _))
        (typedIn hs _ (fun _ => List.mem_append_right _))⟩

private theorem typeApp {r s : Term} {τ ρ : Ty} (hr : Typable r (.lolli τ ρ)) (hs : Typable s τ)
    (hd : DisjointCtx (freeVarOccurrences r) (freeVarOccurrences s)) :
    Typable (.app r s) ρ :=
  ⟨_, .app ⟨hd,union_append _ _⟩ (typeFree hr) (typeFree hs)⟩

private theorem typeBoolElim {t r s : Term} {τ : Ty}
    (ht : Typable t .bool) (hr : Typable r τ) (hs : Typable s τ)
    (hd : DisjointCtx (freeVarOccurrences t) (freeVarOccurrences (.pair r s))) :
    Typable (.app t (.pair r s)) τ :=
  ⟨_, .boolElim ⟨hd,union_append _ _⟩ (typeFree ht)
        (typedIn hr _ (fun _ => List.mem_append_left _))
        (typedIn hs _ (fun _ => List.mem_append_right _))⟩

private theorem typeLam_inv {x : Var} {t : Term} {τ : Ty}
    (h : Typable (.lam x t) (.lolli x.ty τ)) : Typable t τ := by
  obtain ⟨_,hp⟩ := h
  cases hp with
  | lam _ _ ht => exact ⟨_,ht⟩

private theorem typeTensorElim {t r : Term} {a b : Var} {τ : Ty}
    (hab : a ≠ b) (ht : Typable t (.tensor a.ty b.ty)) (hr : Typable r τ)
    (hd : DisjointCtx (freeVarOccurrences t) (freeVarOccurrences (.lam a (.lam b r)))) :
    Typable (.app t (.lam a (.lam b r))) τ := by
  let F := freeVarOccurrences (.lam a (.lam b r))
  have hb : DisjointCtx F [a,b] := by
    intro v hv he
    have hp := free_tensor_binders.mp hv
    simp [hp.2.1,hp.2.2] at he
  refine ⟨_, .tensorElim a b hab ⟨hb,union_append F [a,b]⟩ ⟨hd,union_append _ F⟩
    (typeFree ht) (typedIn hr _ ?_)⟩
  intro v hv
  by_cases ha : v = a
  · simp [ha]
  · by_cases hb : v = b
    · simp [hb]
    · exact List.mem_append_left _ (free_tensor_binders.mpr ⟨hv,ha,hb⟩)

private def SubstCompatible (t : Term) (x : Var) (s : Term) : Prop :=
  ∀ v, v ∈ freeVarOccurrences t → v ≠ x → x ∈ freeVarOccurrences t → v ∉ freeVarOccurrences s

private theorem compat_of_subset {t r : Term} {x : Var} {s : Term}
    (h : SubstCompatible t x s)
    (hr : ∀ v ∈ freeVarOccurrences r, v ∈ freeVarOccurrences t) : SubstCompatible r x s :=
  fun v hv hn hx => h v (hr v hv) hn (hr x hx)

private theorem compat_under_lam {a x : Var} {r s : Term}
    (h : SubstCompatible (.lam a r) x s) (hax : a ≠ x)
    (has : a ∉ freeVarOccurrences s) : SubstCompatible r x s := by
  intro v hv hvx hx hvs
  have hva : v ≠ a := fun eq => has (eq ▸ hvs)
  refine h v (by simp [freeVarOccurrences,hv,hva]) hvx ?_ hvs
  simp [freeVarOccurrences,hx,Ne.symm hax]

private theorem fresh_lam_same_fv {a y v : Var} {r : Term} (hy : maxVarId r < y.id) :
    v ∈ freeVarOccurrences (.lam y (renameFreeVar r a y)) ↔
      v ∈ freeVarOccurrences (.lam a r) := by
  simp only [freeVarOccurrences,List.mem_filter,bne_iff_ne,mem_free_rename hy]
  by_cases h : v = y
  · subst v
    simp [free_fresh hy]
  · simp [h]

private theorem disjoint_after_subst {t r : Term} {x : Var} {s : Term} (bound : Nat)
    (hd : DisjointCtx (freeVarOccurrences t) (freeVarOccurrences r))
    (h : SubstCompatible (.app t r) x s) :
    DisjointCtx (freeVarOccurrences (substAux bound t x s)) (freeVarOccurrences (substAux bound r x s)) := by
  intro v hv hw
  rw [mem_free_subst_aux] at hv hw
  rcases hv with ⟨hv,hvx⟩ | ⟨hx,hvs⟩
  · rcases hw with ⟨hw,_⟩ | ⟨hx,hvs⟩
    · exact hd v hv hw
    · exact h v (List.mem_append_left _ hv) hvx (List.mem_append_right _ hx) hvs
  · rcases hw with ⟨hw,hvx⟩ | ⟨hx',_⟩
    · exact h v (List.mem_append_right _ hw) hvx (List.mem_append_left _ hx) hvs
    · exact hd x hx hx'

private theorem original_disjoint {Γ₁ Γ₂ : Context} {a b : Term} {τ ρ : Ty}
    (ht : HasType Γ₁ a τ) (hr : HasType Γ₂ b ρ) (h : DisjointCtx Γ₁ Γ₂) :
    DisjointCtx (freeVarOccurrences a) (freeVarOccurrences b) :=
  fun v hv hw => h v (type_free_occ_subset ht v hv) (type_free_occ_subset hr v hw)

private theorem lam_free_mono {a : Var} {r : Term} :
    ∀ v ∈ freeVarOccurrences (.lam a r), v ∈ freeVarOccurrences r :=
  fun _ hv => (List.mem_filter.mp hv).1

private theorem typed_double_of_body {Γ : Context} {a b : Var} {r : Term} {ρ : Ty}
    (h : HasType Γ r ρ) : Typable (.lam a (.lam b r)) (.lolli a.ty (.lolli b.ty ρ)) :=
  typeLam (typeLam ⟨_,h⟩)

private theorem left_sub {p q : Term} {x : Var} {s : Term}
    (h : SubstCompatible (.app p q) x s) : SubstCompatible p x s :=
  compat_of_subset h (fun _ => List.mem_append_left _)

private theorem right_sub {p q : Term} {x : Var} {s : Term}
    (h : SubstCompatible (.app p q) x s) : SubstCompatible q x s :=
  compat_of_subset h (fun _ => List.mem_append_right _)

/-- Typing after the platform's bounded, capture-avoiding substitution. -/
private theorem subst_typable {t : Term} {τ : Ty} (ht : Typable t τ)
    (bound : Nat) (x : Var) (s : Term) (hs : Typable s x.ty)
    (hc : SubstCompatible t x s) : Typable (substAux bound t x s) τ := by
  revert τ ht bound x s hs hc
  induction t using (measure rawSize).wf.induction with
  | h t ih =>
    intro τ ht bound x s hs hc
    have recurse {u : Term} {υ : Ty} (ht' : Typable u υ)
        (B : Nat) (z : Var) (q : Term) (hq : Typable q z.ty)
        (hc' : SubstCompatible u z q) (small : rawSize u < rawSize t) :
        Typable (substAux B u z q) υ :=
      ih u small (τ := υ) ht' B z q hq hc'
    obtain ⟨Γ, ht⟩ := ht
    cases ht with
    | var a hu =>
      by_cases e : a = x
      · subst a
        simpa [substAux] using hs
      · simpa [substAux,e] using typeSingletonVar a
    | const G c =>
      simpa [substAux] using (show Typable (.const c) c.ty from ⟨Γ,.const Γ c⟩)
    | @lam G G' a r ρ hu hr =>
      by_cases hax : a = x
      · subst a
        simpa only [substAux,beq_iff_eq,if_true] using
          (show Typable (.lam x r) (.lolli x.ty ρ) from ⟨_,.lam x hu hr⟩)
      · by_cases has : a ∈ freeVarOccurrences s
        · let f := Nat.max bound (Nat.max (maxVarId r) (Nat.max (maxVarId s) x.id)) + 1
          let y : Var := ⟨f,a.ty⟩
          have hyr : maxVarId r < y.id := Nat.lt_succ_of_le
            ((Nat.le_max_left (maxVarId r) _).trans (Nat.le_max_right bound _))
          have hys : maxVarId s < y.id := Nat.lt_succ_of_le
            ((Nat.le_max_left (maxVarId s) x.id).trans
              ((Nat.le_max_right (maxVarId r) _).trans (Nat.le_max_right bound _)))
          have hyx : y ≠ x := by
            intro eq
            have hh : x.id < y.id := Nat.lt_succ_of_le
              ((Nat.le_max_right (maxVarId s) x.id).trans
                ((Nat.le_max_right (maxVarId r) _).trans (Nat.le_max_right bound _)))
            exact (Nat.ne_of_lt hh) (congrArg Var.id eq.symm)
          have hrename : SubstCompatible r a (.var y) := by
            intro v hv _ _ hv'
            have he : v = y := by simpa [freeVarOccurrences] using hv'
            exact free_fresh hyr (he ▸ hv)
          have hnew := recurse ⟨_,hr⟩ 0 a (.var y) (typeSingletonVar y) hrename (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
          rw [subst_var_eq_rename hyr 0] at hnew
          have hc' : SubstCompatible (.lam y (renameFreeVar r a y)) x s :=
            compat_of_subset hc (fun _ => (fresh_lam_same_fv hyr).mp)
          have hout := recurse hnew f x s hs (compat_under_lam hc' hyx (free_fresh hys)) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
          rw [substAux, if_neg (by simpa using hax), if_pos has]
          exact typeLam hout
        · have hout := recurse ⟨_,hr⟩ (Nat.max bound a.id) x s hs (compat_under_lam hc hax has) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
          rw [substAux, if_neg (by simpa using hax), if_neg has]
          exact typeLam hout
    | @app Γ₁ Γ₂ G p q σ ρ hu hp hq =>
      have hp' := recurse ⟨_,hp⟩ bound x s hs (left_sub hc) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      have hq' := recurse ⟨_,hq⟩ bound x s hs (right_sub hc) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      rw [substAux]
      exact typeApp hp' hq' (disjoint_after_subst bound (original_disjoint hp hq hu.1) hc)
    | @pair G p q σ ρ hp hq =>
      have hp' := recurse ⟨_,hp⟩ bound x s hs (compat_of_subset hc (fun _ => List.mem_append_left _)) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      have hq' := recurse ⟨_,hq⟩ bound x s hs (compat_of_subset hc (fun _ => List.mem_append_right _)) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      rw [substAux]
      exact typePair hp' hq'
    | @projLeft G p σ ρ hp =>
      have hp' := recurse ⟨_,hp⟩ bound x s hs (left_sub hc) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      simpa only [substAux] using (show Typable (.app (substAux bound p x s) (.const .tt)) _ from
        ⟨_,.projLeft (typeFree hp')⟩)
    | @projRight G p σ ρ hp =>
      have hp' := recurse ⟨_,hp⟩ bound x s hs (left_sub hc) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      simpa only [substAux] using (show Typable (.app (substAux bound p x s) (.const .ff)) _ from
        ⟨_,.projRight (typeFree hp')⟩)
    | @boolElim Γ₁ Γ₂ G p q r ρ hu hp hq hr =>
      have hp' := recurse ⟨_,hp⟩ bound x s hs (left_sub hc) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      have hrq := right_sub hc
      have hq' := recurse ⟨_,hq⟩ bound x s hs (compat_of_subset hrq (fun _ => List.mem_append_left _)) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      have hr' := recurse ⟨_,hr⟩ bound x s hs (compat_of_subset hrq (fun _ => List.mem_append_right _)) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      have hd : DisjointCtx (freeVarOccurrences p) (freeVarOccurrences (.pair q r)) := by
        intro v hv hw
        exact (List.mem_append.mp hw).elim (original_disjoint hp hq hu.1 v hv)
          (original_disjoint hp hr hu.1 v hv)
      have hd' := disjoint_after_subst bound hd hc
      simp only [substAux] at hd' ⊢
      exact typeBoolElim hp' hq' hr' hd'
    | @tensorElim Γ₁ Γ₂ Γ₂' G p r a b σ hab hctx hu hp hr =>
      have hp' := recurse ⟨_,hp⟩ bound x s hs (left_sub hc) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      have hcont := recurse (typed_double_of_body (a := a) (b := b) hr)
        bound x s hs (right_sub hc) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      have hd : DisjointCtx (freeVarOccurrences p) (freeVarOccurrences (.lam a (.lam b r))) := by
        intro v hv hvr
        have he := free_tensor_binders.mp hvr
        have h₂ : v ∈ Γ₂ := ((hctx.2 v).1 (type_free_occ_subset hr v he.1)).resolve_right
          (by simp [he.2.1,he.2.2])
        exact hu.1 v (type_free_occ_subset hp v hv) h₂
      have hd' := disjoint_after_subst bound hd hc
      obtain ⟨a',b',r',he,hta,htb,hab'⟩ := subst_tensor_binder_shape bound a b x r s hab
      rw [he,← hta,← htb] at hcont
      rw [he] at hd'
      rw [← hta,← htb] at hp'
      rw [substAux,he]
      exact typeTensorElim hab' hp' (typeLam_inv (typeLam_inv hcont)) hd'
    | @listElim G p r τ ρ hp hr =>
      have hp' := recurse ⟨_,hp⟩ bound x s hs (left_sub hc) (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      have hcR : SubstCompatible r x s :=
        compat_of_subset (right_sub hc) (fun _ h => h)
      have hr' := recurse ⟨_,hr⟩ bound x s hs hcR (by simp [rawSize,renameFreeVar_rawSize] <;> omega)
      have hclosed : ∀ v ∈ freeVarOccurrences (substAux bound r x s), v ∈ ([] : Context) := by
        intro v hv
        rcases (mem_free_subst_aux r bound x v s).mp hv with ⟨hv,_⟩ | ⟨hx,_⟩
        · exact type_free_occ_subset hr v hv
        · exact (List.not_mem_nil (type_free_occ_subset hr x hx)).elim
      simp only [substAux]
      exact ⟨_,.listElim (typeFree hp') (typedIn hr' [] hclosed)⟩

theorem subst_preserves_typing {Γ₁ Γ₁' Γ₂ Γ : Context} {x : Var} {t s : Term} {τ : Ty}
    (hu₁ : IsCtxUnion Γ₁ [x] Γ₁') (ht : HasType Γ₁' t τ)
    (hs : HasType Γ₂ s x.ty) (hdj : IsDisjointCtxUnion Γ₁ Γ₂ Γ) :
    HasType Γ (substTerm t x s) τ := by
  have hleft (v : Var) (hv : v ∈ freeVarOccurrences t) (hn : v ≠ x) : v ∈ Γ₁ :=
    ((hu₁ v).1 (type_free_occ_subset ht v hv)).resolve_right (by simp [hn])
  have hc : SubstCompatible t x s :=
    fun v hv hnx _ hs' => hdj.1 v (hleft v hv hnx) (type_free_occ_subset hs v hs')
  apply typedIn (subst_typable ⟨_,ht⟩ 0 x s ⟨_,hs⟩ hc) Γ
  intro v hv
  rcases (mem_free_subst_aux t 0 x v s).mp hv with ⟨hv,hn⟩ | ⟨_,hv⟩
  · exact (hdj.2 v).2 (Or.inl (hleft v hv hn))
  · exact (hdj.2 v).2 (Or.inr (type_free_occ_subset hs v hv))

end AehligSchwichtenberg2002V2

end

namespace AehligSchwichtenberg2002V2

theorem _root_.solution {Γ₁ Γ₁' Γ₂ Γ : Context} {x : Var} {t s : Term} {τ : Ty}
    (hu₁ : IsCtxUnion Γ₁ [x] Γ₁')
    (ht : HasType Γ₁' t τ)
    (hs : HasType Γ₂ s x.ty)
    (hdj : IsDisjointCtxUnion Γ₁ Γ₂ Γ) :
    HasType Γ (substTerm t x s) τ := subst_preserves_typing hu₁ ht hs hdj

end AehligSchwichtenberg2002V2
