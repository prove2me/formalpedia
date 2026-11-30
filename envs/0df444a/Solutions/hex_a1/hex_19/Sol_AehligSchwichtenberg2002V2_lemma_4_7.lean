-- Prove2me | solution 1 for AehligSchwichtenberg2002V2.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T17:58:45.015426+00:00
-- url     : https://prove2.me/submissions/e9134311-5c55-414a-acbc-cb5e506c4c76

import Mathlib
import Definitions.hex_a9.hex_15.Def_AehligSchwichtenberg2002V2_Bounds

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

private theorem sequential_typable {r t s : Term} {a b : Var} {τ : Ty}
    (hb : b ∉ freeVarOccurrences t)
    (hr : Typable r τ) (ht : Typable t a.ty) (hs : Typable s b.ty)
    (hT : ∀ v ∈ freeVarOccurrences r, v ≠ a → v ≠ b → v ∉ freeVarOccurrences t)
    (hS : ∀ v ∈ freeVarOccurrences r, v ≠ a → v ≠ b → v ∉ freeVarOccurrences s)
    (hTS : DisjointCtx (freeVarOccurrences t) (freeVarOccurrences s)) :
    Typable (substTerm (substTerm r a t) b s) τ := by
  have cT : SubstCompatible r a t := by
    intro v hv hva _ htV
    by_cases hvb : v = b
    · exact hb (hvb ▸ htV)
    · exact hT v hv hva hvb htV
  have ht' := subst_typable hr 0 a t ht cT
  have cS : SubstCompatible (substTerm r a t) b s := by
    intro v hv hvb _ hsV
    rcases (mem_free_subst_aux r 0 a v t).mp hv with ⟨hvr,hva⟩ | ⟨_,hvt⟩
    · exact hS v hvr hva hvb hsV
    · exact hTS v hvt hsV
  exact subst_typable ht' 0 b s hs cS

/-- The platform's simultaneous substitution preserves tensor-body
typability under the free-variable disjointness of its typing rule. -/
theorem tensor_substTwo_typable {Γr Γt Γs : Context}
    {r t s : Term} {a b : Var} {τ : Ty}
    (hr : HasType Γr r τ) (ht : HasType Γt t a.ty) (hs : HasType Γs s b.ty)
    (hT : ∀ v ∈ freeVarOccurrences r, v ≠ a → v ≠ b → v ∉ freeVarOccurrences t)
    (hS : ∀ v ∈ freeVarOccurrences r, v ≠ a → v ≠ b → v ∉ freeVarOccurrences s)
    (hTS : DisjointCtx (freeVarOccurrences t) (freeVarOccurrences s)) :
    HasType (freeVarOccurrences (substTwo r a b t s)) (substTwo r a b t s) τ := by
  apply typeFree
  unfold substTwo
  split
  · let id := Nat.max (maxVarId r) (Nat.max (maxVarId t) (Nat.max (maxVarId s) (Nat.max a.id b.id))) + 1
    let y : Var := ⟨id,b.ty⟩
    have hrY : maxVarId r < y.id := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have htY : maxVarId t < y.id := Nat.lt_succ_of_le
      ((Nat.le_max_left (maxVarId t) _).trans (Nat.le_max_right (maxVarId r) _))
    have hrename : SubstCompatible r b (.var y) := by
      intro v h _ _ hv
      have e : v = y := by simpa [freeVarOccurrences] using hv
      exact free_fresh hrY (e ▸ h)
    have hy := subst_typable ⟨_,hr⟩ 0 b (.var y) (typeSingletonVar y) hrename
    rw [subst_var_eq_rename hrY 0] at hy
    have hkeep (v : Var) (hv : v ∈ freeVarOccurrences (renameFreeVar r b y)) (hvy : v ≠ y) :
        v ∈ freeVarOccurrences r ∧ v ≠ b :=
      ((mem_free_rename hrY).mp hv).resolve_right (fun h => hvy h.1)
    exact sequential_typable (free_fresh htY) hy ⟨_,ht⟩ ⟨_,hs⟩
      (fun v hv hva hvy => hT v (hkeep v hv hvy).1 hva (hkeep v hv hvy).2)
      (fun v hv hva hvy => hS v (hkeep v hv hvy).1 hva (hkeep v hv hvy).2) hTS
  · rename_i hb
    exact sequential_typable hb ⟨_,hr⟩ ⟨_,ht⟩ ⟨_,hs⟩ hT hS hTS

/-- The inner binder must skip the enclosing identifier 3 in this example. -/
example :
    substTerm (.lam ⟨3,.bool⟩ (.lam ⟨2,.bool⟩ (.var ⟨1,.bool⟩)))
      ⟨1,.bool⟩ (.var ⟨2,.bool⟩) =
      .lam ⟨3,.bool⟩ (.lam ⟨4,.bool⟩ (.var ⟨2,.bool⟩)) := by
  simp [substTerm,substAux,freeVarOccurrences,maxVarId,renameFreeVar]

end AehligSchwichtenberg2002V2

#print axioms AehligSchwichtenberg2002V2.tensor_substTwo_typable

end

section -- LambdaInversion


namespace AehligSchwichtenberg2002V2

theorem type_const_eq {Γ : Context} {c : Constructor} {σ : Ty}
    (h : HasType Γ (.const c) σ) : σ = c.ty := by
  cases h
  rfl

/-- Applications of a syntactic head that has one arrow type must use
the disjoint-context linear application rule. -/
theorem inv_application_of_arrow_head {Γ : Context} {f a : Term} {σ α β : Ty}
    (h : HasType Γ (.app f a) σ)
    (only : ∀ {Δ τ}, HasType Δ f τ → τ = .lolli α β) :
    σ = β ∧ ∃ Γf Γa, IsDisjointCtxUnion Γf Γa Γ ∧
      HasType Γf f (.lolli α β) ∧ HasType Γa a α := by
  cases h with
  | app hu ht ha =>
    cases only ht
    exact ⟨rfl,_,_,hu,ht,ha⟩
  | projLeft ht => cases only ht
  | projRight ht => cases only ht
  | boolElim _ ht _ _ => cases only ht
  | tensorElim _ _ _ _ _ ht _ => cases only ht
  | listElim ht _ => cases only ht

theorem inv_iterator {Γ : Context} {l t : Term} {σ : Ty}
    (h : HasType Γ (.app l (.brace t)) σ) :
    ∃ τ ρ, σ = .lolli ρ ρ ∧ HasType Γ l (.list τ) ∧
      HasType [] t (.lolli .diamond (.lolli τ (.lolli ρ ρ))) := by
  cases h with
  | app _ _ ht => cases ht
  | listElim hl ht => exact ⟨_,_,rfl,hl,ht⟩

theorem inv_iterator_application {Γ : Context} {l t s : Term} {σ : Ty}
    (h : HasType Γ (.app (.app l (.brace t)) s) σ) :
    ∃ τ Γl Γs, IsDisjointCtxUnion Γl Γs Γ ∧ HasType Γl l (.list τ) ∧
      HasType [] t (.lolli .diamond (.lolli τ (.lolli σ σ))) ∧ HasType Γs s σ := by
  cases h with
  | app hu ht hs =>
    obtain ⟨τ,ρ,he,hl,hbody⟩ := inv_iterator ht
    cases he
    exact ⟨τ,_,_,hu,hl,hbody,hs⟩
  | projLeft ht => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he
  | projRight ht => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he
  | boolElim _ ht _ _ => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he
  | tensorElim _ _ _ _ _ ht _ => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he
  | listElim ht _ => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he

theorem type_tensor_partial_eq {Γ : Context} {τ ρ σ : Ty} {t : Term}
    (h : HasType Γ (.app (.const (.tensorPair τ ρ)) t) σ) :
    σ = .lolli ρ (.tensor τ ρ) :=
  (inv_application_of_arrow_head h (fun ht => type_const_eq ht)).1

theorem type_tensor_intro_eq {Γ : Context} {τ ρ σ : Ty} {t s : Term}
    (h : HasType Γ (.app (.app (.const (.tensorPair τ ρ)) t) s) σ) :
    σ = .tensor τ ρ :=
  (inv_application_of_arrow_head h (fun ht => type_tensor_partial_eq ht)).1

theorem type_cons1_eq {Γ : Context} {τ σ : Ty} {a : Term}
    (h : HasType Γ (.app (.const (.cons τ)) a) σ) :
    σ = .lolli τ (.lolli (.list τ) (.list τ)) :=
  (inv_application_of_arrow_head h (fun ht => type_const_eq ht)).1

theorem type_cons2_eq {Γ : Context} {τ σ : Ty} {d a : Term}
    (h : HasType Γ (.app (.app (.const (.cons τ)) d) a) σ) :
    σ = .lolli (.list τ) (.list τ) :=
  (inv_application_of_arrow_head h (fun ht => type_cons1_eq ht)).1

theorem type_cons3_eq {Γ : Context} {τ σ : Ty} {d a l : Term}
    (h : HasType Γ (.app (.app (.app (.const (.cons τ)) d) a) l) σ) :
    σ = .list τ :=
  (inv_application_of_arrow_head h (fun ht => type_cons2_eq ht)).1

end AehligSchwichtenberg2002V2

end

section -- LambdaCanonical


namespace AehligSchwichtenberg2002V2

private inductive ArrowHead : Term → Prop where
  | lambda (x : Var) (t : Term) : ArrowHead (.lam x t)
  | cons0 (τ : Ty) : ArrowHead (.const (.cons τ))
  | cons1 (τ : Ty) (d : Term) : ArrowHead (.app (.const (.cons τ)) d)
  | cons2 (τ : Ty) (d a : Term) : ArrowHead (.app (.app (.const (.cons τ)) d) a)
  | tensor0 (τ ρ : Ty) : ArrowHead (.const (.tensorPair τ ρ))
  | tensor1 (τ ρ : Ty) (t : Term) : ArrowHead (.app (.const (.tensorPair τ ρ)) t)
  | iterator (l t : Term) : IsListTerm l → ArrowHead (.app l (.brace t))

private inductive NormalShape : Term → Ty → Prop where
  | token {x : Var} : x.ty = .diamond → NormalShape (.var x) .diamond
  | tt : NormalShape (.const .tt) .bool
  | ff : NormalShape (.const .ff) .bool
  | list {l : Term} {τ : Ty} : IsListTerm l → NormalShape l (.list τ)
  | product {t s : Term} {τ ρ : Ty} : NormalShape (.pair t s) (.prod τ ρ)
  | tensor {t s : Term} {τ ρ : Ty} :
      NormalShape (.app (.app (.const (.tensorPair τ ρ)) t) s) (.tensor τ ρ)
  | arrow {t : Term} {τ ρ : Ty} : ArrowHead t → NormalShape t (.lolli τ ρ)

theorem normal_app_left {f a : Term} (h : IsNormal (.app f a)) : IsNormal f := by
  rintro ⟨r,hr⟩
  exact h ⟨_, .appLeft a hr⟩

theorem normal_app_right {f a : Term} (h : IsNormal (.app f a)) : IsNormal a := by
  rintro ⟨r,hr⟩
  exact h ⟨_, .appRight f hr⟩

theorem almost_app_left {f a : Term} (h : IsAlmostClosed (.app f a)) :
    IsAlmostClosed f := by
  intro v hv
  have hm : v ∈ freeVarOccurrences f := by simpa [freeVars] using hv
  exact h v (by simpa [freeVars,freeVarOccurrences] using List.mem_append_left _ hm)

theorem almost_app_right {f a : Term} (h : IsAlmostClosed (.app f a)) :
    IsAlmostClosed a := by
  intro v hv
  have hm : v ∈ freeVarOccurrences a := by simpa [freeVars] using hv
  exact h v (by simpa [freeVars,freeVarOccurrences] using List.mem_append_right _ hm)

theorem list_term_first {l : Term} (h : IsListTerm l) :
    (∃ τ, l = .const (.nil τ)) ∨
    (∃ τ d a s, l = .app (.app (.app (.const (.cons τ)) d) a) s ∧ IsListTerm s) := by
  obtain ⟨k,hk⟩ := h
  cases l <;> try simp [listEntryCount] at hk
  case const c =>
    cases c <;> simp [listEntryCount] at hk
    exact Or.inl ⟨_,rfl⟩
  case app f s =>
    cases f <;> try simp [listEntryCount] at hk
    case app f a =>
      cases f <;> try simp [listEntryCount] at hk
      case app f d =>
        cases f <;> try simp [listEntryCount] at hk
        case const c =>
          cases c <;> try simp [listEntryCount] at hk
          case cons τ =>
            cases hs : listEntryCount s with
            | none => simp [listEntryCount,hs] at hk
            | some j => exact Or.inr ⟨τ,d,a,s,rfl,⟨j,hs⟩⟩

private theorem normal_linear_application {Γ : Context} {f a : Term} {α β : Ty}
    (htf : HasType Γ f (.lolli α β)) (hf : NormalShape f (.lolli α β))
    (ha : NormalShape a α) (hn : IsNormal (.app f a)) :
    NormalShape (.app f a) β := by
  cases hf with
  | arrow h =>
    cases h with
    | lambda x t => exact (hn ⟨_, .conv (.beta x t a)⟩).elim
    | cons0 τ =>
      have he := type_const_eq htf
      cases he
      exact .arrow (.cons1 _ a)
    | cons1 τ d =>
      have he := type_cons1_eq htf
      cases he
      exact .arrow (.cons2 _ d a)
    | cons2 τ d b =>
      have he := type_cons2_eq htf
      cases he
      cases ha with
      | list hl =>
        obtain ⟨j,hj⟩ := hl
        exact .list ⟨j+1,by simp [listEntryCount,hj]⟩
    | tensor0 τ ρ =>
      have he := type_const_eq htf
      cases he
      exact .arrow (.tensor1 _ _ a)
    | tensor1 τ ρ t =>
      have he := type_tensor_partial_eq htf
      cases he
      exact .tensor
    | iterator l t hl =>
      rcases list_term_first hl with ⟨τ,rfl⟩ | ⟨τ,d,b,s,rfl,hs⟩
      · exact (hn ⟨_, .conv (.iterNil τ t a)⟩).elim
      · exact (hn ⟨_, .conv (.iterCons τ d b s t a hs)⟩).elim

private theorem almost_closed_normal_shape {Γ : Context} {t : Term} {τ : Ty}
    (ht : HasType Γ t τ) (ha : IsAlmostClosed t) (hn : IsNormal t) :
    NormalShape t τ := by
  induction ht with
  | var x _ =>
    have hx := ha x (by simp [freeVars,freeVarOccurrences])
    rw [hx]
    exact .token hx
  | const Γ c =>
    cases c with
    | tt => exact .tt
    | ff => exact .ff
    | nil τ => exact .list ⟨0,rfl⟩
    | cons τ => exact .arrow (.cons0 τ)
    | tensorPair τ ρ => exact .arrow (.tensor0 τ ρ)
  | lam _ _ _ _ => exact .arrow (.lambda _ _)
  | app _ hf _ ihf iha =>
    exact normal_linear_application hf (ihf (almost_app_left ha) (normal_app_left hn))
      (iha (almost_app_right ha) (normal_app_right hn)) hn
  | pair _ _ _ _ => exact .product
  | projLeft _ ih =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | product => exact (hn ⟨_, .conv (.projTt _ _)⟩).elim
  | projRight _ ih =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | product => exact (hn ⟨_, .conv (.projFf _ _)⟩).elim
  | boolElim _ _ _ _ ih _ _ =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | tt => exact (hn ⟨_, .conv (.ifTt _ _)⟩).elim
    | ff => exact (hn ⟨_, .conv (.ifFf _ _)⟩).elim
  | tensorElim x y hxy _ _ _ _ ih _ =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | tensor => exact (hn ⟨_, .conv (.tensorBeta _ _ _ _ x y _ rfl rfl hxy)⟩).elim
  | listElim _ _ ih _ =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | list hl => exact .arrow (.iterator _ _ hl)

theorem canonical_forms {Γ : Context} {t : Term}
    (hac : IsAlmostClosed t) (hnorm : IsNormal t) :
    (∀ τ : Ty, HasType Γ t (.list τ) → IsListTerm t) ∧
    (HasType Γ t .bool → t = .const .tt ∨ t = .const .ff) ∧
    (HasType Γ t .diamond → ∃ x : Var, x.ty = .diamond ∧ t = .var x) := by
  refine ⟨?_,?_,?_⟩
  · intro τ ht
    cases almost_closed_normal_shape ht hac hnorm with
    | list hl => exact hl
  · intro ht
    cases almost_closed_normal_shape ht hac hnorm with
    | tt => exact Or.inl rfl
    | ff => exact Or.inr rfl
  · intro ht
    cases almost_closed_normal_shape ht hac hnorm with
    | token hx => exact ⟨_,hx,rfl⟩

end AehligSchwichtenberg2002V2

end

section -- LambdaMeasureShape


namespace AehligSchwichtenberg2002V2

private def measurePlaceholder : Var := ⟨0,.diamond⟩

/-- The three quantities used in the reduction measure depend only on the
constructors and application shape. The actual variable names and binder
names are immaterial. -/
def measureShape : Term → Term
  | .var _ => .var measurePlaceholder
  | .const c => .const c
  | .lam _ r => .lam measurePlaceholder (measureShape r)
  | .pair r s => .pair (measureShape r) (measureShape s)
  | .app r s => .app (measureShape r) (measureShape s)
  | .brace r => .brace (measureShape r)

theorem measureShape_rename (t : Term) (a b : Var) :
    measureShape (renameFreeVar t a b) = measureShape t := by
  induction t with
  | var v => simp only [renameFreeVar]; split <;> rfl
  | const c => rfl
  | lam v r ih => simp only [renameFreeVar]; split <;> simp [measureShape,ih]
  | app r s ihr ihs => simp [measureShape,renameFreeVar,ihr,ihs]
  | pair r s ihr ihs => simp [measureShape,renameFreeVar,ihr,ihs]
  | brace r ih => simp [measureShape,renameFreeVar,ih]

theorem termLength_shape (t : Term) : termLength (measureShape t) = termLength t := by
  induction t <;> simp_all [measureShape,termLength]

theorem listEntryCount_shape (t : Term) : listEntryCount (measureShape t) = listEntryCount t := by
  induction t with
  | app r s hr hs =>
    clear hr
    cases r <;> try rfl
    case app p q =>
      cases p <;> try rfl
      case app p q' =>
        cases p <;> try rfl
        case const c =>
          cases c <;> simp [measureShape,listEntryCount,hs]
  | var _ => rfl
  | const _ => rfl
  | lam _ _ _ => rfl
  | pair _ _ _ _ => rfl
  | brace _ _ => rfl

theorem theta_shape (t : Term) (m : Nat) : theta (measureShape t) m = theta t m := by
  induction t using (measure rawSize).wf.induction with
  | h t ih =>
    have smallIH (u : Term) (hu : rawSize u < rawSize t) :
        theta (measureShape u) m = theta u m := ih u hu
    cases t with
    | var v => rfl
    | const c => rfl
    | lam a r => simpa only [measureShape,theta] using smallIH r (by simp [rawSize])
    | pair a b =>
      have ha := smallIH a (by simp [rawSize])
      have hb := smallIH b (by simp [rawSize])
      simp only [measureShape,theta,ha,hb]
    | brace a =>
      have ha := smallIH a (by simp [rawSize])
      simp only [measureShape,theta,ha,termLength_shape]
    | app f s =>
      have hf := smallIH f (by simp [rawSize])
      have hs := smallIH s (by simp [rawSize])
      cases s <;> try
        (simp only [measureShape,theta,hf] at hs ⊢ <;> (first | rw [hs] | rfl))
      case brace b =>
        have hb := smallIH b (by simp [rawSize]; omega)
        simp only [measureShape,theta,listEntryCount_shape,hf,hb,termLength_shape]

theorem measureShape_subst_absent (t : Term) (bound : Nat) (x : Var) (s : Term)
    (hx : x ∉ freeVarOccurrences t) :
    measureShape (substAux bound t x s) = measureShape t := by
  induction t using (measure rawSize).wf.induction generalizing bound with
  | h t ih =>
    have smallIH (u : Term) (hu : rawSize u < rawSize t) (n : Nat)
        (h : x ∉ freeVarOccurrences u) :
        measureShape (substAux n u x s) = measureShape u := ih u hu n h
    cases t with
    | var v =>
      have hv : v ≠ x := Ne.symm (by simpa [freeVarOccurrences] using hx)
      simp [substAux,hv]
    | const c => simp [substAux]
    | app a b =>
      have ha : x ∉ freeVarOccurrences a := fun h => hx (List.mem_append_left _ h)
      have hb : x ∉ freeVarOccurrences b := fun h => hx (List.mem_append_right _ h)
      rw [substAux,measureShape,measureShape,smallIH a (by simp [rawSize]) bound ha,
        smallIH b (by simp [rawSize]) bound hb]
    | pair a b =>
      have ha : x ∉ freeVarOccurrences a := fun h => hx (List.mem_append_left _ h)
      have hb : x ∉ freeVarOccurrences b := fun h => hx (List.mem_append_right _ h)
      rw [substAux,measureShape,measureShape,smallIH a (by simp [rawSize]) bound ha,
        smallIH b (by simp [rawSize]) bound hb]
    | brace a =>
      rw [substAux,measureShape,measureShape,smallIH a (by simp [rawSize]) bound hx]
    | lam a r =>
      by_cases hax : a = x
      · simp [substAux,hax]
      · have hfree : x ∉ freeVarOccurrences r := by
          intro h
          apply hx
          simp [freeVarOccurrences,h,Ne.symm hax]
        by_cases has : a ∈ freeVarOccurrences s
        · let f := Nat.max bound (Nat.max (maxVarId r) (Nat.max (maxVarId s) x.id)) + 1
          let y : Var := ⟨f,a.ty⟩
          have hyr : maxVarId r < y.id := Nat.lt_succ_of_le
            ((Nat.le_max_left (maxVarId r) _).trans (Nat.le_max_right bound _))
          have hxy : x ≠ y := by
            have hh : x.id < y.id := Nat.lt_succ_of_le
              ((Nat.le_max_right (maxVarId s) x.id).trans
                ((Nat.le_max_right (maxVarId r) _).trans (Nat.le_max_right bound _)))
            exact fun eq => (Nat.ne_of_lt hh) (congrArg Var.id eq)
          have hy : x ∉ freeVarOccurrences (renameFreeVar r a y) := by
            rw [mem_free_rename hyr]
            simp [hfree,hxy]
          have hr := smallIH (renameFreeVar r a y) (by simp [rawSize,renameFreeVar_rawSize]) f hy
          rw [substAux,if_neg (by simpa using hax),if_pos has]
          change Term.lam measurePlaceholder (measureShape (substAux f (renameFreeVar r a y) x s)) =
            .lam measurePlaceholder (measureShape r)
          rw [hr,measureShape_rename]
        · rw [substAux,if_neg (by simpa using hax),if_neg has]
          simp only [measureShape,smallIH r (by simp [rawSize]) (Nat.max bound a.id) hfree]

theorem measures_rename (t : Term) (a b : Var) (m : Nat) :
    termLength (renameFreeVar t a b) = termLength t ∧
    theta (renameFreeVar t a b) m = theta t m := by
  constructor
  · rw [← termLength_shape (renameFreeVar t a b),measureShape_rename,termLength_shape]
  · rw [← theta_shape (renameFreeVar t a b),measureShape_rename,theta_shape]

theorem measures_subst_absent (t : Term) (bound : Nat) (x : Var) (s : Term)
    (hx : x ∉ freeVarOccurrences t) (m : Nat) :
    termLength (substAux bound t x s) = termLength t ∧ theta (substAux bound t x s) m = theta t m := by
  constructor
  · rw [← termLength_shape (substAux bound t x s),measureShape_subst_absent t bound x s hx,termLength_shape]
  · rw [← theta_shape (substAux bound t x s),measureShape_subst_absent t bound x s hx,theta_shape]

#print axioms measures_subst_absent

end AehligSchwichtenberg2002V2

end

section -- LambdaMeasureSubst


namespace AehligSchwichtenberg2002V2

theorem type_singleton_var (a : Var) : HasType [a] (.var a) a.ty := by
  refine .var (Γ := []) a ⟨?_, ?_⟩
  · intro v hv
    exact (List.not_mem_nil hv).elim
  · intro v
    simp

theorem type_lam_from_body {Γ : Context} {r : Term} {τ : Ty} (a : Var)
    (h : HasType Γ r τ) :
    HasType (freeVarOccurrences (.lam a r)) (.lam a r) (.lolli a.ty τ) := by
  apply HasType.lam a (union_append _ [a])
  apply type_in_context_of_free_occurrences h
  intro v hv
  by_cases he : v = a
  · simp [he]
  · apply List.mem_append_left
    simp [freeVarOccurrences,hv,he]

theorem type_fresh_rename {Γ : Context} {r : Term} {τ : Ty} (a y : Var)
    (hr : HasType Γ r τ) (hy : maxVarId r < y.id) (hty : y.ty = a.ty) :
    HasType ((freeVarOccurrences r).filter (fun v => v != a) ++ [y])
      (renameFreeVar r a y) τ := by
  let A := (freeVarOccurrences r).filter (fun v => v != a)
  have hA : HasType (A ++ [a]) r τ := by
    apply type_in_context_of_free_occurrences hr
    intro v hv
    by_cases he : v=a
    · simp [he]
    · simp [A,hv,he]
  have hY : HasType [y] (.var y) a.ty := hty ▸ type_singleton_var y
  have hd : DisjointCtx A [y] := by
    intro v hv hmem
    have he : v=y := by simpa only [List.mem_singleton] using hmem
    exact free_fresh hy (he ▸ (List.mem_filter.mp hv).1)
  have h := subst_preserves_typing (union_append A [a]) hA hY ⟨hd,union_append A [y]⟩
  rw [substTerm,subst_var_eq_rename hy 0] at h
  exact h

private theorem not_brace_of_type {Γ : Context} {s : Term} {τ : Ty} (ht : HasType Γ s τ) :
    ∀ r, s ≠ .brace r := by
  intro r h
  cases h
  cases ht

private theorem not_brace_subst {q s : Term} (hq : ∀ r, q ≠ .brace r) (hs : ∀ r, s ≠ .brace r)
    (bound : Nat) (x : Var) : ∀ r, substAux bound q x s ≠ .brace r := by
  intro r
  cases q with
  | var a =>
    by_cases he : a=x
    · simpa only [substAux,beq_iff_eq,he,if_true] using hs r
    · simp [substAux,he]
  | lam a u =>
    by_cases he : a=x
    · simp [substAux,he]
    · by_cases hm : a ∈ freeVarOccurrences s <;> simp [substAux,he,hm]
  | const a => simp [substAux]
  | pair a b => simp [substAux]
  | app a b => simp [substAux]
  | brace a => exact (hq a rfl).elim

private theorem theta_app_plain (p q : Term) (N : Nat) (hq : ∀ r, q ≠ .brace r) :
    theta (.app p q) N = theta p N + theta q N := by
  cases q <;> try rfl
  case brace r => exact (hq r rfl).elim

private theorem type_disjoint_fv {A B : Context} {p q : Term} {τ ρ : Ty}
    (hp : HasType A p τ) (hq : HasType B q ρ) (hd : DisjointCtx A B) :
    DisjointCtx (freeVarOccurrences p) (freeVarOccurrences q) :=
  fun v hv hw => hd v (type_free_occ_subset hp v hv) (type_free_occ_subset hq v hw)

def SubstitutionMeasureBound (m : ℕ) (t s u : Term) : Prop :=
  termLength u ≤ termLength t + termLength s ∧ theta u m ≤ theta t m + theta s m

private theorem pair_measure_bound {p q s ap aq : Term} {N : Nat}
    (hp : SubstitutionMeasureBound N p s ap) (hq : SubstitutionMeasureBound N q s aq) :
    SubstitutionMeasureBound N (.pair p q) s (.pair ap aq) := by
  rcases hp with ⟨hpl,hpt⟩
  rcases hq with ⟨hql,hqt⟩
  have hL : max (termLength ap) (termLength aq) ≤ max (termLength p) (termLength q) + termLength s :=
    max_le (hpl.trans (Nat.add_le_add_right (le_max_left _ _) _))
      (hql.trans (Nat.add_le_add_right (le_max_right _ _) _))
  have hT : max (theta ap N) (theta aq N) ≤ max (theta p N) (theta q N) + theta s N :=
    max_le (hpt.trans (Nat.add_le_add_right (le_max_left _ _) _))
      (hqt.trans (Nat.add_le_add_right (le_max_right _ _) _))
  constructor
  · change max (termLength ap) (termLength aq) + 1 ≤ (max (termLength p) (termLength q) + 1) + termLength s
    simpa only [Nat.add_right_comm] using Nat.add_le_add_right hL 1
  · exact hT

private theorem app_measure_bound {p q s : Term} {Q S : Context} {τ ρ : Ty} {N bound : Nat}
    (x : Var) (hq : HasType Q q τ) (hs : HasType S s ρ)
    (hd : DisjointCtx (freeVarOccurrences p) (freeVarOccurrences q))
    (hp : SubstitutionMeasureBound N p s (substAux bound p x s))
    (hb : SubstitutionMeasureBound N q s (substAux bound q x s)) :
    SubstitutionMeasureBound N (.app p q) s (substAux bound (.app p q) x s) := by
  have hPlain := not_brace_of_type hq
  have hSub := not_brace_subst hPlain (not_brace_of_type hs) bound x
  rcases hp with ⟨hpl,hpt⟩
  rcases hb with ⟨hql,hqt⟩
  simp only [SubstitutionMeasureBound,substAux,termLength,
    theta_app_plain _ _ _ hPlain,theta_app_plain _ _ _ hSub]
  by_cases hx : x ∈ freeVarOccurrences p
  · have h := measures_subst_absent q bound x s (hd x hx) N
    rw [h.1,h.2]
    omega
  · have h := measures_subst_absent p bound x s hx N
    rw [h.1,h.2]
    omega

theorem listEntryCount_subst {t : Term} {n : Nat} (h : listEntryCount t = some n)
    (bound : Nat) (x : Var) (s : Term) :
    listEntryCount (substAux bound t x s) = some n := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    rcases list_term_first ⟨n,h⟩ with ⟨τ,rfl⟩ | ⟨τ,d,a,rest,rfl,hl⟩
    · simpa only [substAux] using h
    · obtain ⟨k,hk⟩ := hl
      have he : k+1=n := by simpa [listEntryCount,hk] using h
      have ht := ih k (by omega) hk
      simp [substAux,listEntryCount,ht,he]

private def iteratorWeight (p : Term) (N : ℕ) : ℕ :=
  (listEntryCount p).elim N (fun k => min k N)

private theorem theta_iter (p r : Term) (N : ℕ) :
    theta (.app p (.brace r)) N = theta p N + iteratorWeight p N * (theta r N + termLength r) := by
  cases hc : listEntryCount p <;> simp [theta,iteratorWeight,truncId,hc,Nat.mul_add,Nat.add_assoc]

private theorem iteratorWeight_subst (p s : Term) (x : Var) (bound N : ℕ) :
    iteratorWeight (substAux bound p x s) N ≤ iteratorWeight p N := by
  cases hc : listEntryCount p with
  | none =>
    cases hs : listEntryCount (substAux bound p x s) <;> simp [iteratorWeight,hc,hs]
  | some k => simp [iteratorWeight,hc,listEntryCount_subst hc bound x s]

/-- Both substitution bounds in the exact platform measures. The replacement
need only be typable. Capture avoidance handles overlaps in free variables. -/
theorem affine_subst_measure_aux {Γ S : Context} {t s : Term} {τ ρ : Ty}
    (ht : HasType Γ t τ) (hs : HasType S s ρ) (bound : Nat) (x : Var) (N : ℕ) :
    SubstitutionMeasureBound N t s (substAux bound t x s) := by
  induction t using (measure rawSize).wf.induction generalizing Γ τ bound with
  | h t ih =>
    have smallIH {A : Context} {r : Term} {υ : Ty} (hr : HasType A r υ)
        (small : rawSize r < rawSize t) (B : ℕ) :
        SubstitutionMeasureBound N r s (substAux B r x s) := ih r small hr B
    cases ht with
    | var a hu =>
      by_cases he : a=x <;> simp [SubstitutionMeasureBound,substAux,he,termLength,theta]
    | const G c => simp [SubstitutionMeasureBound,substAux,termLength,theta]
    | @lam G G' a r σ hu hr =>
      by_cases hax : a=x
      · simp [SubstitutionMeasureBound,substAux,hax]
      · by_cases has : a ∈ freeVarOccurrences s
        · let f := Nat.max bound (Nat.max (maxVarId r) (Nat.max (maxVarId s) x.id))+1
          let y : Var := ⟨f,a.ty⟩
          have hyr : maxVarId r < y.id := Nat.lt_succ_of_le
            ((Nat.le_max_left (maxVarId r) _).trans (Nat.le_max_right bound _))
          have hout := smallIH (type_fresh_rename a y hr hyr rfl)
            (by simp [rawSize,renameFreeVar_rawSize]) f
          obtain ⟨hL,hT⟩ := hout
          obtain ⟨hEqL,hEqT⟩ := measures_rename r a y N
          rw [hEqL] at hL
          rw [hEqT] at hT
          rw [substAux,if_neg (by simpa using hax),if_pos has]
          constructor
          · change termLength (substAux f (renameFreeVar r a y) x s)+1 ≤ termLength r+1+termLength s
            omega
          · exact hT
        · obtain ⟨hL,hT⟩ := smallIH hr (by simp [rawSize]) (Nat.max bound a.id)
          rw [substAux,if_neg (by simpa using hax),if_neg has]
          constructor
          · simp only [termLength]; omega
          · exact hT
    | @app A B G p q σ υ hu hp hq =>
      exact app_measure_bound x hq hs (type_disjoint_fv hp hq hu.1)
        (smallIH hp (by simp [rawSize]) bound) (smallIH hq (by simp [rawSize]) bound)
    | @pair G p q σ υ hp hq =>
      rw [substAux]
      exact pair_measure_bound (smallIH hp (by simp [rawSize]) bound) (smallIH hq (by simp [rawSize]) bound)
    | @projLeft G p σ υ hp =>
      exact app_measure_bound x (.const [] .tt) hs (by intro v _ h; simp [freeVarOccurrences] at h)
        (smallIH hp (by simp [rawSize]) bound) (by simp [SubstitutionMeasureBound,substAux,termLength,theta])
    | @projRight G p σ υ hp =>
      exact app_measure_bound x (.const [] .ff) hs (by intro v _ h; simp [freeVarOccurrences] at h)
        (smallIH hp (by simp [rawSize]) bound) (by simp [SubstitutionMeasureBound,substAux,termLength,theta])
    | @boolElim A B G p q r σ hu hp hq hr =>
      have hd := type_disjoint_fv hp (.pair hq hr) hu.1
      have pq := smallIH hp (by simp [rawSize]) bound
      have hq' := smallIH hq (by simp [rawSize]; omega) bound
      have hr' := smallIH hr (by simp [rawSize]; omega) bound
      have he : SubstitutionMeasureBound N (.pair q r) s (substAux bound (.pair q r) x s) := by
        rw [substAux]
        exact pair_measure_bound hq' hr'
      exact app_measure_bound x (.pair hq hr) hs hd pq he
    | @tensorElim A B B' G p r a b σ hab hbind hu hp hr =>
      have hq := type_lam_from_body a (type_lam_from_body b hr)
      have hd : DisjointCtx (freeVarOccurrences p) (freeVarOccurrences (.lam a (.lam b r))) := by
        intro v hv hw
        obtain ⟨hvr,hva,hvb⟩ := free_tensor_binders.mp hw
        apply hu.1 v (type_free_occ_subset hp v hv)
        exact ((hbind.2 v).mp (type_free_occ_subset hr v hvr)).resolve_right (by simp [hva,hvb])
      exact app_measure_bound x hq hs hd (smallIH hp (by simp [rawSize]) bound)
        (smallIH hq (by simp [rawSize]) bound)
    | @listElim G p r σ υ hp hr =>
      have hrx : x ∉ freeVarOccurrences r := fun h => (List.not_mem_nil (type_free_occ_subset hr x h))
      obtain ⟨hL,hT⟩ := smallIH hp (by simp [rawSize]) bound
      obtain ⟨hEqL,hEqT⟩ := measures_subst_absent r bound x s hrx N
      constructor
      · simp only [substAux,termLength,add_zero]
        exact hL
      · simp only [substAux,theta_iter,hEqL,hEqT]
        have he := Nat.mul_le_mul_right (theta r N + termLength r) (iteratorWeight_subst p s x bound N)
        omega

theorem affine_subst_measure {Γ S : Context} {t s : Term} {τ ρ : Ty}
    (ht : HasType Γ t τ) (hs : HasType S s ρ) (x : Var) (N : ℕ) :
    SubstitutionMeasureBound N t s (substTerm t x s) :=
  affine_subst_measure_aux ht hs 0 x N

#print axioms affine_subst_measure

end AehligSchwichtenberg2002V2

end

namespace AehligSchwichtenberg2002V2

theorem _root_.solution {Γ₁ Γ₂ : Context} {t s : Term} {τ ρ : Ty} (x : Var)
    (ht : HasType Γ₁ t τ)
    (hs : HasType Γ₂ s ρ)
    (hdj : DisjointCtx Γ₁ Γ₂) :
    PolyLe (theta (substTerm t x s)) (fun m => theta t m + theta s m) := (fun m => (affine_subst_measure ht hs x m).2)

end AehligSchwichtenberg2002V2
