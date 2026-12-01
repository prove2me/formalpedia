-- Prove2me | solution 1 for AehligSchwichtenberg2002V2.corollary_4_9
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T19:08:53.015966+00:00
-- url     : https://prove2.me/submissions/a6b7f33e-1373-493b-9477-9158be9bb807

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

section -- LambdaContraction


namespace AehligSchwichtenberg2002V2

private theorem ctx_left {A B C : Context} (hu : IsDisjointCtxUnion A B C)
    {v : Var} (h : v ∈ A) : v ∈ C :=
  (hu.2 v).mpr (.inl h)

private theorem ctx_right {A B C : Context} (hu : IsDisjointCtxUnion A B C)
    {v : Var} (h : v ∈ B) : v ∈ C :=
  (hu.2 v).mpr (.inr h)

private theorem type_weaken {A B : Context} {t : Term} {τ : Ty} (ht : HasType A t τ)
    (hAB : ∀ v ∈ A, v ∈ B) : HasType B t τ :=
  type_in_context_of_free_occurrences ht B (fun v hv => hAB v (type_free_occ_subset ht v hv))

private theorem rotate_ctx {A B AB C ABC : Context} (h1 : IsDisjointCtxUnion A B AB)
    (h2 : IsDisjointCtxUnion AB C ABC) :
    IsDisjointCtxUnion A (B ++ C) ABC ∧ DisjointCtx B C := by
  constructor
  · constructor
    · intro v hv hbc
      rcases List.mem_append.mp hbc with hb | hc
      · exact h1.1 v hv hb
      · exact h2.1 v (ctx_left h1 hv) hc
    · intro v
      rw [h2.2 v,h1.2 v,List.mem_append,or_assoc]
  · exact fun v hv hc => h2.1 v (ctx_right h1 hv) hc

theorem mem_free_substTwo_subset {r t s : Term} {a b v : Var}
    (hv : v ∈ freeVarOccurrences (substTwo r a b t s)) :
    (v ∈ freeVarOccurrences r ∧ v ≠ a ∧ v ≠ b) ∨
      v ∈ freeVarOccurrences t ∨ v ∈ freeVarOccurrences s := by
  unfold substTwo at hv
  split at hv
  · let y : Var := ⟨Nat.max (maxVarId r) (Nat.max (maxVarId t)
      (Nat.max (maxVarId s) (Nat.max a.id b.id))) + 1,b.ty⟩
    have hy : maxVarId r < y.id := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    change v ∈ freeVarOccurrences (substTerm (substTerm (renameFreeVar r b y) a t) y s) at hv
    rcases (mem_free_subst_aux _ 0 _ _ _).mp hv with ⟨hinner,hvy⟩ | ⟨_,hs⟩
    · rcases (mem_free_subst_aux _ 0 _ _ _).mp hinner with ⟨hr,hva⟩ | ⟨_,ht⟩
      · rcases (mem_free_rename hy).mp hr with ⟨hvr,hvb⟩ | ⟨he,_⟩
        · exact Or.inl ⟨hvr,hva,hvb⟩
        · exact (hvy he).elim
      · exact Or.inr (.inl ht)
    · exact Or.inr (.inr hs)
  · rcases (mem_free_subst_aux _ 0 _ _ _).mp hv with ⟨hinner,hvb⟩ | ⟨_,hs⟩
    · rcases (mem_free_subst_aux _ 0 _ _ _).mp hinner with ⟨hr,hva⟩ | ⟨_,ht⟩
      · exact Or.inl ⟨hr,hva,hvb⟩
      · exact Or.inr (.inl ht)
    · exact Or.inr (.inr hs)

private theorem tensor_contraction {Γ : Context} {t s r : Term} {x y : Var} {σ : Ty}
    (h : HasType Γ (.app (.app (.app (.const (.tensorPair x.ty y.ty)) t) s)
      (.lam x (.lam y r))) σ) :
    HasType Γ (substTwo r x y t s) σ := by
  cases h with
  | app _ ht _ => cases type_tensor_intro_eq ht
  | @tensorElim Γts Γr Γr' _ _ _ _ _ _ _ hbind hsplit hp hr =>
    obtain ⟨_, Γct, Γs, huS, hct, hs⟩ :=
      inv_application_of_arrow_head hp (fun ht' => type_tensor_partial_eq ht')
    obtain ⟨_, _, Γt, huT, _, ht⟩ :=
      inv_application_of_arrow_head hct (fun hc => type_const_eq hc)
    have inT (v : Var) (hv : v ∈ freeVarOccurrences t) : v ∈ Γts :=
      ctx_left huS (ctx_right huT (type_free_occ_subset ht v hv))
    have inS (v : Var) (hv : v ∈ freeVarOccurrences s) : v ∈ Γts :=
      ctx_right huS (type_free_occ_subset hs v hv)
    have inR (v : Var) (hv : v ∈ freeVarOccurrences r) (hx : v ≠ x) (hy : v ≠ y) :
        v ∈ Γr :=
      ((hbind.2 v).mp (type_free_occ_subset hr v hv)).resolve_right (by simp [hx,hy])
    have hTS : DisjointCtx (freeVarOccurrences t) (freeVarOccurrences s) :=
      fun v ht' hs' => huS.1 v (ctx_right huT (type_free_occ_subset ht v ht'))
        (type_free_occ_subset hs v hs')
    have hT (v : Var) (hv : v ∈ freeVarOccurrences r) (hx : v ≠ x) (hy : v ≠ y) :
        v ∉ freeVarOccurrences t := fun ht' => hsplit.1 v (inT v ht') (inR v hv hx hy)
    have hS (v : Var) (hv : v ∈ freeVarOccurrences r) (hx : v ≠ x) (hy : v ≠ y) :
        v ∉ freeVarOccurrences s := fun hs' => hsplit.1 v (inS v hs') (inR v hv hx hy)
    refine type_in_context_of_free_occurrences (tensor_substTwo_typable hr ht hs hT hS hTS) Γ ?_
    intro v hv
    rcases mem_free_substTwo_subset hv with ⟨hv,hx,hy⟩ | hv | hv
    · exact ctx_right hsplit (inR v hv hx hy)
    · exact ctx_left hsplit (inT v hv)
    · exact ctx_left hsplit (inS v hv)

private theorem cons_iterator_contraction {Γ : Context} {τ ρ : Ty} {d a l t s : Term}
    (ht : HasType Γ
      (.app (.app (.app (.app (.app (.const (.cons τ)) d) a) l) (.brace t)) s) ρ) :
    HasType Γ (.app (.app (.app t d) a) (.app (.app l (.brace t)) s)) ρ := by
  obtain ⟨τ', Γlist, Γs, huS, hlist, hstep, hs⟩ := inv_iterator_application ht
  have he : τ' = τ := Ty.list.inj (type_cons3_eq hlist)
  subst τ'
  obtain ⟨_, Γcda, Γl, huL, hCda, hl⟩ :=
    inv_application_of_arrow_head hlist (fun h => type_cons2_eq h)
  obtain ⟨_, Γcd, Γa, huA, hCd, ha⟩ :=
    inv_application_of_arrow_head hCda (fun h => type_cons1_eq h)
  obtain ⟨_, Γc, Γd, huD, _, hd⟩ :=
    inv_application_of_arrow_head hCd (fun h => type_const_eq h)
  obtain ⟨hur, hLs⟩ := rotate_ctx huL huS
  have hstep' : HasType Γc t (.lolli .diamond (.lolli τ (.lolli ρ ρ))) :=
    type_weaken hstep (fun _ h => (List.not_mem_nil h).elim)
  exact .app hur (.app huA (.app huD hstep' hd) ha)
    (.app ⟨hLs,union_append _ _⟩ (.listElim hl hstep) hs)

theorem subject_conversion {Γ : Context} {t t' : Term} {τ : Ty}
    (ht : HasType Γ t τ) (hc : ConvStep t t') : HasType Γ t' τ := by
  cases hc with
  | beta x t s =>
    cases ht with
    | app hu hf ha =>
      cases hf with
      | lam _ hx body => exact subst_preserves_typing hx body ha hu
    | projLeft hf => cases hf
    | projRight hf => cases hf
    | boolElim _ hf _ _ => cases hf
    | tensorElim _ _ _ _ _ hf _ => cases hf
    | listElim hf _ => cases hf
  | projTt t s =>
    cases ht with
    | app _ hp _ => cases hp
    | projLeft hp => cases hp with | pair ht _ => exact ht
  | projFf t s =>
    cases ht with
    | app _ hp _ => cases hp
    | projRight hp => cases hp with | pair _ hs => exact hs
  | ifTt t s =>
    cases ht with
    | app _ hb _ => cases hb
    | boolElim hu _ ht _ => exact type_weaken ht (fun _ h => ctx_right hu h)
  | ifFf t s =>
    cases ht with
    | app _ hb _ => cases hb
    | boolElim hu _ _ hs => exact type_weaken hs (fun _ h => ctx_right hu h)
  | tensorBeta α β t s x y r hx hy hxy =>
    subst α
    subst β
    exact tensor_contraction ht
  | iterNil α t s =>
    obtain ⟨_,_,_,hu,_,_,hs⟩ := inv_iterator_application ht
    exact type_weaken hs (fun _ h => ctx_right hu h)
  | iterCons α d a l t s _ =>
    exact cons_iterator_contraction ht

end AehligSchwichtenberg2002V2

end

section -- LambdaReduction


namespace AehligSchwichtenberg2002V2

theorem reduction_source_app {t t' : Term} (h : RedStep t t') :
    ∃ f a, t = .app f a := by
  cases h with
  | conv hc => cases hc <;> exact ⟨_,_,rfl⟩
  | appLeft _ _ => exact ⟨_,_,rfl⟩
  | appRight _ _ => exact ⟨_,_,rfl⟩

theorem subject_reduction {Γ : Context} {t t' : Term} {τ : Ty}
    (ht : HasType Γ t τ) (hred : RedStep t t') : HasType Γ t' τ := by
  induction hred generalizing Γ τ with
  | conv hc => exact subject_conversion ht hc
  | appLeft s hr ih =>
    cases ht with
    | app hu hf ha => exact .app hu (ih hf) ha
    | projLeft hf => exact .projLeft (ih hf)
    | projRight hf => exact .projRight (ih hf)
    | boolElim hu hb hs hr => exact .boolElim hu (ih hb) hs hr
    | tensorElim x y hxy hctx hu hf hs => exact .tensorElim x y hxy hctx hu (ih hf) hs
    | listElim hf ht => exact .listElim (ih hf) ht
  | appRight f hr ih =>
    obtain ⟨s,a,he⟩ := reduction_source_app hr
    cases he
    cases ht with
    | app hu hf ha => exact .app hu hf (ih ha)

theorem subject_reduction_star {Γ : Context} {t t' : Term} {τ : Ty}
    (ht : HasType Γ t τ) (hred : RedStar t t') : HasType Γ t' τ := by
  induction hred with
  | refl => exact ht
  | step h _ ih => exact ih (subject_reduction ht h)

end AehligSchwichtenberg2002V2

end

section -- LambdaBinaryList


namespace AehligSchwichtenberg2002V2

theorem conversion_free_subset {t t' : Term} (h : ConvStep t t') :
    ∀ v ∈ freeVarOccurrences t', v ∈ freeVarOccurrences t := by
  cases h with
  | beta x r s =>
    intro v hv
    rcases (mem_free_subst_aux r 0 x v s).mp hv with ⟨hr,hn⟩ | ⟨_,hs⟩
    · exact List.mem_append_left _ (by simp [freeVarOccurrences,hr,hn])
    · exact List.mem_append_right _ hs
  | projTt t s =>
    intro v hv
    simp [freeVarOccurrences,hv]
  | projFf t s =>
    intro v hv
    simp [freeVarOccurrences,hv]
  | ifTt t s =>
    intro v hv
    simp [freeVarOccurrences,hv]
  | ifFf t s =>
    intro v hv
    simp [freeVarOccurrences,hv]
  | tensorBeta _ _ _ _ _ _ _ _ _ _ =>
    intro v hv
    rcases mem_free_substTwo_subset hv with ⟨hr,hx,hy⟩ | ht | hs
    · exact List.mem_append_right _ (free_tensor_binders.mpr ⟨hr,hx,hy⟩)
    · simp [freeVarOccurrences,ht]
    · simp [freeVarOccurrences,hs]
  | iterNil _ _ _ =>
    intro v hv
    exact List.mem_append_right _ hv
  | iterCons _ _ _ _ _ _ _ =>
    intro v hv
    simp only [freeVarOccurrences,List.mem_append,List.not_mem_nil,false_or] at hv ⊢
    tauto

theorem reduction_free_subset {t t' : Term} (h : RedStep t t') :
    ∀ v ∈ freeVarOccurrences t', v ∈ freeVarOccurrences t := by
  induction h with
  | conv hc => exact conversion_free_subset hc
  | appLeft s hr ih =>
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_append_left _ (ih v hv)
    · exact List.mem_append_right _ hv
  | appRight t hr ih =>
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_append_left _ hv
    · exact List.mem_append_right _ (ih v hv)

theorem reduction_star_free_subset {t t' : Term} (h : RedStar t t') :
    ∀ v ∈ freeVarOccurrences t', v ∈ freeVarOccurrences t := by
  induction h with
  | refl => exact fun _ h => h
  | step hred hstar ih => exact fun v hv => reduction_free_subset hred v (ih v hv)

theorem binary_list_free_occurrences {Γ : Context} {l : Term} {n : Nat}
    (ht : HasType Γ l Ty.bin) (hac : IsAlmostClosed l) (hn : IsNormal l)
    (hc : listEntryCount l = some n) :
    (freeVarOccurrences l).Nodup ∧ (freeVarOccurrences l).length = n := by
  induction n using Nat.strong_induction_on generalizing Γ l with
  | h n ih =>
    rcases list_term_first ⟨n,hc⟩ with ⟨τ,rfl⟩ | ⟨τ,d,a,s,rfl,hlist⟩
    · have hn0 : n = 0 := by simpa [listEntryCount] using hc.symm
      simp [freeVarOccurrences,hn0]
    · obtain ⟨k,hk⟩ := hlist
      have hkn : k+1 = n := by simpa [listEntryCount,hk] using hc
      have htau : Ty.bool = τ := Ty.list.inj (type_cons3_eq ht)
      subst τ
      obtain ⟨_,Γcda,Γs,huS,htCda,hs⟩ := inv_application_of_arrow_head ht
        (fun h => type_cons2_eq h)
      obtain ⟨_,Γcd,Γa,huA,htCd,ha⟩ := inv_application_of_arrow_head htCda
        (fun h => type_cons1_eq h)
      obtain ⟨_,_,Γd,huD,_,hd⟩ := inv_application_of_arrow_head htCd
        (fun h => type_const_eq h)
      have had := almost_app_right (almost_app_left (almost_app_left hac))
      have hnd := normal_app_right (normal_app_left (normal_app_left hn))
      obtain ⟨x,_,hDx⟩ := (canonical_forms had hnd).2.2 hd
      have haa := almost_app_right (almost_app_left hac)
      have hna := normal_app_right (normal_app_left hn)
      have haConst : freeVarOccurrences a = [] := by
        rcases (canonical_forms haa hna).2.1 ha with ha' | ha' <;> simp [ha',freeVarOccurrences]
      have hxf : x ∈ freeVarOccurrences d := by simp [hDx,freeVarOccurrences]
      have hxGamma : x ∈ Γcda := (huA.2 x).mpr (.inl ((huD.2 x).mpr (.inr
        (type_free_occ_subset hd x hxf))))
      have hxNot : x ∉ freeVarOccurrences s := fun h =>
        huS.1 x hxGamma (type_free_occ_subset hs x h)
      obtain ⟨hndup,hlen⟩ := ih k (by omega) hs (almost_app_right hac) (normal_app_right hn) hk
      simp [freeVarOccurrences,hDx,haConst,List.nodup_cons,hxNot,hndup,hlen,hkn]

theorem non_size_increase_checked {f l w : Term} {n : Nat}
    (hf : HasType [] f (.lolli Ty.bin Ty.bin))
    (hl : IsCanonicalListInput .bool l n)
    (hred : RedStar (.app f l) w) (hnorm : IsNormal w) :
    ∃ m : Nat, listEntryCount w = some m ∧ m ≤ n := by
  obtain ⟨Γ,hΓ,hlType,hlNorm,hlCount⟩ := hl
  have hCtx : IsDisjointCtxUnion [] Γ Γ := ⟨fun _ h => (List.not_mem_nil h).elim,by
    intro v
    simp⟩
  have hStart := HasType.app hCtx hf hlType
  have hW := subject_reduction_star hStart hred
  have hAlmostL : IsAlmostClosed l := by
    intro v hv
    exact hΓ v (type_free_occ_subset hlType v (by simpa [freeVars] using hv))
  have hAlmostW : IsAlmostClosed w := by
    intro v hv
    exact hΓ v (type_free_occ_subset hW v (by simpa [freeVars] using hv))
  obtain ⟨m,hm⟩ := (canonical_forms hAlmostW hnorm).1 .bool hW
  obtain ⟨_,hLenL⟩ := binary_list_free_occurrences hlType hAlmostL hlNorm hlCount
  obtain ⟨hDupW,hLenW⟩ := binary_list_free_occurrences hW hAlmostW hnorm hm
  have hfNo : freeVarOccurrences f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun v hv => List.not_mem_nil (type_free_occ_subset hf v hv)
  have hsub : freeVarOccurrences w ⊆ freeVarOccurrences l := by
    intro v hv
    simpa [freeVarOccurrences,hfNo] using reduction_star_free_subset hred v hv
  refine ⟨m,hm,?_⟩
  simpa [hLenL,hLenW] using hDupW.length_le_of_subset hsub

end AehligSchwichtenberg2002V2

end

section -- LambdaIteratorMeasure


namespace AehligSchwichtenberg2002V2

/-- A typed syntactic list supplies distinct free variables, one from
each token argument. Neither normality nor almost-closedness is needed. -/
theorem typed_list_token_witnesses {Γ : Context} {l : Term} {τ : Ty} {n : Nat}
    (ht : HasType Γ l (.list τ)) (hc : listEntryCount l = some n) :
    ∃ W : List Var, W.Nodup ∧ W.length = n ∧ W ⊆ freeVarOccurrences l := by
  induction n using Nat.strong_induction_on generalizing Γ l with
  | h n ih =>
    rcases list_term_first ⟨n,hc⟩ with ⟨υ,rfl⟩ | ⟨υ,d,a,s,rfl,hlist⟩
    · have hn0 : n = 0 := by simpa [listEntryCount] using hc.symm
      exact ⟨[],List.nodup_nil,by simp [hn0],fun _ h => (List.not_mem_nil h).elim⟩
    · obtain ⟨k,hk⟩ := hlist
      have hkn : k+1 = n := by simpa [listEntryCount,hk] using hc
      have htau : τ = υ := Ty.list.inj (type_cons3_eq ht)
      subst υ
      obtain ⟨_,Γcda,Γs,huS,htCda,hs⟩ := inv_application_of_arrow_head ht
        (fun h => type_cons2_eq h)
      obtain ⟨_,Γcd,Γa,huA,htCd,_⟩ := inv_application_of_arrow_head htCda
        (fun h => type_cons1_eq h)
      obtain ⟨_,_,Γd,huD,_,hd⟩ := inv_application_of_arrow_head htCd
        (fun h => type_const_eq h)
      have hf := (token_has_free_variable hd).2
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (freeVars d) hf
      have hxf : x ∈ freeVarOccurrences d := by simpa [freeVars] using hx
      have hxGamma : x ∈ Γcda := (huA.2 x).mpr (.inl ((huD.2 x).mpr (.inr
        (type_free_occ_subset hd x hxf))))
      obtain ⟨W,hndup,hlen,hin⟩ := ih k (by omega) hs hk
      have hxNot : x ∉ W := fun h =>
        huS.1 x hxGamma (type_free_occ_subset hs x (hin h))
      refine ⟨x::W,List.nodup_cons.mpr ⟨hxNot,hndup⟩,by simpa [hlen] using hkn,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simp [freeVarOccurrences,hxf]
      · simp [freeVarOccurrences,hin hv]

theorem theta_app_of_typed {Γ : Context} {s : Term} {τ : Ty}
    (ht : HasType Γ s τ) (t : Term) (N : Nat) :
    theta (.app t s) N = theta t N + theta s N := by
  cases s <;> try rfl
  case brace => cases ht

private theorem theta_iterator_of_count {l t : Term} {n N : Nat}
    (hc : listEntryCount l = some n) (hN : n ≤ N) :
    theta (.app l (.brace t)) N = theta l N + n * theta t N + n * termLength t := by
  simp [theta,hc,truncId,Nat.min_eq_left hN]

/-- In the exact platform step measure, consuming a typed list cons
lowers the combined potential and length by exactly one. -/
theorem iter_cons_step_measure_exact {Γ : Context} {α ρ : Ty} {d a l t s : Term}
    (ht : HasType Γ (.app (.app (.app (.app (.app (.const (.cons α)) d) a) l) (.brace t)) s) ρ)
    (hl : IsListTerm l) (N : Nat)
    (hN : freeVarCard (.app (.app (.app (.app (.app (.const (.cons α)) d) a) l) (.brace t)) s) ≤ N) :
    stepMeasure (.app (.app (.app (.app (.app (.const (.cons α)) d) a) l) (.brace t)) s) N =
      stepMeasure (.app (.app (.app t d) a) (.app (.app l (.brace t)) s)) N + 1 := by
  obtain ⟨k,hk⟩ := hl
  obtain ⟨υ,Γlist,Γs,_,hList,_,hs⟩ := inv_iterator_application ht
  have htype : υ = α := Ty.list.inj (type_cons3_eq hList)
  subst υ
  have hcount : listEntryCount (.app (.app (.app (.const (.cons α)) d) a) l) = some (k+1) := by
    simp [listEntryCount,hk]
  obtain ⟨W,hWdu,hWlen,hWin⟩ := typed_list_token_witnesses hList hcount
  have hWsub : W ⊆ freeVars
      (.app (.app (.app (.app (.app (.const (.cons α)) d) a) l) (.brace t)) s) := by
    intro v hv
    rw [freeVars,List.mem_eraseDups]
    exact List.mem_append_left _ (List.mem_append_left _ (hWin hv))
  have hkN : k+1 ≤ N := by
    have h := (hWdu.length_le_of_subset hWsub).trans hN
    rwa [hWlen] at h
  obtain ⟨_,Γcda,Γl,_,hCda,hTail⟩ :=
    inv_application_of_arrow_head hList (fun h => type_cons2_eq h)
  obtain ⟨_,Γcd,Γa,_,hCd,ha⟩ :=
    inv_application_of_arrow_head hCda (fun h => type_cons1_eq h)
  obtain ⟨_,_,Γd,_,_,hd⟩ :=
    inv_application_of_arrow_head hCd (fun h => type_const_eq h)
  have hkN' : k ≤ N := by omega
  simp only [stepMeasure,termLength,theta_app_of_typed hs,theta_app_of_typed hTail,
    theta_app_of_typed ha,theta_app_of_typed hd,theta,hcount,hk,truncId,
    Nat.min_eq_left hkN,Nat.min_eq_left hkN']
  ring

end AehligSchwichtenberg2002V2

end

section -- LambdaMeasureCongruence


namespace AehligSchwichtenberg2002V2

private theorem red_cons1_shape {τ : Ty} {d r : Term}
    (hr : RedStep (.app (.const (.cons τ)) d) r) :
    ∃ d', r = .app (.const (.cons τ)) d' := by
  cases hr with
  | conv h => cases h
  | appLeft _ h =>
    obtain ⟨_,_,he⟩ := reduction_source_app h
    cases he
  | appRight _ h => exact ⟨_,rfl⟩

private theorem red_cons2_shape {τ : Ty} {d a r : Term}
    (hr : RedStep (.app (.app (.const (.cons τ)) d) a) r) :
    ∃ d' a', r = .app (.app (.const (.cons τ)) d') a' := by
  cases hr with
  | conv h => cases h
  | appLeft _ h =>
    obtain ⟨d',rfl⟩ := red_cons1_shape h
    exact ⟨d',a,rfl⟩
  | appRight _ h => exact ⟨d,_,rfl⟩

/-- No reduction inside a syntactic list can change its constructor spine. -/
theorem red_listEntryCount {l l' : Term} {n : Nat}
    (hc : listEntryCount l = some n) (h : RedStep l l') :
    listEntryCount l' = some n := by
  induction n using Nat.strong_induction_on generalizing l l' with
  | h n ih =>
    rcases list_term_first ⟨n,hc⟩ with ⟨τ,rfl⟩ | ⟨τ,d,a,s,rfl,hlist⟩
    · obtain ⟨_,_,he⟩ := reduction_source_app h
      cases he
    · obtain ⟨k,hk⟩ := hlist
      have hkn : k+1 = n := by simpa [listEntryCount,hk] using hc
      cases h with
      | conv h => cases h
      | appLeft _ h =>
        obtain ⟨d',a',rfl⟩ := red_cons2_shape h
        simp [listEntryCount,hk,hkn]
      | appRight _ h =>
        have htail := ih k (by omega) hk h
        simp [listEntryCount,htail,hkn]

theorem stepMeasure_application_le (f s : Term) (N : Nat) :
    stepMeasure (.app f s) N ≤ stepMeasure f N + stepMeasure s N := by
  cases s <;> try (simp only [stepMeasure,theta,termLength] <;> omega)
  case brace u =>
    cases hc : listEntryCount f with
    | none => simp [stepMeasure,theta,termLength,hc] <;> omega
    | some k =>
      have ht : k.min N * theta u N ≤ N * theta u N := Nat.mul_le_mul_right _ (Nat.min_le_right k N)
      have hl : k.min N * termLength u ≤ N * termLength u := Nat.mul_le_mul_right _ (Nat.min_le_right k N)
      simp [stepMeasure,theta,termLength,hc,truncId] <;> omega

theorem stepMeasure_left_congruence {f f' : Term} {N : Nat}
    (hr : RedStep f f') (hdec : stepMeasure f' N < stepMeasure f N) (s : Term) :
    stepMeasure (.app f' s) N < stepMeasure (.app f s) N := by
  cases s <;> try (simp only [stepMeasure,theta,termLength] at hdec ⊢ <;> omega)
  case brace t =>
    cases hc : listEntryCount f with
    | none =>
      have he : stepMeasure (.app f (.brace t)) N = stepMeasure f N + stepMeasure (.brace t) N := by
        simp [stepMeasure,theta,termLength,hc] <;> omega
      calc
        _ ≤ stepMeasure f' N + stepMeasure (.brace t) N := stepMeasure_application_le _ _ _
        _ < _ := by rw [he]; omega
    | some k =>
      have hc' := red_listEntryCount hc hr
      simp [stepMeasure,theta,termLength,hc,hc'] at hdec ⊢
      omega

/-- Congruence on the right-hand argument of a typable application.
Both before and after the step, that argument is not a bare brace. -/
theorem stepMeasure_right_congruence {Γ : Context} {f s s' : Term} {τ : Ty} {N : Nat}
    (ht : HasType Γ (.app f s) τ) (hr : RedStep s s')
    (hdec : stepMeasure s' N < stepMeasure s N) :
    stepMeasure (.app f s') N < stepMeasure (.app f s) N := by
  obtain ⟨g,a,he⟩ := reduction_source_app hr
  cases he
  cases ht with
  | app _ hf hs =>
    have ht' := subject_reduction hs hr
    cases s' <;> try (simp only [stepMeasure,theta,termLength] at hdec ⊢ <;> omega)
    case brace => cases ht'

end AehligSchwichtenberg2002V2

end

section -- LambdaMeasureReduction


namespace AehligSchwichtenberg2002V2

private theorem freeVars_nodup (ts : List Var) : ts.eraseDups.Nodup := by
  induction ts using (measure List.length).wf.induction with
  | h ts ih =>
    cases ts with
    | nil => simp
    | cons v ts =>
      rw [List.eraseDups_cons,List.nodup_cons,List.mem_eraseDups]
      refine ⟨by simp, ih _ ?_⟩
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem freeVarCard_mono {t u : Term}
    (h : freeVarOccurrences t ⊆ freeVarOccurrences u) : freeVarCard t ≤ freeVarCard u :=
  (freeVars_nodup _).length_le_of_subset (fun _ hv => List.mem_eraseDups.mpr (h (List.mem_eraseDups.mp hv)))

private theorem measure_iter_nil {Γ : Context} {α ρ : Ty} {t s : Term} {N : Nat}
    (ht : HasType Γ (.app (.app (.const (.nil α)) (.brace t)) s) ρ) :
    stepMeasure s N < stepMeasure (.app (.app (.const (.nil α)) (.brace t)) s) N := by
  obtain ⟨_,_,_,_,_,_,hs⟩ := inv_iterator_application ht
  simp only [stepMeasure,termLength,theta_app_of_typed hs,theta,listEntryCount,truncId,
    Nat.zero_min,zero_mul,zero_add,add_zero]
  omega

/-- A reduction to the two substitution contractions in Theorem 4.8.
All other root contractions and both congruence rules are discharged. -/
theorem strict_step_measure_from_substitutions
    (hβ : ∀ {Γ : Context} {x : Var} {r s : Term} {τ : Ty} (N : Nat),
      HasType Γ (.app (.lam x r) s) τ →
      freeVarCard (.app (.lam x r) s) ≤ N →
      stepMeasure (substTerm r x s) N < stepMeasure (.app (.lam x r) s) N)
    (hTensor : ∀ {Γ : Context} {x y : Var} {t s r : Term} {τ : Ty} (N : Nat), x ≠ y →
      HasType Γ (.app (.app (.app (.const (.tensorPair x.ty y.ty)) t) s) (.lam x (.lam y r))) τ →
      freeVarCard (.app (.app (.app (.const (.tensorPair x.ty y.ty)) t) s) (.lam x (.lam y r))) ≤ N →
      stepMeasure (substTwo r x y t s) N <
        stepMeasure (.app (.app (.app (.const (.tensorPair x.ty y.ty)) t) s) (.lam x (.lam y r))) N)
    {Γ : Context} {t t' : Term} {τ : Ty} (ht : HasType Γ t τ) (N : Nat)
    (hN : freeVarCard t ≤ N) (hred : RedStep t t') :
    stepMeasure t' N < stepMeasure t N := by
  induction hred generalizing Γ τ with
  | conv hc =>
    cases hc with
    | beta _ _ _ => exact hβ N ht hN
    | projTt _ _ =>
      simp only [stepMeasure,theta,termLength,Nat.max_def]
      split <;> split <;> omega
    | projFf _ _ =>
      simp only [stepMeasure,theta,termLength,Nat.max_def]
      split <;> split <;> omega
    | ifTt _ _ =>
      simp only [stepMeasure,theta,termLength,Nat.max_def]
      split <;> split <;> omega
    | ifFf _ _ =>
      simp only [stepMeasure,theta,termLength,Nat.max_def]
      split <;> split <;> omega
    | tensorBeta α β t s x y r hx hy hxy =>
      subst α
      subst β
      exact hTensor N hxy ht hN
    | iterNil _ _ _ => exact measure_iter_nil ht
    | iterCons _ _ _ _ _ _ hl =>
      rw [iter_cons_step_measure_exact ht hl N hN]
      exact Nat.lt_succ_self _
  | @appLeft f f' s hr ih =>
    have hF : freeVarCard f ≤ N := (freeVarCard_mono
      (u := .app f s) (fun _ h => List.mem_append_left _ h)).trans hN
    apply stepMeasure_left_congruence hr _ s
    cases ht with
    | app _ hf _ => exact ih hf hF
    | projLeft hf => exact ih hf hF
    | projRight hf => exact ih hf hF
    | boolElim _ hf _ _ => exact ih hf hF
    | tensorElim _ _ _ _ _ hf _ => exact ih hf hF
    | listElim hf _ => exact ih hf hF
  | @appRight f s s' hr ih =>
    have hS : freeVarCard s ≤ N := (freeVarCard_mono
      (u := .app f s) (fun _ h => List.mem_append_right _ h)).trans hN
    apply stepMeasure_right_congruence ht hr
    obtain ⟨g,a,he⟩ := reduction_source_app hr
    cases he
    cases ht with
    | app _ _ hs => exact ih hs hS

theorem chain_bound_of_strict_step_measure
    (hstrict : ∀ {Γ : Context} {t t' : Term} {τ : Ty} (N : Nat),
      HasType Γ t τ → freeVarCard t ≤ N → RedStep t t' → stepMeasure t' N < stepMeasure t N)
    {Γ : Context} {t t' : Term} {τ : Ty} {k N : Nat}
    (ht : HasType Γ t τ) (hN : freeVarCard t ≤ N) (hsteps : RedSteps k t t') :
    k ≤ stepMeasure t N := by
  induction hsteps with
  | zero => exact Nat.zero_le _
  | succ hr _ ih =>
    have htail := ih (subject_reduction ht hr) ((freeVarCard_mono (reduction_free_subset hr)).trans hN)
    have hstep := hstrict N ht hN hr
    omega

end AehligSchwichtenberg2002V2

#print axioms AehligSchwichtenberg2002V2.strict_step_measure_from_substitutions
#print axioms AehligSchwichtenberg2002V2.chain_bound_of_strict_step_measure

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

section -- LambdaStrictMeasure


namespace AehligSchwichtenberg2002V2

private theorem type_subst_from_fv {Γ A : Context} {r t : Term} {a : Var} {τ : Ty}
    (hr : HasType Γ r τ) (ht : HasType A t a.ty)
    (h : ∀ v ∈ freeVarOccurrences r, v ≠ a → v ∉ freeVarOccurrences t) :
    HasType ((freeVarOccurrences r).filter (fun v => v != a) ++ freeVarOccurrences t)
      (substTerm r a t) τ := by
  let F := (freeVarOccurrences r).filter (fun v => v != a)
  have hr' : HasType (F ++ [a]) r τ := by
    apply type_in_context_of_free_occurrences hr
    intro v hv
    by_cases he : v=a <;> simp [F,hv,he]
  have hd : DisjointCtx F (freeVarOccurrences t) := by
    intro v hv
    obtain ⟨hmem,hne⟩ := List.mem_filter.mp hv
    exact h v hmem (by simpa using hne)
  exact subst_preserves_typing (union_append F [a]) hr' (type_in_free_occurrence_context ht)
      ⟨hd,union_append _ _⟩

private theorem sequential_measure {Γ A B : Context} {r t s : Term} {a b : Var} {τ : Ty}
    (hr : HasType Γ r τ) (ht : HasType A t a.ty) (hs : HasType B s b.ty)
    (fresh : b ∉ freeVarOccurrences t)
    (h : ∀ v ∈ freeVarOccurrences r, v ≠ a → v ≠ b → v ∉ freeVarOccurrences t) (N : ℕ) :
    stepMeasure (substTerm (substTerm r a t) b s) N ≤
      stepMeasure r N + stepMeasure t N + stepMeasure s N := by
  have h' (v : Var) (hv : v ∈ freeVarOccurrences r) (ha : v ≠ a) :
      v ∉ freeVarOccurrences t := by
    by_cases he : v=b
    · simpa only [he] using fresh
    · exact h v hv ha he
  obtain ⟨hLa,hTa⟩ := affine_subst_measure hr ht a N
  obtain ⟨hLb,hTb⟩ := affine_subst_measure (type_subst_from_fv hr ht h') hs b N
  unfold stepMeasure
  omega

private theorem tensor_measure_subst {Γ A B : Context} {r t s : Term} {a b : Var} {τ : Ty}
    (hr : HasType Γ r τ) (ht : HasType A t a.ty) (hs : HasType B s b.ty)
    (h : ∀ v ∈ freeVarOccurrences r, v ≠ a → v ≠ b → v ∉ freeVarOccurrences t) (N : ℕ) :
    stepMeasure (substTwo r a b t s) N ≤ stepMeasure r N + stepMeasure t N + stepMeasure s N := by
  unfold substTwo
  split
  · let f := Nat.max (maxVarId r) (Nat.max (maxVarId t) (Nat.max (maxVarId s) (Nat.max a.id b.id)))+1
    let y : Var := ⟨f,b.ty⟩
    have hyr : maxVarId r < y.id := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have hyt : maxVarId t < y.id := Nat.lt_succ_of_le
      ((Nat.le_max_left (maxVarId t) _).trans (Nat.le_max_right (maxVarId r) _))
    have hv (v : Var) (hm : v ∈ freeVarOccurrences (renameFreeVar r b y)) (ha : v ≠ a) (hy : v ≠ y) :
        v ∉ freeVarOccurrences t := by
      rcases (mem_free_rename hyr).mp hm with ⟨hm,hb⟩ | ⟨he,_⟩
      · exact h v hm ha hb
      · exact (hy he).elim
    have hout := sequential_measure (type_fresh_rename b y hr hyr rfl) ht
      (show HasType B s y.ty from hs) (free_fresh hyt) hv N
    have e := measures_rename r b y N
    simp only [stepMeasure,e.1,e.2] at hout ⊢
    exact hout
  · rename_i hnot
    exact sequential_measure hr ht hs hnot h N

theorem strict_beta_measure {Γ : Context} {x : Var} {r s : Term} {τ : Ty} (N : Nat)
    (ht : HasType Γ (.app (.lam x r) s) τ) :
    stepMeasure (substTerm r x s) N < stepMeasure (.app (.lam x r) s) N := by
  cases ht with
  | app _ hf hs =>
    cases hf with
    | lam _ _ hr =>
      obtain ⟨hL,hT⟩ := affine_subst_measure hr hs x N
      simp only [stepMeasure,termLength,theta_app_of_typed hs,theta]
      omega
  | projLeft h => cases h
  | projRight h => cases h
  | boolElim _ h _ _ => cases h
  | tensorElim _ _ _ _ _ h _ => cases h
  | listElim h _ => cases h

theorem strict_tensor_measure {Γ : Context} {x y : Var} {t s r : Term} {σ : Ty} (N : Nat)
    (h : HasType Γ (.app (.app (.app (.const (.tensorPair x.ty y.ty)) t) s)
      (.lam x (.lam y r))) σ) :
    stepMeasure (substTwo r x y t s) N <
      stepMeasure (.app (.app (.app (.const (.tensorPair x.ty y.ty)) t) s)
        (.lam x (.lam y r))) N := by
  cases h with
  | app _ ht _ => cases type_tensor_intro_eq ht
  | @tensorElim Γts Γr Γr' _ _ _ _ _ _ _ hbind hsplit hp hr =>
    obtain ⟨_, Γct, Γs, huS, hct, hs⟩ :=
      inv_application_of_arrow_head hp (fun ht' => type_tensor_partial_eq ht')
    obtain ⟨_, _, Γt, huT, _, ht⟩ :=
      inv_application_of_arrow_head hct (fun hc => type_const_eq hc)
    have inT (v : Var) (hv : v ∈ freeVarOccurrences t) : v ∈ Γts :=
      (huS.2 v).mpr (Or.inl ((huT.2 v).mpr (Or.inr (type_free_occ_subset ht v hv))))
    have inR (v : Var) (hv : v ∈ freeVarOccurrences r) (hx : v ≠ x) (hy : v ≠ y) : v ∈ Γr :=
      ((hbind.2 v).mp (type_free_occ_subset hr v hv)).resolve_right (by simp [hx,hy])
    have hf (v : Var) (hv : v ∈ freeVarOccurrences r) (hx : v ≠ x) (hy : v ≠ y) :
        v ∉ freeVarOccurrences t := fun hv' => hsplit.1 v (inT v hv') (inR v hv hx hy)
    have hBound := tensor_measure_subst hr ht hs hf N
    have hcont := type_lam_from_body x (type_lam_from_body y hr)
    simp only [stepMeasure,termLength,theta_app_of_typed hcont,theta_app_of_typed hs,
      theta_app_of_typed ht,theta] at hBound ⊢
    omega

theorem strict_step_measure_checked {Γ : Context} {t t' : Term} {τ : Ty} (N : Nat)
    (ht : HasType Γ t τ) (hN : freeVarCard t ≤ N) (hred : RedStep t t') :
    stepMeasure t' N < stepMeasure t N :=
  strict_step_measure_from_substitutions (fun m h _ => strict_beta_measure m h)
    (fun m _ h _ => strict_tensor_measure m h) ht N hN hred

theorem chains_bound_checked {Γ : Context} {t t' : Term} {τ : Ty} {k : Nat}
    (ht : HasType Γ t τ) (h : RedSteps k t t') : k ≤ stepMeasure t (freeVarCard t) :=
  chain_bound_of_strict_step_measure (fun n ht hf hr => strict_step_measure_checked n ht hf hr)
    ht le_rfl h

#print axioms strict_step_measure_checked
#print axioms chains_bound_checked

end AehligSchwichtenberg2002V2

end

section -- LambdaDegreeGrowth


namespace AehligSchwichtenberg2002V2

/-- An explicit nonnegative coefficient for the brace-depth estimate. -/
def measureCoefficient : Term → Nat
  | .var _ => 1
  | .const _ => 1
  | .app t s => measureCoefficient t + measureCoefficient s
  | .lam _ t => measureCoefficient t + 1
  | .pair t s => measureCoefficient t + measureCoefficient s + 1
  | .brace t => measureCoefficient t

theorem theta_apply_le (t s : Term) (N : Nat) :
    theta (.app t s) N ≤ theta t N + theta s N := by
  cases s <;> try exact le_rfl
  case brace u =>
    cases he : listEntryCount t with
    | none => simp [theta,he]
    | some k =>
      have hb : truncId k N ≤ N := Nat.min_le_right _ _
      have ht := Nat.mul_le_mul_right (theta u N) hb
      have hl := Nat.mul_le_mul_right (termLength u) hb
      simp only [theta,he]
      omega

theorem stepMeasure_apply_le (t s : Term) (N : Nat) :
    stepMeasure (.app t s) N ≤ stepMeasure t N + stepMeasure s N := by
  have h := theta_apply_le t s N
  simp only [stepMeasure,termLength]
  omega

private theorem depth_factor_le (N : Nat) {i j : Nat} (h : i ≤ j) :
    (N+1)^i ≤ (N+1)^j :=
  Nat.pow_le_pow_right (by omega) h

theorem stepMeasure_braceDegree (t : Term) (N : Nat) :
    stepMeasure t N ≤ measureCoefficient t * (N+1)^(braceDepth t) := by
  induction t with
  | var x => simp [stepMeasure,theta,termLength,measureCoefficient,braceDepth]
  | const c => simp [stepMeasure,theta,termLength,measureCoefficient,braceDepth]
  | app t s ht hs =>
    let j := max (braceDepth t) (braceDepth s)
    have h₁ := ht.trans (Nat.mul_le_mul_left _ (depth_factor_le N (le_max_left (braceDepth t) (braceDepth s))))
    have h₂ := hs.trans (Nat.mul_le_mul_left _ (depth_factor_le N (le_max_right (braceDepth t) (braceDepth s))))
    change _ ≤ (measureCoefficient t + measureCoefficient s)*(N+1)^j
    rw [Nat.add_mul]
    exact (stepMeasure_apply_le _ _ _).trans (Nat.add_le_add h₁ h₂)
  | lam x t ht =>
    have hpow : 1 ≤ (N+1)^(braceDepth t) := Nat.one_le_pow _ _ (by omega)
    change theta t N + (termLength t+1) ≤ (measureCoefficient t+1)*(N+1)^(braceDepth t)
    rw [Nat.add_mul,Nat.one_mul]
    unfold stepMeasure at ht
    omega
  | pair t s ht hs =>
    let j := max (braceDepth t) (braceDepth s)
    have h₁ := ht.trans (Nat.mul_le_mul_left _ (depth_factor_le N (le_max_left (braceDepth t) (braceDepth s))))
    have h₂ := hs.trans (Nat.mul_le_mul_left _ (depth_factor_le N (le_max_right (braceDepth t) (braceDepth s))))
    have hT : max (theta t N) (theta s N) ≤ theta t N + theta s N :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hL : max (termLength t) (termLength s) ≤ termLength t + termLength s :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hpow : 1 ≤ (N+1)^j := Nat.one_le_pow _ _ (by omega)
    change max (theta t N) (theta s N) + (max (termLength t) (termLength s)+1) ≤
      (measureCoefficient t + measureCoefficient s+1)*(N+1)^j
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have hsum : stepMeasure t N + stepMeasure s N ≤
        measureCoefficient t*(N+1)^j + measureCoefficient s*(N+1)^j :=
      Nat.add_le_add h₁ h₂
    have hpair : max (theta t N) (theta s N) + (max (termLength t) (termLength s)+1) ≤
        stepMeasure t N + stepMeasure s N + 1 := by
      simpa only [stepMeasure,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        Nat.add_le_add (Nat.add_le_add hT hL) (Nat.le_refl 1)
    exact hpair.trans (Nat.add_le_add hsum hpow)
  | brace t ht =>
    have he : stepMeasure (.brace t) N = N * stepMeasure t N := by
      simp [stepMeasure,theta,termLength,Nat.mul_add]
    rw [he]
    change _ ≤ measureCoefficient t*(N+1)^(braceDepth t+1)
    calc
      _ ≤ (N+1)*(measureCoefficient t*(N+1)^(braceDepth t)) :=
        Nat.mul_le_mul (by omega) ht
      _ = _ := by rw [pow_succ]; ring

#print axioms stepMeasure_braceDegree

end AehligSchwichtenberg2002V2

end

section -- LambdaInputBounds


namespace AehligSchwichtenberg2002V2

/-- Canonical binary inputs use three new leaves per cons and contain no braces. -/
theorem binary_input_measure {Γ : Context} {l : Term} {n : Nat}
    (ht : HasType Γ l Ty.bin) (hac : IsAlmostClosed l) (hn : IsNormal l)
    (hc : listEntryCount l = some n) :
    termLength l = 3*n+1 ∧ ∀ N, theta l N = 0 := by
  induction n using Nat.strong_induction_on generalizing Γ l with
  | h n ih =>
    rcases list_term_first ⟨n,hc⟩ with ⟨τ,rfl⟩ | ⟨τ,d,a,s,rfl,hlist⟩
    · have h0 : n = 0 := by simpa [listEntryCount] using hc.symm
      subst n
      simp [termLength,theta]
    · obtain ⟨k,hk⟩ := hlist
      have hkn : k+1 = n := by simpa [listEntryCount,hk] using hc
      have htau : Ty.bool = τ := Ty.list.inj (type_cons3_eq ht)
      subst τ
      obtain ⟨_,_,_,_,htCda,hs⟩ := inv_application_of_arrow_head ht (fun h => type_cons2_eq h)
      obtain ⟨_,_,_,_,htCd,ha⟩ := inv_application_of_arrow_head htCda (fun h => type_cons1_eq h)
      obtain ⟨_,_,_,_,_,hd⟩ := inv_application_of_arrow_head htCd (fun h => type_const_eq h)
      obtain ⟨x,_,hDx⟩ := (canonical_forms
        (almost_app_right (almost_app_left (almost_app_left hac)))
        (normal_app_right (normal_app_left (normal_app_left hn)))).2.2 hd
      have hBool := (canonical_forms (almost_app_right (almost_app_left hac))
        (normal_app_right (normal_app_left hn))).2.1 ha
      have sub := ih k (by omega) hs (almost_app_right hac) (normal_app_right hn) hk
      constructor
      · rcases hBool with h | h <;> simp only [hDx,h,termLength,sub.1] <;> omega
      · intro N
        rw [theta_app_of_typed hs]
        rcases hBool with h | h <;> simp [hDx,h,theta,sub.2 N]

theorem type_almost_closed_of_tokens {Γ : Context} {t : Term} {τ : Ty}
    (ht : HasType Γ t τ) (hΓ : ∀ v ∈ Γ, v.ty = .diamond) : IsAlmostClosed t := by
  intro v hv
  exact hΓ v (type_free_occ_subset ht v (by simpa [freeVars] using hv))

theorem valid_input_tokens {Γ : Context} {ls : List Term} {ns : List Nat}
    (hs : ValidBinListInputs Γ ls ns) : ∀ v ∈ Γ, v.ty = .diamond := by
  induction hs with
  | nil => simp
  | cons htokens _ _ _ hu _ ih =>
    intro v hv
    rcases (hu.2 v).mp hv with hv | hv
    · exact ih v hv
    · exact htokens v hv

theorem valid_inputs_application_bounds {Γ : Context} {ls : List Term} {ns : List Nat}
    (hs : ValidBinListInputs Γ ls ns) (t : Term) (N : Nat) :
    (freeVarOccurrences (Term.appMany t ls)).length =
        (freeVarOccurrences t).length + sumListLengths ns ∧
    stepMeasure (Term.appMany t ls) N = stepMeasure t N + 3*sumListLengths ns + ls.length := by
  induction hs generalizing t with
  | nil => simp [Term.appMany,sumListLengths]
  | @cons Γacc Γl Γnew l n ls ns htokens hl hn hc hu hs ih =>
    have hac := type_almost_closed_of_tokens hl htokens
    have hf := (binary_list_free_occurrences hl hac hn hc).2
    have hm := binary_input_measure hl hac hn hc
    have hhead : stepMeasure (.app t l) N = stepMeasure t N + (3*n+1) := by
      simp only [stepMeasure,theta_app_of_typed hl,hm.2 N,termLength,hm.1]
      omega
    obtain ⟨hfo,hmeasure⟩ := ih (.app t l)
    simp only [freeVarOccurrences,List.length_append,hf] at hfo
    simp only [Term.appMany,sumListLengths,List.length_cons]
    constructor
    · omega
    · rw [hmeasure,hhead]
      omega

theorem type_appMany_inputs {Γ : Context} {ls : List Term} {ns : List Nat}
    (hs : ValidBinListInputs Γ ls ns) {Δ : Context} {t : Term} {τ : Ty}
    (ht : HasType Δ t (Ty.lolliMany (List.replicate ls.length Ty.bin) τ))
    (hd : DisjointCtx Δ Γ) : HasType (Δ++Γ) (Term.appMany t ls) τ := by
  induction hs generalizing Δ t with
  | nil => simpa [Term.appMany,Ty.lolliMany] using ht
  | @cons Γacc Γl Γnew l n ls ns htokens hl hn hc hu hs ih =>
    have hdl : DisjointCtx Δ Γl := fun v hv vl => hd v hv ((hu.2 v).mpr (.inr vl))
    have hhead : HasType (Δ++Γl) (.app t l)
        (Ty.lolliMany (List.replicate ls.length Ty.bin) τ) :=
      HasType.app ⟨hdl,union_append Δ Γl⟩ ht hl
    have htail : DisjointCtx (Δ++Γl) Γacc := by
      intro v hv ha
      rcases List.mem_append.mp hv with hv | hv
      · exact hd v hv ((hu.2 v).mpr (.inl ha))
      · exact hu.1 v ha hv
    have happ := ih hhead htail
    apply type_in_context_of_free_occurrences happ
    intro v hv
    rcases List.mem_append.mp (type_free_occ_subset happ v hv) with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ ((hu.2 v).mpr (.inr h))
    · exact List.mem_append_right _ ((hu.2 v).mpr (.inl h))

#print axioms type_appMany_inputs
#print axioms valid_inputs_application_bounds

end AehligSchwichtenberg2002V2

end

section -- LambdaNormalize


namespace AehligSchwichtenberg2002V2

private theorem normal_chain_aux (N m : Nat) :
    ∀ {Γ : Context} {t : Term} {τ : Ty}, stepMeasure t N = m →
      HasType Γ t τ → freeVarCard t ≤ N →
      ∃ steps w, RedSteps steps t w ∧ IsNormal w := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Γ t τ hm ht hN
    classical
    by_cases h : IsNormal t
    · exact ⟨0,t,.zero t,h⟩
    · have existStep : ∃ u, RedStep t u := by simpa only [IsNormal,not_not] using h
      obtain ⟨u,hstep⟩ := existStep
      have hlt := strict_step_measure_checked N ht hN hstep
      obtain ⟨steps,w,hrs,hw⟩ :=
        ih _ (hlt.trans_le (le_of_eq hm)) rfl (subject_reduction ht hstep)
          ((freeVarCard_mono (reduction_free_subset hstep)).trans hN)
      exact ⟨steps+1,w,.succ hstep hrs,hw⟩

private theorem root_chain_to_star {steps : Nat} {t w : Term} (h : RedSteps steps t w) :
    RedStar t w := by
  induction h with
  | zero t => exact .refl t
  | succ hhead htail ih => exact .step hhead ih

private theorem dedup_length_bound (ts : List Var) : ts.eraseDups.length ≤ ts.length := by
  induction ts using (measure List.length).wf.induction with
  | h ts ih =>
    cases ts with
    | nil => simp
    | cons v ts =>
      rw [List.eraseDups_cons]
      have hf := List.length_filter_le (fun x : Var => !(x == v)) ts
      have h := ih _ (Nat.lt_succ_of_le hf)
      simp only [List.length_cons] at *
      omega

theorem corollary_4_9_checked {k : Nat} {t : Term}
    (ht : HasType [] t (Ty.lolliMany (List.replicate k Ty.bin) Ty.bin)) :
    ∃ B : Nat → Nat,
      IsPolyBoundedOfDegree B (Nat.max (braceDepth t) 1) ∧
      ∀ (Γ : Context) (ls : List Term) (ns : List Nat),
        ls.length = k →
        ValidBinListInputs Γ ls ns →
        ∃ (steps m : Nat) (w : Term),
          RedSteps steps (Term.appMany t ls) w ∧
          IsNormal w ∧
          listEntryCount w = some m ∧
          m ≤ sumListLengths ns ∧
          steps ≤ B (sumListLengths ns) := by
  let d := Nat.max (braceDepth t) 1
  let B := fun N : Nat => (measureCoefficient t+3)*(N+1)^d+k
  refine ⟨B,⟨measureCoefficient t+3,k,?_⟩,?_⟩
  · intro N
    exact le_rfl
  intro Γ ls ns hLen hs
  let N := sumListLengths ns
  have htK : HasType [] t (Ty.lolliMany (List.replicate ls.length Ty.bin) Ty.bin) := by
    simpa only [hLen] using ht
  have hStart : HasType Γ (Term.appMany t ls) Ty.bin := by
    simpa only [List.nil_append] using type_appMany_inputs hs htK (fun _ hv => by cases hv)
  have hfNo : freeVarOccurrences t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun v hv => List.not_mem_nil (type_free_occ_subset ht v hv)
  obtain ⟨hAppF,hAppMeasure⟩ := valid_inputs_application_bounds hs t N
  have hF : (freeVarOccurrences (Term.appMany t ls)).length = N := by
    simpa only [hfNo,List.length_nil,Nat.zero_add] using hAppF
  have hN : freeVarCard (Term.appMany t ls) ≤ N := by
    simpa only [freeVarCard,freeVars,hF] using dedup_length_bound (freeVarOccurrences (Term.appMany t ls))
  obtain ⟨steps,w,hSteps,hNormal⟩ := normal_chain_aux N _ rfl hStart hN
  have hRed := root_chain_to_star hSteps
  have hTyp := subject_reduction_star hStart hRed
  have hAlmost := type_almost_closed_of_tokens hTyp (valid_input_tokens hs)
  obtain ⟨m,hm⟩ := (canonical_forms hAlmost hNormal).1 .bool hTyp
  obtain ⟨hDupW,hLenW⟩ := binary_list_free_occurrences hTyp hAlmost hNormal hm
  have hOutput : m ≤ N := by
    simpa only [hLenW,hF] using hDupW.length_le_of_subset (reduction_star_free_subset hRed)
  have hStepsBound := chain_bound_of_strict_step_measure strict_step_measure_checked hStart hN hSteps
  have hPower : braceDepth t ≤ d := le_max_left _ _
  have hOne : 1 ≤ d := le_max_right _ _
  have hBase : 1 ≤ N+1 := by omega
  have hCost := (stepMeasure_braceDegree t N).trans
    (Nat.mul_le_mul_left (measureCoefficient t) (Nat.pow_le_pow_right hBase hPower))
  have hLinear : N+1 ≤ (N+1)^d := by
    simpa only [pow_one] using Nat.pow_le_pow_right hBase hOne
  have hInputCost := Nat.mul_le_mul_left 3 hLinear
  refine ⟨steps,m,w,hSteps,hNormal,hm,hOutput,?_⟩
  change steps ≤ (measureCoefficient t+3)*(N+1)^d+k
  rw [Nat.add_mul]
  change stepMeasure (Term.appMany t ls) N = stepMeasure t N + 3*N + ls.length at hAppMeasure
  omega

#print axioms corollary_4_9_checked

end AehligSchwichtenberg2002V2

end

namespace AehligSchwichtenberg2002V2

theorem _root_.solution {k : Nat} {t : Term}
    (ht : HasType [] t (Ty.lolliMany (List.replicate k Ty.bin) Ty.bin)) :
    ∃ B : Nat → Nat,
      IsPolyBoundedOfDegree B (Nat.max (braceDepth t) 1) ∧
      ∀ (Γ : Context) (ls : List Term) (ns : List Nat),
        ls.length = k →
        ValidBinListInputs Γ ls ns →
        ∃ (steps m : Nat) (w : Term),
          RedSteps steps (Term.appMany t ls) w ∧
          IsNormal w ∧
          listEntryCount w = some m ∧
          m ≤ sumListLengths ns ∧
          steps ≤ B (sumListLengths ns) := corollary_4_9_checked ht

end AehligSchwichtenberg2002V2
