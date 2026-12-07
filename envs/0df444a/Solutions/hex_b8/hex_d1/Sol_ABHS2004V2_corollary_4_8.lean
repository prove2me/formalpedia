-- Prove2me | solution 1 for ABHS2004V2.corollary_4_8
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-06T12:30:16.801433+00:00
-- url     : https://prove2.me/submissions/9589d2de-5ee5-48bc-a969-236e38ed1aa1

import Lean
import Definitions.hex_88.hex_09.Def_ABHS2004V2_Realizability

set_option autoImplicit false

namespace ABHS2004V2

namespace Cor222Proof

/-! ## Section 1: Basic free-variable, maxVarId, and Nodup invariants -/

private theorem freeVar_id_le_maxVarId (r : Term) :
    ∀ v ∈ freeVarOccurrences r, v.id ≤ maxVarId r := by
  induction r with
  | var x =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_singleton] at hv
    subst hv; exact Nat.le_refl _
  | const c =>
    intro v hv; simp [freeVarOccurrences] at hv
  | lam x body ih =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_filter] at hv
    exact Nat.le_trans (ih v hv.1) (Nat.le_max_right _ _)
  | app t s iht ihs =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    rcases hv with ht | hs
    · exact Nat.le_trans (iht v ht) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ihs v hs) (Nat.le_max_right _ _)
  | iter t s iht ihs =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    rcases hv with ht | hs
    · exact Nat.le_trans (iht v ht) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ihs v hs) (Nat.le_max_right _ _)

theorem hasType_nodup_fv {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    (freeVarOccurrences r).Nodup := by
  induction ht with
  | var x => simp [freeVarOccurrences]
  | const c => simp [freeVarOccurrences]
  | lam x _ ih =>
    simp only [freeVarOccurrences]
    exact ih.filter _
  | app _ _ hdisj ih1 ih2 =>
    simp only [freeVarOccurrences]
    exact List.nodup_append.mpr ⟨ih1, ih2, fun a ha b hb hab => (hdisj a ha (hab ▸ hb))⟩
  | iter _ _ hclosed ih1 _ =>
    simp only [freeVarOccurrences, IsClosed] at hclosed ⊢
    rw [hclosed, List.append_nil]
    exact ih1

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-! ## Section 2: Empty-diamond set model (`HasType d .diamond → 1 ≤ freeVarCount d`) -/

private def EmptyInhab : Ty → Prop
  | .unit => True
  | .diamond => False
  | .list _ => True
  | .lolli ρ σ => EmptyInhab ρ → EmptyInhab σ
  | .tensor ρ σ => EmptyInhab ρ ∧ EmptyInhab σ
  | .prod ρ σ => EmptyInhab ρ ∧ EmptyInhab σ
  | .sum ρ σ => EmptyInhab ρ ∨ EmptyInhab σ

private theorem evalConst : (c : Const) → EmptyInhab c.ty
  | .eps => trivial
  | .nil _ => trivial
  | .cons _ => fun h => False.elim h
  | .tensorIntro _ _ => fun a b => ⟨a, b⟩
  | .tensorElim _ _ _ => fun p f => f p.1 p.2
  | .prodIntro _ _ _ => fun f g x => ⟨f x, g x⟩
  | .fst _ _ => And.left
  | .snd _ _ => And.right
  | .inl _ _ => Or.inl
  | .inr _ _ => Or.inr
  | .sumElim _ _ _ => fun s fg => s.elim fg.1 fg.2

private theorem evalTerm {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    (∀ v ∈ freeVarOccurrences r, EmptyInhab v.ty) → EmptyInhab ρ := by
  induction ht with
  | var x => intro env; exact env x (by simp [freeVarOccurrences])
  | const c => intro _; exact evalConst c
  | lam x _ ih =>
    intro env a
    apply ih
    intro v hv
    by_cases h : v = x
    · exact h ▸ a
    · exact env v (by simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne]; exact ⟨hv, h⟩)
  | app _ _ _ ihr ihs =>
    intro env
    exact ihr (fun v hv => env v (by simp [freeVarOccurrences, hv]))
              (ihs (fun v hv => env v (by simp [freeVarOccurrences, hv])))
  | iter _ _ _ _ _ =>
    intro _ t
    exact t

theorem hasType_diamond_fv_pos {d : Term} (hd : HasType d .diamond) :
    1 ≤ freeVarCount d := by
  unfold freeVarCount
  cases hfv : freeVarOccurrences d with
  | nil =>
    exact False.elim (evalTerm hd (fun v hv => by rw [hfv] at hv; simp at hv))
  | cons _ _ => simp

private theorem list_entry_count_le_fv {L : Term} {ρ : Ty} {k : Nat}
    (ht : HasType L (.list ρ)) (hc : listEntryCount L = some k) :
    k ≤ freeVarCount L := by
  induction k generalizing L with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    match L with
    | .app (.app (.app (.const (.cons ρ')) d) a) l =>
      simp only [listEntryCount] at hc
      cases hcl : listEntryCount l with
      | none => rw [hcl] at hc; cases hc
      | some m =>
        rw [hcl] at hc
        injection hc with hm
        have hmk : m = k := by omega
        subst hmk
        cases ht with
        | app h1 hl _ =>
          cases h1 with
          | app h2 ha _ =>
            cases h2 with
            | app h3 hd _ =>
              cases h3 with
              | const =>
                have hd_pos : 1 ≤ freeVarCount d := hasType_diamond_fv_pos hd
                have hl_ge : m ≤ freeVarCount l := ih hl hcl
                simp only [freeVarCount, freeVarOccurrences, List.length_append, List.length_nil] at hd_pos hl_ge ⊢
                omega
    | .const c => cases c <;> simp [listEntryCount] at hc
    | .var _ | .lam _ _ | .iter _ _ =>
      simp [listEntryCount] at hc
    | .app (.var _) _ | .app (.const _) _ | .app (.lam _ _) _ | .app (.iter _ _) _ =>
      simp [listEntryCount] at hc
    | .app (.app (.var _) _) _ | .app (.app (.const _) _) _ | .app (.app (.lam _ _) _) _ | .app (.app (.iter _ _) _) _ =>
      simp [listEntryCount] at hc
    | .app (.app (.app (.var _) _) _) _ | .app (.app (.app (.lam _ _) _) _) _ | .app (.app (.app (.app _ _) _) _) _ | .app (.app (.app (.iter _ _) _) _) _ =>
      simp [listEntryCount] at hc
    | .app (.app (.app (.const .eps) _) _) _ | .app (.app (.app (.const (.nil _)) _) _) _
    | .app (.app (.app (.const (.tensorIntro _ _)) _) _) _ | .app (.app (.app (.const (.tensorElim _ _ _)) _) _) _
    | .app (.app (.app (.const (.prodIntro _ _ _)) _) _) _ | .app (.app (.app (.const (.fst _ _)) _) _) _
    | .app (.app (.app (.const (.snd _ _)) _) _) _ | .app (.app (.app (.const (.inl _ _)) _) _) _
    | .app (.app (.app (.const (.inr _ _)) _) _) _ | .app (.app (.app (.const (.sumElim _ _ _)) _) _) _ =>
      simp [listEntryCount] at hc

/-! ## Section 3: Properties of `renameFreeVar` and `substTerm` -/

private theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h

private theorem renameFreeVar_fv (r : Term) (x y : Var) (hfresh : maxVarId r < y.id) :
    freeVarOccurrences (renameFreeVar r x y) =
      (freeVarOccurrences r).map (fun u => if u == x then y else u) := by
  induction r with
  | var v =>
    simp only [renameFreeVar, freeVarOccurrences]
    by_cases hvx : v == x
    · have hvxe : v = x := beq_iff_eq.mp hvx
      simp [hvxe, freeVarOccurrences]
    · have hvxe : v ≠ x := fun h => hvx (beq_iff_eq.mpr h)
      simp [hvx, hvxe, freeVarOccurrences]
  | const c => simp [renameFreeVar, freeVarOccurrences]
  | lam v body ih =>
    have hvy : v ≠ y := by
      intro h; subst h; simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    have hfb : maxVarId body < y.id := by
      simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    simp only [renameFreeVar]
    by_cases hvx : v == x
    · simp only [hvx, ↓reduceIte, freeVarOccurrences]
      have hne : ∀ u ∈ (freeVarOccurrences body).filter (· != v), (if u == x then y else u) = u := by
        intro u hu
        simp only [List.mem_filter, bne_iff_ne] at hu
        have hvxe : v = x := beq_iff_eq.mp hvx
        have hux : (u == x) = false := beq_false_of_ne (hvxe ▸ hu.2)
        simp [hux]
      rw [List.map_congr_left hne]; simp
    · simp only [hvx, Bool.false_eq_true, ↓reduceIte, freeVarOccurrences]
      rw [ih hfb, List.filter_map]
      congr 1
      rw [List.filter_congr]
      intro u _
      by_cases hux : u == x
      · have hvxe : v ≠ x := fun h => hvx (beq_iff_eq.mpr h)
        have huxe : u = x := beq_iff_eq.mp hux
        have hyv : y ≠ v := hvy.symm
        subst huxe
        simp only [Function.comp_apply, beq_self_eq_true, ↓reduceIte, bne]
        rw [beq_false_of_ne hyv, beq_false_of_ne hvxe.symm]
      · have huxe : u ≠ x := fun h => hux (beq_iff_eq.mpr h)
        simp [huxe]
  | app t s iht ihs =>
    have hft : maxVarId t < y.id := by simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    have hfs : maxVarId s < y.id := by simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    simp [renameFreeVar, freeVarOccurrences, iht hft, ihs hfs, List.map_append]
  | iter t s iht ihs =>
    have hft : maxVarId t < y.id := by simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    have hfs : maxVarId s < y.id := by simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    simp [renameFreeVar, freeVarOccurrences, iht hft, ihs hfs, List.map_append]

private theorem renameFreeVar_listEntryCount (r : Term) (x y : Var) :
    listEntryCount (renameFreeVar r x y) = listEntryCount r := by
  induction r with
  | var v =>
    simp only [renameFreeVar]; split <;> simp [listEntryCount]
  | const c => cases c <;> simp [renameFreeVar, listEntryCount]
  | lam v body _ =>
    simp only [renameFreeVar]; split <;> simp [listEntryCount]
  | app t s iht ihs =>
    cases t with
    | var _ => simp only [renameFreeVar]; split <;> simp [listEntryCount]
    | const _ => simp [renameFreeVar, listEntryCount]
    | lam _ _ => simp only [renameFreeVar]; split <;> simp [listEntryCount]
    | iter _ _ => simp [renameFreeVar, listEntryCount]
    | app t1 t2 =>
      cases t1 with
      | var _ => simp only [renameFreeVar]; split <;> simp [listEntryCount]
      | const _ => simp [renameFreeVar, listEntryCount]
      | lam _ _ => simp only [renameFreeVar]; split <;> simp [listEntryCount]
      | iter _ _ => simp [renameFreeVar, listEntryCount]
      | app t11 t12 =>
        cases t11 with
        | var _ => simp only [renameFreeVar]; split <;> simp [listEntryCount]
        | lam _ _ => simp only [renameFreeVar]; split <;> simp [listEntryCount]
        | app _ _ => simp [renameFreeVar, listEntryCount]
        | iter _ _ => simp [renameFreeVar, listEntryCount]
        | const c =>
          cases c with
          | cons ρ =>
            simp only [renameFreeVar, listEntryCount]
            rw [ihs]
          | _ => simp [renameFreeVar, listEntryCount]
  | iter _ _ _ _ => simp [renameFreeVar, listEntryCount]

private theorem renameFreeVar_theta (n : Nat) (r : Term) (x y : Var) :
    theta n (renameFreeVar r x y) = theta n r := by
  induction r with
  | var v => simp only [renameFreeVar]; split <;> rfl
  | const c => rfl
  | lam v body ih =>
    simp only [renameFreeVar]; split
    · rfl
    · simp [theta, ih]
  | app t s iht ihs => simp [renameFreeVar, theta, iht, ihs]
  | iter t s iht ihs =>
    simp only [renameFreeVar, theta, hashBound]
    rw [iht, ihs, renameFreeVar_listEntryCount]

private theorem renameFreeVar_hasType {r : Term} {ρ : Ty} (ht : HasType r ρ) (x y : Var)
    (hty : y.ty = x.ty) (hfresh : maxVarId r < y.id) :
    HasType (renameFreeVar r x y) ρ := by
  induction ht with
  | var v =>
    simp only [renameFreeVar]
    by_cases hvx : v == x
    · have hvxe : v = x := beq_iff_eq.mp hvx
      simp only [hvx, ↓reduceIte]
      rw [hvxe, ← hty]
      exact HasType.var y
    · simp only [hvx, Bool.false_eq_true, ↓reduceIte]
      exact HasType.var v
  | const c => exact HasType.const c
  | lam v hbody ih =>
    simp only [renameFreeVar]
    by_cases hvx : v == x
    · simp only [hvx, ↓reduceIte]
      exact HasType.lam v hbody
    · simp only [hvx, Bool.false_eq_true, ↓reduceIte]
      exact HasType.lam v (ih (by simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega))
  | @app t s _ _ hr hs hdisj ihr ihs =>
    have hfr : maxVarId t < y.id := by simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    have hfs : maxVarId s < y.id := by simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    refine HasType.app (ihr hfr) (ihs hfs) ?_
    intro u hur hus
    rw [renameFreeVar_fv t x y hfr, List.mem_map] at hur
    rw [renameFreeVar_fv s x y hfs, List.mem_map] at hus
    obtain ⟨a, ha, rfl⟩ := hur
    obtain ⟨b, hb, hba⟩ := hus
    by_cases hax : a == x
    · have haxe : a = x := beq_iff_eq.mp hax
      by_cases hbx : b == x
      · have hbxe : b = x := beq_iff_eq.mp hbx
        exact hdisj x (haxe ▸ ha) (hbxe ▸ hb)
      · simp only [hax, ↓reduceIte, hbx, Bool.false_eq_true] at hba
        have hb_le := freeVar_id_le_maxVarId s b hb
        rw [hba] at hb_le; omega
    · by_cases hbx : b == x
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, hbx] at hba
        have ha_le := freeVar_id_le_maxVarId t a ha
        rw [← hba] at ha_le; omega
      · simp only [hax, Bool.false_eq_true, ↓reduceIte, hbx] at hba
        exact hdisj a ha (hba ▸ hb)
  | @iter t s _ _ hr hs hclosed ihr ihs =>
    have hfr : maxVarId t < y.id := by simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    have hfs : maxVarId s < y.id := by simp only [maxVarId, Nat.max_def] at hfresh; split at hfresh <;> omega
    refine HasType.iter (ihr hfr) (ihs hfs) ?_
    unfold IsClosed at hclosed ⊢
    rw [renameFreeVar_fv s x y hfs, hclosed]; rfl

private theorem listEntryCount_substTerm (r : Term) (x : Var) (s : Term) (k : Nat)
    (hc : listEntryCount r = some k) :
    listEntryCount (substTerm r x s) = some k := by
  induction k generalizing r with
  | zero =>
    match r with
    | .const (.nil ρ) => simp [substTerm, listEntryCount]
    | .var _ | .const .eps | .const (.cons _) | .const (.tensorIntro _ _) | .const (.tensorElim _ _ _)
    | .const (.prodIntro _ _ _) | .const (.fst _ _) | .const (.snd _ _) | .const (.inl _ _)
    | .const (.inr _ _) | .const (.sumElim _ _ _) | .lam _ _ | .iter _ _ =>
      simp [listEntryCount] at hc
    | .app t u =>
      cases t with
      | app t1 t2 =>
        cases t1 with
        | app t11 t12 =>
          cases t11 with
          | const c =>
            cases c with
            | cons ρ =>
              simp only [listEntryCount] at hc
              cases hcl : listEntryCount u <;> simp [hcl] at hc
            | _ => simp [listEntryCount] at hc
          | _ => simp [listEntryCount] at hc
        | _ => simp [listEntryCount] at hc
      | _ => simp [listEntryCount] at hc
  | succ k ih =>
    match r with
    | .app (.app (.app (.const (.cons ρ)) d) a) l =>
      simp only [listEntryCount] at hc
      cases hcl : listEntryCount l with
      | none => rw [hcl] at hc; cases hc
      | some m =>
        rw [hcl] at hc
        injection hc with hm
        have hmk : m = k := by omega
        subst hmk
        simp only [substTerm, listEntryCount]
        rw [ih l hcl]
    | .const c => cases c <;> simp [listEntryCount] at hc
    | .var _ | .lam _ _ | .iter _ _ => simp [listEntryCount] at hc
    | .app (.var _) _ | .app (.const _) _ | .app (.lam _ _) _ | .app (.iter _ _) _ => simp [listEntryCount] at hc
    | .app (.app (.var _) _) _ | .app (.app (.const _) _) _ | .app (.app (.lam _ _) _) _ | .app (.app (.iter _ _) _) _ => simp [listEntryCount] at hc
    | .app (.app (.app (.var _) _) _) _ | .app (.app (.app (.lam _ _) _) _) _ | .app (.app (.app (.app _ _) _) _) _ | .app (.app (.app (.iter _ _) _) _) _ => simp [listEntryCount] at hc
    | .app (.app (.app (.const .eps) _) _) _ | .app (.app (.app (.const (.nil _)) _) _) _
    | .app (.app (.app (.const (.tensorIntro _ _)) _) _) _ | .app (.app (.app (.const (.tensorElim _ _ _)) _) _) _
    | .app (.app (.app (.const (.prodIntro _ _ _)) _) _) _ | .app (.app (.app (.const (.fst _ _)) _) _) _
    | .app (.app (.app (.const (.snd _ _)) _) _) _ | .app (.app (.app (.const (.inl _ _)) _) _) _
    | .app (.app (.app (.const (.inr _ _)) _) _) _ | .app (.app (.app (.const (.sumElim _ _ _)) _) _) _ =>
      simp [listEntryCount] at hc

private theorem hashBound_substTerm_le (n : Nat) (r : Term) (x : Var) (s : Term) :
    hashBound n (substTerm r x s) ≤ hashBound n r := by
  unfold hashBound
  cases hc : listEntryCount r with
  | none =>
    cases listEntryCount (substTerm r x s) with
    | none => exact Nat.le_refl _
    | some m => by_cases hm : m ≤ n <;> simp [hm]
  | some k =>
    rw [listEntryCount_substTerm r x s k hc]

private theorem substTerm_fv_subset (r : Term) (x : Var) (s : Term) :
    ∀ u ∈ freeVarOccurrences (substTerm r x s),
      (u ∈ freeVarOccurrences r ∧ u ≠ x) ∨ (x ∈ freeVarOccurrences r ∧ u ∈ freeVarOccurrences s) := by
  generalize hsz : rawSize r = sz
  induction sz using nat_strong_ind generalizing r with
  | h sz ih =>
    match r with
    | .var v =>
      intro u hu
      simp only [substTerm] at hu
      by_cases hvx : v == x
      · have hvxe : v = x := beq_iff_eq.mp hvx
        simp only [hvx, ↓reduceIte] at hu
        right; exact ⟨by simp [freeVarOccurrences, hvxe], hu⟩
      · simp only [hvx, Bool.false_eq_true, ↓reduceIte, freeVarOccurrences, List.mem_singleton] at hu
        subst hu
        left; exact ⟨by simp [freeVarOccurrences], fun h => hvx (beq_iff_eq.mpr h)⟩
    | .const c =>
      intro u hu; simp [substTerm, freeVarOccurrences] at hu
    | .lam v body =>
      intro u hu
      simp only [substTerm] at hu
      by_cases hvx : v == x
      · simp only [hvx, ↓reduceIte, freeVarOccurrences, List.mem_filter, bne_iff_ne] at hu
        have hvxe : v = x := beq_iff_eq.mp hvx
        left; exact ⟨by simp [freeVarOccurrences, hu.1, hu.2], hvxe ▸ hu.2⟩
      · simp only [hvx, Bool.false_eq_true, ↓reduceIte] at hu
        by_cases hvs : v ∈ freeVarOccurrences s
        · simp only [hvs, ↓reduceIte, freeVarOccurrences, List.mem_filter, bne_iff_ne] at hu
          let freshId := Nat.max (maxVarId body) (Nat.max (maxVarId s) x.id) + 1
          let v' : Var := ⟨freshId, v.ty⟩
          have hsz' : rawSize (renameFreeVar body v v') < sz := by
            rw [renameFreeVar_rawSize, ← hsz]; simp [rawSize]
          have hrec := ih _ hsz' (renameFreeVar body v v') rfl u hu.1
          have hfb : maxVarId body < v'.id := by
            dsimp [v', freshId]; simp only [Nat.max_def]; split <;> split <;> omega
          rw [renameFreeVar_fv body v v' hfb] at hrec
          have hvxe : v ≠ x := fun h => hvx (beq_iff_eq.mpr h)
          rcases hrec with ⟨hmem, hux⟩ | ⟨hxmem, hus⟩
          · rw [List.mem_map] at hmem
            obtain ⟨a, ha, rfl⟩ := hmem
            by_cases hav : a == v
            · simp only [hav, ↓reduceIte] at hu
              exact (hu.2 rfl).elim
            · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hu hux ⊢
              have hav_ne : a ≠ v := fun h => hav (beq_iff_eq.mpr h)
              left
              exact ⟨by simp [freeVarOccurrences, ha, hav_ne], hux⟩
          · rw [List.mem_map] at hxmem
            obtain ⟨a, ha, hax⟩ := hxmem
            by_cases hav : a == v
            · simp only [hav, ↓reduceIte] at hax
              have : v'.id = x.id := congrArg Var.id hax
              dsimp [v', freshId] at this; simp only [Nat.max_def] at this; split at this <;> split at this <;> omega
            · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hax
              subst hax
              right
              exact ⟨by simp [freeVarOccurrences, ha, hvxe.symm], hus⟩
        · simp only [hvs, ↓reduceIte, freeVarOccurrences, List.mem_filter, bne_iff_ne] at hu
          have hsz' : rawSize body < sz := by rw [← hsz]; simp [rawSize]
          rcases ih _ hsz' body rfl u hu.1 with ⟨hm, hux⟩ | ⟨hxm, hus⟩
          · left; exact ⟨by simp [freeVarOccurrences, hm, hu.2], hux⟩
          · right
            have hvxe : v ≠ x := fun h => hvx (beq_iff_eq.mpr h)
            exact ⟨by simp [freeVarOccurrences, hxm, hvxe.symm], hus⟩
    | .app t w =>
      intro u hu
      simp only [substTerm, freeVarOccurrences, List.mem_append] at hu
      have hszt : rawSize t < sz := by rw [← hsz]; simp [rawSize]; omega
      have hszw : rawSize w < sz := by rw [← hsz]; simp [rawSize]; omega
      rcases hu with ht | hw
      · rcases ih _ hszt t rfl u ht with ⟨hm, hux⟩ | ⟨hxm, hus⟩
        · left; exact ⟨by simp [freeVarOccurrences, hm], hux⟩
        · right; exact ⟨by simp [freeVarOccurrences, hxm], hus⟩
      · rcases ih _ hszw w rfl u hw with ⟨hm, hux⟩ | ⟨hxm, hus⟩
        · left; exact ⟨by simp [freeVarOccurrences, hm], hux⟩
        · right; exact ⟨by simp [freeVarOccurrences, hxm], hus⟩
    | .iter t w =>
      intro u hu
      simp only [substTerm, freeVarOccurrences, List.mem_append] at hu
      have hszt : rawSize t < sz := by rw [← hsz]; simp [rawSize]; omega
      have hszw : rawSize w < sz := by rw [← hsz]; simp [rawSize]; omega
      rcases hu with ht | hw
      · rcases ih _ hszt t rfl u ht with ⟨hm, hux⟩ | ⟨hxm, hus⟩
        · left; exact ⟨by simp [freeVarOccurrences, hm], hux⟩
        · right; exact ⟨by simp [freeVarOccurrences, hxm], hus⟩
      · rcases ih _ hszw w rfl u hw with ⟨hm, hux⟩ | ⟨hxm, hus⟩
        · left; exact ⟨by simp [freeVarOccurrences, hm], hux⟩
        · right; exact ⟨by simp [freeVarOccurrences, hxm], hus⟩

private theorem substTerm_hasType {r : Term} {ρ : Ty} (ht : HasType r ρ) (x : Var) {s : Term}
    (hs : HasType s x.ty) (hdisj : DisjointFV (.lam x r) s) :
    HasType (substTerm r x s) ρ := by
  generalize hsz : rawSize r = sz
  induction sz using nat_strong_ind generalizing r ρ with
  | h sz ih =>
    cases ht with
    | var v =>
      simp only [substTerm]
      by_cases hvx : v == x
      · have hvxe : v = x := beq_iff_eq.mp hvx
        simp only [hvx, ↓reduceIte]
        exact hvxe ▸ hs
      · simp only [hvx, Bool.false_eq_true, ↓reduceIte]
        exact HasType.var v
    | const c => simp only [substTerm]; exact HasType.const c
    | @lam v body σ hbody =>
      simp only [substTerm]
      by_cases hvx : v == x
      · simp only [hvx, ↓reduceIte]
        exact HasType.lam v hbody
      · simp only [hvx, Bool.false_eq_true, ↓reduceIte]
        have hvxe : v ≠ x := fun h => hvx (beq_iff_eq.mpr h)
        by_cases hvs : v ∈ freeVarOccurrences s
        · simp only [hvs, ↓reduceIte]
          let freshId := Nat.max (maxVarId body) (Nat.max (maxVarId s) x.id) + 1
          let v' : Var := ⟨freshId, v.ty⟩
          have hfb : maxVarId body < v'.id := by
            dsimp [v', freshId]; simp only [Nat.max_def]; split <;> split <;> omega
          have hbody' : HasType (renameFreeVar body v v') σ := renameFreeVar_hasType hbody v v' rfl hfb
          have hdisj' : DisjointFV (.lam x (renameFreeVar body v v')) s := by
            intro u hu hus
            simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne] at hu
            rw [renameFreeVar_fv body v v' hfb, List.mem_map] at hu
            obtain ⟨⟨a, ha, rfl⟩, hux⟩ := hu
            by_cases hav : a == v
            · simp only [hav, ↓reduceIte] at hus
              have hle := freeVar_id_le_maxVarId s v' hus
              dsimp [v', freshId] at hle; simp only [Nat.max_def] at hle; split at hle <;> split at hle <;> omega
            · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hus hux
              apply hdisj a _ hus
              simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne]
              exact ⟨⟨ha, fun h => hav (beq_iff_eq.mpr h)⟩, hux⟩
          have hsz' : rawSize (renameFreeVar body v v') < sz := by
            rw [renameFreeVar_rawSize, ← hsz]; simp [rawSize]
          exact HasType.lam v' (ih _ hsz' hbody' hdisj' rfl)
        · simp only [hvs, ↓reduceIte]
          have hdisj' : DisjointFV (.lam x body) s := by
            intro u hu hus
            simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne] at hu
            by_cases huv : u = v
            · exact hvs (huv ▸ hus)
            · apply hdisj u _ hus
              simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne]
              exact ⟨⟨hu.1, huv⟩, hu.2⟩
          have hsz' : rawSize body < sz := by rw [← hsz]; simp [rawSize]
          exact HasType.lam v (ih _ hsz' hbody hdisj' rfl)
    | @app t w τ σ ht_t ht_w htw =>
      simp only [substTerm]
      have hdt : DisjointFV (.lam x t) s := by
        intro u hu hus
        simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne] at hu
        exact hdisj u (by simp [freeVarOccurrences, hu.1, hu.2]) hus
      have hdw : DisjointFV (.lam x w) s := by
        intro u hu hus
        simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne] at hu
        exact hdisj u (by simp [freeVarOccurrences, hu.1, hu.2]) hus
      have hszt : rawSize t < sz := by rw [← hsz]; simp [rawSize]; omega
      have hszw : rawSize w < sz := by rw [← hsz]; simp [rawSize]; omega
      refine HasType.app (ih _ hszt ht_t hdt rfl) (ih _ hszw ht_w hdw rfl) ?_
      intro u hut huw
      rcases substTerm_fv_subset t x s u hut with ⟨h1, hux⟩ | ⟨hxt, hus⟩
      · rcases substTerm_fv_subset w x s u huw with ⟨h2, _⟩ | ⟨_, hus⟩
        · exact htw u h1 h2
        · exact hdt u (by simp [freeVarOccurrences, h1, hux]) hus
      · rcases substTerm_fv_subset w x s u huw with ⟨h2, hux⟩ | ⟨hxw, _⟩
        · exact hdw u (by simp [freeVarOccurrences, h2, hux]) hus
        · exact htw x hxt hxw
    | @iter t w τ σ ht_t ht_w hclosed =>
      simp only [substTerm]
      have hdt : DisjointFV (.lam x t) s := by
        intro u hu hus
        simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne] at hu
        exact hdisj u (by simp [freeVarOccurrences, hu.1, hu.2]) hus
      have hclosed_eq : freeVarOccurrences w = [] := hclosed
      have hdw : DisjointFV (.lam x w) s := by
        intro u hu _
        simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne, hclosed_eq] at hu
        simp at hu
      have hszt : rawSize t < sz := by rw [← hsz]; simp [rawSize]; omega
      have hszw : rawSize w < sz := by rw [← hsz]; simp [rawSize]; omega
      refine HasType.iter (ih _ hszt ht_t hdt rfl) (ih _ hszw ht_w hdw rfl) ?_
      unfold IsClosed at hclosed ⊢
      cases hfv : freeVarOccurrences (substTerm w x s) with
      | nil => rfl
      | cons u _ =>
        have hu : u ∈ freeVarOccurrences (substTerm w x s) := by rw [hfv]; simp
        rcases substTerm_fv_subset w x s u hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hclosed] at h1 <;> simp at h1

private theorem theta_substTerm_le (n : Nat) {r : Term} {ρ : Ty} (ht : HasType r ρ) (x : Var) (s : Term) :
    theta n (substTerm r x s) ≤ theta n r + (if x ∈ freeVarOccurrences r then theta n s else 0) := by
  generalize hsz : rawSize r = sz
  induction sz using nat_strong_ind generalizing r ρ with
  | h sz ih =>
    cases ht with
    | var v =>
      simp only [substTerm, freeVarOccurrences, List.mem_singleton]
      by_cases hvx : v == x
      · have hvxe : v = x := beq_iff_eq.mp hvx
        simp [hvxe, theta]
      · have hvxe : x ≠ v := fun h => hvx (beq_iff_eq.mpr h.symm)
        simp [hvx, hvxe, theta]
    | const c => simp [substTerm, freeVarOccurrences, theta]
    | @lam v body σ hbody =>
      simp only [substTerm]
      by_cases hvx : v == x
      · simp only [hvx, ↓reduceIte]; omega
      · simp only [hvx, Bool.false_eq_true, ↓reduceIte]
        have hvxe : v ≠ x := fun h => hvx (beq_iff_eq.mpr h)
        by_cases hvs : v ∈ freeVarOccurrences s
        · simp only [hvs, ↓reduceIte, theta]
          let freshId := Nat.max (maxVarId body) (Nat.max (maxVarId s) x.id) + 1
          let v' : Var := ⟨freshId, v.ty⟩
          have hfb : maxVarId body < v'.id := by
            dsimp [v', freshId]; simp only [Nat.max_def]; split <;> split <;> omega
          have hbody' : HasType (renameFreeVar body v v') σ := renameFreeVar_hasType hbody v v' rfl hfb
          have hsz' : rawSize (renameFreeVar body v v') < sz := by
            rw [renameFreeVar_rawSize, ← hsz]; simp [rawSize]
          have hrec := ih _ hsz' hbody' rfl
          rw [renameFreeVar_theta] at hrec
          have hmem : x ∈ freeVarOccurrences (renameFreeVar body v v') ↔ x ∈ freeVarOccurrences (.lam v body) := by
            rw [renameFreeVar_fv body v v' hfb, List.mem_map]
            simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne]
            constructor
            · rintro ⟨a, ha, hax⟩
              by_cases hav : a == v
              · simp only [hav, ↓reduceIte] at hax
                have : v'.id = x.id := congrArg Var.id hax
                dsimp [v', freshId] at this; simp only [Nat.max_def] at this; split at this <;> split at this <;> omega
              · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hax
                subst hax; exact ⟨ha, hvxe.symm⟩
            · rintro ⟨hx, _⟩
              exact ⟨x, hx, by simp [beq_false_of_ne hvxe.symm]⟩
          simp only [hmem] at hrec
          dsimp only [v', freshId] at hrec
          omega
        · simp only [hvs, ↓reduceIte, theta]
          have hsz' : rawSize body < sz := by rw [← hsz]; simp [rawSize]
          have hrec := ih _ hsz' hbody rfl
          have hmem : x ∈ freeVarOccurrences (.lam v body) ↔ x ∈ freeVarOccurrences body := by
            simp [freeVarOccurrences, hvxe.symm]
          simp only [hmem]
          omega
    | @app t w τ σ ht_t ht_w htw =>
      simp only [substTerm, theta]
      have hszt : rawSize t < sz := by rw [← hsz]; simp [rawSize]; omega
      have hszw : rawSize w < sz := by rw [← hsz]; simp [rawSize]; omega
      have h1 := ih _ hszt ht_t rfl
      have h2 := ih _ hszw ht_w rfl
      by_cases hxt : x ∈ freeVarOccurrences t
      · have hxw : x ∉ freeVarOccurrences w := htw x hxt
        simp only [hxt, hxw, ↓reduceIte, freeVarOccurrences, List.mem_append, true_or] at h1 h2 ⊢
        omega
      · by_cases hxw : x ∈ freeVarOccurrences w
        · simp only [hxt, hxw, ↓reduceIte, freeVarOccurrences, List.mem_append, or_true] at h1 h2 ⊢
          omega
        · simp only [hxt, hxw, ↓reduceIte, freeVarOccurrences, List.mem_append, or_self] at h1 h2 ⊢
          omega
    | @iter t w τ σ ht_t ht_w hclosed =>
      simp only [substTerm, theta]
      have hszt : rawSize t < sz := by rw [← hsz]; simp [rawSize]; omega
      have hszw : rawSize w < sz := by rw [← hsz]; simp [rawSize]; omega
      have h1 := ih _ hszt ht_t rfl
      have h2 := ih _ hszw ht_w rfl
      have hclosed_eq : freeVarOccurrences w = [] := hclosed
      have hxw : x ∉ freeVarOccurrences w := by rw [hclosed_eq]; simp
      simp only [hxw, ↓reduceIte, Nat.add_zero] at h2
      have hhb : hashBound n (substTerm t x s) ≤ hashBound n t := hashBound_substTerm_le n t x s
      have hmul : (hashBound n (substTerm t x s) + 1) * theta n (substTerm w x s) ≤
          (hashBound n t + 1) * theta n w := Nat.mul_le_mul (Nat.add_le_add_right hhb 1) h2
      have hmem : x ∈ freeVarOccurrences (.iter t w) ↔ x ∈ freeVarOccurrences t := by
        simp [freeVarOccurrences, hclosed_eq]
      simp only [hmem]
      omega

/-! ## Section 4: Preservation of typing, free variables, and list spine under `RedStep` -/

private theorem convStep_preserves {r r' : Term} {ρ : Ty} (ht : HasType r ρ) (hc : ConvStep r r') :
    HasType r' ρ ∧ ∀ v ∈ freeVarOccurrences r', v ∈ freeVarOccurrences r := by
  cases hc with
  | beta x body s =>
    cases ht with
    | app hlam hs hdisj =>
      cases hlam with
      | lam _ hbody =>
        refine ⟨substTerm_hasType hbody x hs hdisj, fun v hv => ?_⟩
        simp only [freeVarOccurrences, List.mem_append, List.mem_filter, bne_iff_ne]
        rcases substTerm_fv_subset body x s v hv with ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h2
  | tensorBeta ρ1 σ1 τ1 a b t =>
    cases ht with
    | app h1 ht_t hd1 =>
      cases h1 with
      | app h2 hab hd2 =>
        cases h2 with
        | const =>
          cases hab with
          | app h3 hb hd3 =>
            cases h3 with
            | app h4 ha hd4 =>
              cases h4 with
              | const =>
                have hta : DisjointFV t a := fun v hvt hva =>
                  hd1 v (by simp [freeVarOccurrences, hva]) hvt
                have htab : DisjointFV (.app t a) b := by
                  intro v hv hvb
                  simp only [freeVarOccurrences, List.mem_append] at hv
                  rcases hv with hvt | hva
                  · exact hd1 v (by simp [freeVarOccurrences, hvb]) hvt
                  · exact hd3 v (by simp [freeVarOccurrences, hva]) hvb
                refine ⟨HasType.app (HasType.app ht_t ha hta) hb htab, fun v hv => ?_⟩
                simp only [freeVarOccurrences, List.mem_append, List.nil_append] at hv ⊢
                rcases hv with (h | h) | h <;> simp [h]
  | fstBeta ρ1 σ1 τ1 a b t =>
    cases ht with
    | app h1 hp hd1 =>
      cases h1 with
      | const =>
        cases hp with
        | app h2 ht_t hd2 =>
          cases h2 with
          | app h3 hb hd3 =>
            cases h3 with
            | app h4 ha hd4 =>
              cases h4 with
              | const =>
                have hat : DisjointFV a t := fun v hva hvt =>
                  hd2 v (by simp [freeVarOccurrences, hva]) hvt
                refine ⟨HasType.app ha ht_t hat, fun v hv => ?_⟩
                simp only [freeVarOccurrences, List.mem_append, List.nil_append] at hv ⊢
                rcases hv with h | h <;> simp [h]
  | sndBeta ρ1 σ1 τ1 a b t =>
    cases ht with
    | app h1 hp hd1 =>
      cases h1 with
      | const =>
        cases hp with
        | app h2 ht_t hd2 =>
          cases h2 with
          | app h3 hb hd3 =>
            cases h3 with
            | app h4 ha hd4 =>
              cases h4 with
              | const =>
                have hbt : DisjointFV b t := fun v hvb hvt =>
                  hd2 v (by simp [freeVarOccurrences, hvb]) hvt
                refine ⟨HasType.app hb ht_t hbt, fun v hv => ?_⟩
                simp only [freeVarOccurrences, List.mem_append, List.nil_append] at hv ⊢
                rcases hv with h | h <;> simp [h]
  | inlBeta ρ1 σ1 τ1 a s =>
    cases ht with
    | app h1 hs hd1 =>
      cases h1 with
      | app h2 ha' hd2 =>
        cases h2 with
        | const =>
          cases ha' with
          | app h3 ha hd3 =>
            cases h3 with
            | const =>
              have hfs : DisjointFV (.const (.fst (.lolli ρ1 ρ) (.lolli σ1 ρ))) s := by
                intro v hv; simp [freeVarOccurrences] at hv
              have hfsa : DisjointFV (.app (.const (.fst (.lolli ρ1 ρ) (.lolli σ1 ρ))) s) a := by
                intro v hv hva
                simp only [freeVarOccurrences, List.nil_append] at hv
                exact hd1 v (by simp [freeVarOccurrences, hva]) hv
              refine ⟨HasType.app (HasType.app (HasType.const _) hs hfs) ha hfsa, fun v hv => ?_⟩
              simp only [freeVarOccurrences, List.mem_append, List.nil_append] at hv ⊢
              rcases hv with h | h <;> simp [h]
  | inrBeta ρ1 σ1 τ1 a s =>
    cases ht with
    | app h1 hs hd1 =>
      cases h1 with
      | app h2 ha' hd2 =>
        cases h2 with
        | const =>
          cases ha' with
          | app h3 ha hd3 =>
            cases h3 with
            | const =>
              have hss : DisjointFV (.const (.snd (.lolli ρ1 ρ) (.lolli σ1 ρ))) s := by
                intro v hv; simp [freeVarOccurrences] at hv
              have hssa : DisjointFV (.app (.const (.snd (.lolli ρ1 ρ) (.lolli σ1 ρ))) s) a := by
                intro v hv hva
                simp only [freeVarOccurrences, List.nil_append] at hv
                exact hd1 v (by simp [freeVarOccurrences, hva]) hv
              refine ⟨HasType.app (HasType.app (HasType.const _) hs hss) ha hssa, fun v hv => ?_⟩
              simp only [freeVarOccurrences, List.mem_append, List.nil_append] at hv ⊢
              rcases hv with h | h <;> simp [h]
  | iterNil ρ1 s t =>
    cases ht with
    | app hit ht_t _ =>
      cases hit with
      | iter hnil _ _ =>
        cases hnil with
        | const =>
          refine ⟨ht_t, fun v hv => ?_⟩
          simp [freeVarOccurrences, hv]
  | iterCons ρ1 d a l s t _ =>
    cases ht with
    | app hit ht_t hd_it =>
      cases hit with
      | iter hcons hs hclosed =>
        have hclosed_eq : freeVarOccurrences s = [] := hclosed
        cases hcons with
        | app h1 hl hd_l =>
          cases h1 with
          | app h2 ha hd_a =>
            cases h2 with
            | app h3 hd hd_d =>
              cases h3 with
              | const =>
                have hsd : DisjointFV s d := fun v hv => by rw [hclosed_eq] at hv; simp at hv
                have hsda : DisjointFV (.app s d) a := by
                  intro v hv hva
                  simp only [freeVarOccurrences, hclosed_eq, List.nil_append] at hv
                  exact hd_a v (by simp [freeVarOccurrences, hv]) hva
                have hlt : DisjointFV (.iter l s) t := by
                  intro v hv hvt
                  simp only [freeVarOccurrences, hclosed_eq, List.append_nil] at hv
                  exact hd_it v (by simp [freeVarOccurrences, hv]) hvt
                have hiter : HasType (.app (.iter l s) t) ρ :=
                  HasType.app (HasType.iter hl hs hclosed) ht_t hlt
                have hsdal : DisjointFV (.app (.app s d) a) (.app (.iter l s) t) := by
                  intro v hv1 hv2
                  simp only [freeVarOccurrences, hclosed_eq, List.nil_append, List.append_nil, List.mem_append] at hv1 hv2
                  rcases hv1 with hvd | hva
                  · rcases hv2 with hvl | hvt
                    · exact hd_l v (by simp [freeVarOccurrences, hvd]) hvl
                    · exact hd_it v (by simp [freeVarOccurrences, hvd]) hvt
                  · rcases hv2 with hvl | hvt
                    · exact hd_l v (by simp [freeVarOccurrences, hva]) hvl
                    · exact hd_it v (by simp [freeVarOccurrences, hva]) hvt
                refine ⟨HasType.app (HasType.app (HasType.app hs hd hsd) ha hsda) hiter hsdal, fun v hv => ?_⟩
                simp only [freeVarOccurrences, hclosed_eq, List.nil_append, List.append_nil, List.mem_append] at hv ⊢
                rcases hv with (h | h) | (h | h) <;> simp [h]

private theorem redStep_preserves {r r' : Term} {ρ : Ty} (ht : HasType r ρ) (hred : RedStep r r') :
    HasType r' ρ ∧ ∀ v ∈ freeVarOccurrences r', v ∈ freeVarOccurrences r := by
  induction hred generalizing ρ with
  | conv hc => exact convStep_preserves ht hc
  | appLeft s _ ih =>
    cases ht with
    | app hr hs hdisj =>
      obtain ⟨hr', hfv⟩ := ih hr
      refine ⟨HasType.app hr' hs (fun v hv => hdisj v (hfv v hv)), fun v hv => ?_⟩
      simp only [freeVarOccurrences, List.mem_append] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl (hfv v h1)
      · exact Or.inr h2
  | appRight r _ ih =>
    cases ht with
    | app hr hs hdisj =>
      obtain ⟨hs', hfv⟩ := ih hs
      refine ⟨HasType.app hr hs' (fun v hvr hvs => hdisj v hvr (hfv v hvs)), fun v hv => ?_⟩
      simp only [freeVarOccurrences, List.mem_append] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (hfv v h2)
  | iterLeft s _ ih =>
    cases ht with
    | iter hr hs hclosed =>
      obtain ⟨hr', hfv⟩ := ih hr
      refine ⟨HasType.iter hr' hs hclosed, fun v hv => ?_⟩
      simp only [freeVarOccurrences, List.mem_append] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl (hfv v h1)
      · exact Or.inr h2
  | @iterRight r s s' _ ih =>
    cases ht with
    | iter hr hs hclosed =>
      obtain ⟨hs', hfv⟩ := ih hs
      have hcl' : IsClosed s' := by
        unfold IsClosed at hclosed ⊢
        cases h : freeVarOccurrences s' with
        | nil => rfl
        | cons u _ =>
          have hu := hfv u (by rw [h]; simp)
          rw [hclosed] at hu; simp at hu
      refine ⟨HasType.iter hr hs' hcl', fun v hv => ?_⟩
      simp only [freeVarOccurrences, List.mem_append] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (hfv v h2)

private theorem redStep_listEntryCount {r r' : Term} {k : Nat}
    (hc : listEntryCount r = some k) (hred : RedStep r r') :
    listEntryCount r' = some k := by
  induction k generalizing r r' with
  | zero =>
    match r with
    | .const (.nil ρ) =>
      cases hred with
      | conv h => cases h
    | .var _ | .const .eps | .const (.cons _) | .const (.tensorIntro _ _) | .const (.tensorElim _ _ _)
    | .const (.prodIntro _ _ _) | .const (.fst _ _) | .const (.snd _ _) | .const (.inl _ _)
    | .const (.inr _ _) | .const (.sumElim _ _ _) | .lam _ _ | .iter _ _ =>
      simp [listEntryCount] at hc
    | .app t u =>
      cases t with
      | app t1 t2 =>
        cases t1 with
        | app t11 t12 =>
          cases t11 with
          | const c =>
            cases c with
            | cons ρ =>
              simp only [listEntryCount] at hc
              cases hcl : listEntryCount u <;> simp [hcl] at hc
            | _ => simp [listEntryCount] at hc
          | _ => simp [listEntryCount] at hc
        | _ => simp [listEntryCount] at hc
      | _ => simp [listEntryCount] at hc
  | succ k ih =>
    match r with
    | .app (.app (.app (.const (.cons ρ)) d) a) l =>
      simp only [listEntryCount] at hc
      cases hcl : listEntryCount l with
      | none => rw [hcl] at hc; cases hc
      | some m =>
        rw [hcl] at hc
        injection hc with hm
        have hmk : m = k := by omega
        subst hmk
        cases hred with
        | conv h => cases h
        | appRight _ hl =>
          simp only [listEntryCount]
          rw [ih hcl hl]
        | appLeft _ hred1 =>
          cases hred1 with
          | conv h => cases h
          | appRight _ ha => simp [listEntryCount, hcl]
          | appLeft _ hred2 =>
            cases hred2 with
            | conv h => cases h
            | appRight _ hd => simp [listEntryCount, hcl]
            | appLeft _ hred3 =>
              cases hred3 with
              | conv h => cases h
    | .const c => cases c <;> simp [listEntryCount] at hc
    | .var _ | .lam _ _ | .iter _ _ => simp [listEntryCount] at hc
    | .app (.var _) _ | .app (.const _) _ | .app (.lam _ _) _ | .app (.iter _ _) _ => simp [listEntryCount] at hc
    | .app (.app (.var _) _) _ | .app (.app (.const _) _) _ | .app (.app (.lam _ _) _) _ | .app (.app (.iter _ _) _) _ => simp [listEntryCount] at hc
    | .app (.app (.app (.var _) _) _) _ | .app (.app (.app (.lam _ _) _) _) _ | .app (.app (.app (.app _ _) _) _) _ | .app (.app (.app (.iter _ _) _) _) _ => simp [listEntryCount] at hc
    | .app (.app (.app (.const .eps) _) _) _ | .app (.app (.app (.const (.nil _)) _) _) _
    | .app (.app (.app (.const (.tensorIntro _ _)) _) _) _ | .app (.app (.app (.const (.tensorElim _ _ _)) _) _) _
    | .app (.app (.app (.const (.prodIntro _ _ _)) _) _) _ | .app (.app (.app (.const (.fst _ _)) _) _) _
    | .app (.app (.app (.const (.snd _ _)) _) _) _ | .app (.app (.app (.const (.inl _ _)) _) _) _
    | .app (.app (.app (.const (.inr _ _)) _) _) _ | .app (.app (.app (.const (.sumElim _ _ _)) _) _) _ =>
      simp [listEntryCount] at hc

private theorem redStepBounded_to_redStep {n : Nat} {r r' : Term} (h : RedStepBounded n r r') :
    RedStep r r' := by
  induction h with
  | conv hc _ => exact RedStep.conv hc
  | appLeft s _ ih => exact RedStep.appLeft s ih
  | appRight r _ ih => exact RedStep.appRight r ih
  | iterLeft s _ ih => exact RedStep.iterLeft s ih
  | iterRight r _ ih => exact RedStep.iterRight r ih

private theorem hashBound_redStep_le (n : Nat) {r r' : Term} (hred : RedStep r r') :
    hashBound n r' ≤ hashBound n r := by
  unfold hashBound
  cases hc : listEntryCount r with
  | none =>
    cases listEntryCount r' with
    | none => exact Nat.le_refl _
    | some m => by_cases hm : m ≤ n <;> simp [hm]
  | some k =>
    rw [redStep_listEntryCount hc hred]

/-! ## Section 5: Strict decrease of `theta` (Lemma 2.21) and step bound (Corollary 2.22) -/

private theorem convStep_theta_lt {n : Nat} {r r' : Term} {ρ : Ty}
    (ht : HasType r ρ) (hc : ConvStep r r') (hfv : freeVarCount r ≤ n) :
    theta n r' < theta n r := by
  cases hc with
  | beta x body s =>
    cases ht with
    | app hlam _ _ =>
      cases hlam with
      | lam _ hbody =>
        have hle := theta_substTerm_le n hbody x s
        simp only [theta]
        split at hle <;> omega
  | tensorBeta _ _ _ a b t =>
    simp only [theta]; omega
  | fstBeta _ _ _ a b t =>
    simp only [theta]; omega
  | sndBeta _ _ _ a b t =>
    simp only [theta]; omega
  | inlBeta _ _ _ a s =>
    simp only [theta]; omega
  | inrBeta _ _ _ a s =>
    simp only [theta]; omega
  | iterNil _ s t =>
    simp only [theta]; omega
  | iterCons ρ1 d a l s t hlist =>
    obtain ⟨k, hcl⟩ := hlist
    cases ht with
    | app hit _ _ =>
      cases hit with
      | iter hcons _ _ =>
        have hlist_cons : listEntryCount (.app (.app (.app (.const (.cons ρ1)) d) a) l) = some (k + 1) := by
          simp [listEntryCount, hcl]
        have hk1_le_fv : k + 1 ≤ freeVarCount (.app (.app (.app (.const (.cons ρ1)) d) a) l) :=
          list_entry_count_le_fv hcons hlist_cons
        have hfv_cons_le : freeVarCount (.app (.app (.app (.const (.cons ρ1)) d) a) l) ≤ n := by
          simp only [freeVarCount, freeVarOccurrences, List.length_append] at hfv ⊢
          omega
        have hk1_le_n : k + 1 ≤ n := Nat.le_trans hk1_le_fv hfv_cons_le
        have hhb_cons : hashBound n (.app (.app (.app (.const (.cons ρ1)) d) a) l) = k + 1 := by
          simp [hashBound, hlist_cons, hk1_le_n]
        have hhb_l : hashBound n l = k := by
          have hk_le_n : k ≤ n := by omega
          simp [hashBound, hcl, hk_le_n]
        simp only [theta]
        rw [hhb_cons, hhb_l]
        have hmul : (k + 1 + 1) * theta n s = theta n s + (k + 1) * theta n s := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega

private theorem redStepBounded_theta_lt {n : Nat} {r r' : Term} {ρ : Ty}
    (ht : HasType r ρ) (hb : RedStepBounded n r r') :
    theta n r' < theta n r := by
  induction hb generalizing ρ with
  | conv hc hfv => exact convStep_theta_lt ht hc hfv
  | appLeft s _ ih =>
    cases ht with
    | app hr _ _ =>
      have := ih hr
      simp only [theta]; omega
  | appRight r _ ih =>
    cases ht with
    | app _ hs _ =>
      have := ih hs
      simp only [theta]; omega
  | iterLeft s hb ih =>
    cases ht with
    | iter hr _ _ =>
      have hlt := ih hr
      have hhb := hashBound_redStep_le n (redStepBounded_to_redStep hb)
      have hmul : (hashBound n _ + 1) * theta n s ≤ (hashBound n _ + 1) * theta n s :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hhb 1)
      simp only [theta]; omega
  | iterRight r _ ih =>
    cases ht with
    | iter _ hs _ =>
      have hlt := ih hs
      have hpos : 0 < hashBound n r + 1 := Nat.succ_pos _
      have hmul : (hashBound n r + 1) * theta n _ < (hashBound n r + 1) * theta n _ :=
        Nat.mul_lt_mul_of_pos_left hlt hpos
      simp only [theta]; omega

private theorem redStep_to_bounded {n : Nat} {r r' : Term}
    (hred : RedStep r r') (hfv : freeVarCount r ≤ n) :
    RedStepBounded n r r' := by
  induction hred with
  | conv hc => exact RedStepBounded.conv hc hfv
  | appLeft s _ ih =>
    refine RedStepBounded.appLeft s (ih ?_)
    simp only [freeVarCount, freeVarOccurrences, List.length_append] at hfv ⊢; omega
  | appRight r _ ih =>
    refine RedStepBounded.appRight r (ih ?_)
    simp only [freeVarCount, freeVarOccurrences, List.length_append] at hfv ⊢; omega
  | iterLeft s _ ih =>
    refine RedStepBounded.iterLeft s (ih ?_)
    simp only [freeVarCount, freeVarOccurrences, List.length_append] at hfv ⊢; omega
  | iterRight r _ ih =>
    refine RedStepBounded.iterRight r (ih ?_)
    simp only [freeVarCount, freeVarOccurrences, List.length_append] at hfv ⊢; omega

private theorem redSteps_le_theta {n k : Nat} {r r' : Term} {ρ : Ty}
    (ht : HasType r ρ) (hfv : freeVarCount r ≤ n) (hsteps : RedSteps k r r') :
    k ≤ theta n r := by
  induction hsteps generalizing ρ with
  | zero _ => exact Nat.zero_le _
  | succ hstep hrest ih =>
    have hb : RedStepBounded n _ _ := redStep_to_bounded hstep hfv
    have hlt : theta n _ < theta n _ := redStepBounded_theta_lt ht hb
    obtain ⟨hs, hsub⟩ := redStep_preserves ht hstep
    have hfv' : freeVarCount _ ≤ freeVarCount _ :=
      length_le_of_nodup_subset (hasType_nodup_fv hs) hsub
    have hrest_le := ih hs (Nat.le_trans hfv' hfv)
    omega

theorem corollary_2_22_checked {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    (∀ (n : Nat) (r' : Term), RedStepBounded n r r' → theta n r' < theta n r) ∧
    (∀ (k : Nat) (r' : Term), RedSteps k r r' → k ≤ theta (freeVarCount r) r) :=
  ⟨fun _ _ hb => redStepBounded_theta_lt ht hb,
   fun _ _ hsteps => redSteps_le_theta ht (Nat.le_refl _) hsteps⟩

/-! ## Proof of Theorem 2.25 -/

theorem hasType_unique {r : Term} {τ₁ τ₂ : Ty}
    (h1 : HasType r τ₁) (h2 : HasType r τ₂) : τ₁ = τ₂ := by
  induction h1 generalizing τ₂ with
  | var x =>
    cases h2; rfl
  | const c =>
    cases h2; rfl
  | lam x h ih =>
    cases h2 with
    | lam _ h2' => exact congrArg (Ty.lolli x.ty) (ih h2')
  | app hr hs _ ihr _ =>
    cases h2 with
    | app hr' _ _ =>
      have heq := ihr hr'
      injection heq
  | iter hr hs _ _ ihs =>
    cases h2 with
    | iter _ hs' _ =>
      have heq := ihs hs'
      cases heq
      rfl

private theorem appMany_append (a : Term) (xs ys : List Term) :
    Term.appMany a (xs ++ ys) = Term.appMany (Term.appMany a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (.app a x)

private def splitApp : Term → Term × List Term
  | .app a b =>
    let p := splitApp a
    (p.1, p.2 ++ [b])
  | t => (t, [])

private theorem splitApp_eq (t : Term) :
    Term.appMany (splitApp t).1 (splitApp t).2 = t := by
  induction t with
  | app a b iha _ =>
    simp only [splitApp, appMany_append]
    rw [iha]
    rfl
  | var _ | const _ | lam _ _ | iter _ _ => rfl

private theorem splitApp_head_not_app (t : Term) :
    ∀ a b, (splitApp t).1 ≠ .app a b := by
  induction t with
  | app a b iha _ =>
    intro x y
    exact iha x y
  | var _ | const _ | lam _ _ | iter _ _ =>
    intro x y h; cases h

private theorem redStep_appMany_left {a a' : Term} (args : List Term) (h : RedStep a a') :
    RedStep (Term.appMany a args) (Term.appMany a' args) := by
  induction args generalizing a a' with
  | nil => exact h
  | cons x xs ih => exact ih (RedStep.appLeft x h)

private theorem isNormal_appMany_left {a : Term} {args : List Term}
    (hn : IsNormal (Term.appMany a args)) : IsNormal a := by
  intro ⟨a', ha'⟩
  exact hn ⟨_, redStep_appMany_left args ha'⟩

private theorem isNormal_appMany_arg {a : Term} {args : List Term}
    (hn : IsNormal (Term.appMany a args)) : ∀ s ∈ args, IsNormal s := by
  induction args generalizing a with
  | nil => intro s hs; cases hs
  | cons x xs ih =>
    intro s hs
    cases hs with
    | head =>
      intro ⟨x', hx'⟩
      exact hn ⟨_, redStep_appMany_left xs (RedStep.appRight a hx')⟩
    | tail _ hmem =>
      exact ih hn s hmem

private theorem fv_appMany_left (a : Term) (args : List Term) :
    ∀ v ∈ freeVarOccurrences a, v ∈ freeVarOccurrences (Term.appMany a args) := by
  induction args generalizing a with
  | nil => intro v hv; exact hv
  | cons x xs ih =>
    intro v hv
    exact ih (.app a x) v (by simp [freeVarOccurrences, hv])

private theorem fv_appMany_arg (a : Term) (args : List Term) :
    ∀ s ∈ args, ∀ v ∈ freeVarOccurrences s, v ∈ freeVarOccurrences (Term.appMany a args) := by
  induction args generalizing a with
  | nil => intro s hs; cases hs
  | cons x xs ih =>
    intro s hs v hv
    cases hs with
    | head =>
      exact fv_appMany_left (.app a x) xs v (by simp [freeVarOccurrences, hv])
    | tail _ hmem =>
      exact ih (.app a x) s hmem v hv

private theorem rawSize_appMany_left (a : Term) (args : List Term) :
    rawSize a ≤ rawSize (Term.appMany a args) := by
  induction args generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h1 : rawSize a ≤ rawSize (.app a x) := by simp [rawSize]; omega
    exact Nat.le_trans h1 (ih (.app a x))

private theorem rawSize_appMany_arg (a : Term) (args : List Term) :
    ∀ s ∈ args, rawSize s < rawSize (Term.appMany a args) := by
  induction args generalizing a with
  | nil => intro s hs; cases hs
  | cons x xs ih =>
    intro s hs
    cases hs with
    | head =>
      have h1 : rawSize x < rawSize (.app a x) := by simp [rawSize]; omega
      exact Nat.lt_of_lt_of_le h1 (rawSize_appMany_left (.app a x) xs)
    | tail _ hmem =>
      exact ih (.app a x) s hmem

private theorem hasType_appMany_step {a x : Term} {xs : List Term} {τ : Ty}
    (ht : HasType (Term.appMany a (x :: xs)) τ) :
    ∃ ρ σ, HasType a (.lolli ρ σ) ∧ HasType x ρ ∧ HasType (.app a x) σ := by
  induction xs generalizing a x with
  | nil =>
    cases ht with
    | app ha hx hd => exact ⟨_, _, ha, hx, HasType.app ha hx hd⟩
  | cons y ys ih =>
    obtain ⟨ρ', σ', hax, _, _⟩ := ih ht
    cases hax with
    | app ha hx hd => exact ⟨_, _, ha, hx, HasType.app ha hx hd⟩

private theorem hasType_appMany_head_exists {a : Term} {args : List Term} {τ : Ty}
    (ht : HasType (Term.appMany a args) τ) :
    ∃ σ, HasType a σ := by
  cases args with
  | nil => exact ⟨τ, ht⟩
  | cons x xs =>
    obtain ⟨ρ, σ, ha, _, _⟩ := hasType_appMany_step ht
    exact ⟨.lolli ρ σ, ha⟩

theorem isAlmostClosed_of_subset {a b : Term}
    (hac : IsAlmostClosed b) (hsub : ∀ v ∈ freeVarOccurrences a, v ∈ freeVarOccurrences b) :
    IsAlmostClosed a :=
  fun v hv => hac v (hsub v hv)

private theorem isNormal_app_left {a b : Term} (hn : IsNormal (.app a b)) : IsNormal a :=
  fun ⟨_, ha'⟩ => hn ⟨_, RedStep.appLeft b ha'⟩

private theorem isNormal_app_right {a b : Term} (hn : IsNormal (.app a b)) : IsNormal b :=
  fun ⟨_, hb'⟩ => hn ⟨_, RedStep.appRight a hb'⟩

private theorem isNormal_iter_left {a b : Term} (hn : IsNormal (.iter a b)) : IsNormal a :=
  fun ⟨_, ha'⟩ => hn ⟨_, RedStep.iterLeft b ha'⟩

theorem canonical_normal_form :
    ∀ (n : Nat) (w : Term) (τ : Ty), rawSize w = n →
      HasType w τ → IsAlmostClosed w → IsNormal w → HasCanonicalNormalForm τ w := by
  refine nat_strong_ind fun n ih => ?_
  intro w τ hsz ht hac hnorm
  have hweq : Term.appMany (splitApp w).1 (splitApp w).2 = w := splitApp_eq w
  have hnotapp := splitApp_head_not_app w
  generalize hhd : (splitApp w).1 = hd at hweq hnotapp
  generalize hargs : (splitApp w).2 = args at hweq
  rw [← hweq] at hsz ht hac hnorm ⊢
  cases hd with
  | app a b =>
    exact absurd rfl (hnotapp a b)
  | var x =>
    have hxty : x.ty = .diamond := hac x (fv_appMany_left (.var x) args x (by simp [freeVarOccurrences]))
    cases args with
    | nil =>
      cases ht
      rw [hxty]
      exact ⟨x, hxty, rfl⟩
    | cons y ys =>
      obtain ⟨ρ, σ, hvar, _, _⟩ := hasType_appMany_step ht
      have heq := hasType_unique hvar (HasType.var x)
      rw [hxty] at heq
      cases heq
  | lam x body =>
    cases args with
    | nil =>
      cases ht
      exact Or.inl ⟨x, body, rfl⟩
    | cons y ys =>
      exact absurd ⟨_, redStep_appMany_left ys (RedStep.conv (ConvStep.beta x body y))⟩ hnorm
  | iter r s =>
    cases args with
    | nil =>
      cases ht
      exact Or.inr (Or.inr ⟨r, s, rfl⟩)
    | cons t ts =>
      obtain ⟨ρ, σ, hiter, _, _⟩ := hasType_appMany_step ht
      cases hiter with
      | iter hr hs _ =>
        have hr_norm : IsNormal r := isNormal_iter_left (isNormal_appMany_left hnorm)
        have hr_ac : IsAlmostClosed r := isAlmostClosed_of_subset hac fun v hv =>
          fv_appMany_left (.iter r s) (t :: ts) v (by simp [freeVarOccurrences, hv])
        have hr_sz : rawSize r < n := by
          have h1 : rawSize r < rawSize (.iter r s) := by simp [rawSize]; omega
          have h2 : rawSize (.iter r s) ≤ rawSize (Term.appMany (.iter r s) (t :: ts)) :=
            rawSize_appMany_left (.iter r s) (t :: ts)
          omega
        have hlist : IsListTerm r := ih (rawSize r) hr_sz r (.list _) rfl hr hr_ac hr_norm
        obtain ⟨k, hk⟩ := hlist
        cases r with
        | const c' =>
          cases c' with
          | nil ρ' =>
            exact absurd ⟨_, redStep_appMany_left ts (RedStep.conv (ConvStep.iterNil ρ' s t))⟩ hnorm
          | _ => simp [listEntryCount] at hk
        | app r1 tl =>
          cases r1 with
          | app r2 hd' =>
            cases r2 with
            | app r3 d =>
              cases r3 with
              | const c' =>
                cases c' with
                | cons ρ' =>
                  simp only [listEntryCount] at hk
                  cases htl : listEntryCount tl with
                  | none => simp [htl] at hk
                  | some m =>
                    exact absurd ⟨_, redStep_appMany_left ts
                      (RedStep.conv (ConvStep.iterCons ρ' d hd' tl s t ⟨m, htl⟩))⟩ hnorm
                | _ => simp [listEntryCount] at hk
              | _ => simp [listEntryCount] at hk
            | _ => simp [listEntryCount] at hk
          | _ => simp [listEntryCount] at hk
        | var _ | lam _ _ | iter _ _ => simp [listEntryCount] at hk
  | const c =>
    cases c with
    | eps =>
      cases args with
      | nil => cases ht; rfl
      | cons a as =>
        obtain ⟨ρ, σ, hc, _, _⟩ := hasType_appMany_step ht
        have := hasType_unique hc (HasType.const .eps); cases this
    | nil ρ =>
      cases args with
      | nil => cases ht; exact ⟨0, rfl⟩
      | cons a as =>
        obtain ⟨ρ', σ', hc, _, _⟩ := hasType_appMany_step ht
        have := hasType_unique hc (HasType.const (.nil ρ)); cases this
    | cons ρ =>
      cases args with
      | nil => cases ht; exact Or.inr (Or.inl ⟨.cons ρ, [], rfl⟩)
      | cons d args1 =>
        obtain ⟨ρ1, σ1, hc, _, h1⟩ := hasType_appMany_step ht
        have heq1 := hasType_unique hc (HasType.const (.cons ρ))
        injection heq1 with _ hσ1; subst hσ1
        cases args1 with
        | nil =>
          have := hasType_unique ht h1; subst this
          exact Or.inr (Or.inl ⟨.cons ρ, [d], rfl⟩)
        | cons hd' args2 =>
          obtain ⟨ρ2, σ2, h1', _, h2⟩ := @hasType_appMany_step (.app (.const (.cons ρ)) d) hd' args2 τ ht
          have heq2 := hasType_unique h1' h1
          injection heq2 with _ hσ2; subst hσ2
          cases args2 with
          | nil =>
            have := hasType_unique ht h2; subst this
            exact Or.inr (Or.inl ⟨.cons ρ, [d, hd'], rfl⟩)
          | cons tl args3 =>
            obtain ⟨ρ3, σ3, h2', htl, h3⟩ :=
              @hasType_appMany_step (.app (.app (.const (.cons ρ)) d) hd') tl args3 τ ht
            have heq3 := hasType_unique h2' h2
            injection heq3 with hρ3 hσ3; subst hρ3; subst hσ3
            cases args3 with
            | nil =>
              have := hasType_unique ht h3; subst this
              have htl_norm : IsNormal tl := isNormal_appMany_arg hnorm tl (by simp)
              have htl_ac : IsAlmostClosed tl := isAlmostClosed_of_subset hac fun v hv =>
                fv_appMany_arg (.const (.cons ρ)) [d, hd', tl] tl (by simp) v hv
              have htl_sz : rawSize tl < n := by
                have := rawSize_appMany_arg (.const (.cons ρ)) [d, hd', tl] tl (by simp)
                omega
              have hlist : IsListTerm tl := ih (rawSize tl) htl_sz tl (.list ρ) rfl htl htl_ac htl_norm
              obtain ⟨k, hk⟩ := hlist
              exact ⟨k + 1, by simp [Term.appMany, listEntryCount, hk]⟩
            | cons extra rest =>
              obtain ⟨ρ4, σ4, h3', _, _⟩ :=
                @hasType_appMany_step (.app (.app (.app (.const (.cons ρ)) d) hd') tl) extra rest τ ht
              have := hasType_unique h3' h3; cases this
    | tensorIntro ρ σ =>
      cases args with
      | nil => cases ht; exact Or.inr (Or.inl ⟨.tensorIntro ρ σ, [], rfl⟩)
      | cons a args1 =>
        obtain ⟨ρ1, σ1, hc, _, h1⟩ := hasType_appMany_step ht
        have heq1 := hasType_unique hc (HasType.const (.tensorIntro ρ σ))
        injection heq1 with _ hσ1; subst hσ1
        cases args1 with
        | nil =>
          have := hasType_unique ht h1; subst this
          exact Or.inr (Or.inl ⟨.tensorIntro ρ σ, [a], rfl⟩)
        | cons b args2 =>
          obtain ⟨ρ2, σ2, h1', _, h2⟩ := @hasType_appMany_step (.app (.const (.tensorIntro ρ σ)) a) b args2 τ ht
          have heq2 := hasType_unique h1' h1
          injection heq2 with _ hσ2; subst hσ2
          cases args2 with
          | nil =>
            have := hasType_unique ht h2; subst this
            exact ⟨a, b, rfl⟩
          | cons extra rest =>
            obtain ⟨ρ3, σ3, h2', _, _⟩ :=
              @hasType_appMany_step (.app (.app (.const (.tensorIntro ρ σ)) a) b) extra rest τ ht
            have := hasType_unique h2' h2; cases this
    | tensorElim ρ σ ν =>
      cases args with
      | nil => cases ht; exact Or.inr (Or.inl ⟨.tensorElim ρ σ ν, [], rfl⟩)
      | cons a args1 =>
        obtain ⟨ρ1, σ1, hc, ha, h1⟩ := hasType_appMany_step ht
        have heq1 := hasType_unique hc (HasType.const (.tensorElim ρ σ ν))
        injection heq1 with hρ1 hσ1; subst hρ1; subst hσ1
        cases args1 with
        | nil =>
          have := hasType_unique ht h1; subst this
          exact Or.inr (Or.inl ⟨.tensorElim ρ σ ν, [a], rfl⟩)
        | cons b rest =>
          have ha_norm : IsNormal a := isNormal_appMany_arg hnorm a (by simp)
          have ha_ac : IsAlmostClosed a := isAlmostClosed_of_subset hac fun v hv =>
            fv_appMany_arg (.const (.tensorElim ρ σ ν)) (a :: b :: rest) a (by simp) v hv
          have ha_sz : rawSize a < n := by
            have := rawSize_appMany_arg (.const (.tensorElim ρ σ ν)) (a :: b :: rest) a (by simp)
            omega
          obtain ⟨r1, r2, ha_eq⟩ := ih (rawSize a) ha_sz a (.tensor ρ σ) rfl ha ha_ac ha_norm
          rw [ha_eq] at hnorm
          exact absurd ⟨_, redStep_appMany_left rest
            (RedStep.conv (ConvStep.tensorBeta ρ σ ν r1 r2 b))⟩ hnorm
    | prodIntro ρ σ ν =>
      cases args with
      | nil => cases ht; exact Or.inr (Or.inl ⟨.prodIntro ρ σ ν, [], rfl⟩)
      | cons a args1 =>
        obtain ⟨ρ1, σ1, hc, _, h1⟩ := hasType_appMany_step ht
        have heq1 := hasType_unique hc (HasType.const (.prodIntro ρ σ ν))
        injection heq1 with _ hσ1; subst hσ1
        cases args1 with
        | nil =>
          have := hasType_unique ht h1; subst this
          exact Or.inr (Or.inl ⟨.prodIntro ρ σ ν, [a], rfl⟩)
        | cons b args2 =>
          obtain ⟨ρ2, σ2, h1', _, h2⟩ := @hasType_appMany_step (.app (.const (.prodIntro ρ σ ν)) a) b args2 τ ht
          have heq2 := hasType_unique h1' h1
          injection heq2 with _ hσ2; subst hσ2
          cases args2 with
          | nil =>
            have := hasType_unique ht h2; subst this
            exact Or.inr (Or.inl ⟨.prodIntro ρ σ ν, [a, b], rfl⟩)
          | cons c args3 =>
            obtain ⟨ρ3, σ3, h2', _, h3⟩ :=
              @hasType_appMany_step (.app (.app (.const (.prodIntro ρ σ ν)) a) b) c args3 τ ht
            have heq3 := hasType_unique h2' h2
            injection heq3 with _ hσ3; subst hσ3
            cases args3 with
            | nil =>
              have := hasType_unique ht h3; subst this
              exact ⟨ν, a, b, c, rfl⟩
            | cons extra rest =>
              obtain ⟨ρ4, σ4, h3', _, _⟩ :=
                @hasType_appMany_step (.app (.app (.app (.const (.prodIntro ρ σ ν)) a) b) c) extra rest τ ht
              have := hasType_unique h3' h3; cases this
    | fst ρ σ =>
      cases args with
      | nil => cases ht; exact Or.inr (Or.inl ⟨.fst ρ σ, [], rfl⟩)
      | cons a rest =>
        obtain ⟨ρ1, σ1, hc, ha, _⟩ := hasType_appMany_step ht
        have heq1 := hasType_unique hc (HasType.const (.fst ρ σ))
        injection heq1 with hρ1 _; subst hρ1
        have ha_norm : IsNormal a := isNormal_appMany_arg hnorm a (by simp)
        have ha_ac : IsAlmostClosed a := isAlmostClosed_of_subset hac fun v hv =>
          fv_appMany_arg (.const (.fst ρ σ)) (a :: rest) a (by simp) v hv
        have ha_sz : rawSize a < n := by
          have := rawSize_appMany_arg (.const (.fst ρ σ)) (a :: rest) a (by simp)
          omega
        obtain ⟨ν, r1, r2, r3, ha_eq⟩ := ih (rawSize a) ha_sz a (.prod ρ σ) rfl ha ha_ac ha_norm
        rw [ha_eq] at hnorm
        exact absurd ⟨_, redStep_appMany_left rest
          (RedStep.conv (ConvStep.fstBeta ρ σ ν r1 r2 r3))⟩ hnorm
    | snd ρ σ =>
      cases args with
      | nil => cases ht; exact Or.inr (Or.inl ⟨.snd ρ σ, [], rfl⟩)
      | cons a rest =>
        obtain ⟨ρ1, σ1, hc, ha, _⟩ := hasType_appMany_step ht
        have heq1 := hasType_unique hc (HasType.const (.snd ρ σ))
        injection heq1 with hρ1 _; subst hρ1
        have ha_norm : IsNormal a := isNormal_appMany_arg hnorm a (by simp)
        have ha_ac : IsAlmostClosed a := isAlmostClosed_of_subset hac fun v hv =>
          fv_appMany_arg (.const (.snd ρ σ)) (a :: rest) a (by simp) v hv
        have ha_sz : rawSize a < n := by
          have := rawSize_appMany_arg (.const (.snd ρ σ)) (a :: rest) a (by simp)
          omega
        obtain ⟨ν, r1, r2, r3, ha_eq⟩ := ih (rawSize a) ha_sz a (.prod ρ σ) rfl ha ha_ac ha_norm
        rw [ha_eq] at hnorm
        exact absurd ⟨_, redStep_appMany_left rest
          (RedStep.conv (ConvStep.sndBeta ρ σ ν r1 r2 r3))⟩ hnorm
    | inl ρ σ =>
      cases args with
      | nil => cases ht; exact Or.inr (Or.inl ⟨.inl ρ σ, [], rfl⟩)
      | cons a args1 =>
        obtain ⟨ρ1, σ1, hc, _, h1⟩ := hasType_appMany_step ht
        have heq1 := hasType_unique hc (HasType.const (.inl ρ σ))
        injection heq1 with _ hσ1; subst hσ1
        cases args1 with
        | nil =>
          have := hasType_unique ht h1; subst this
          exact Or.inl ⟨a, rfl⟩
        | cons extra rest =>
          obtain ⟨ρ2, σ2, h1', _, _⟩ := @hasType_appMany_step (.app (.const (.inl ρ σ)) a) extra rest τ ht
          have := hasType_unique h1' h1; cases this
    | inr ρ σ =>
      cases args with
      | nil => cases ht; exact Or.inr (Or.inl ⟨.inr ρ σ, [], rfl⟩)
      | cons a args1 =>
        obtain ⟨ρ1, σ1, hc, _, h1⟩ := hasType_appMany_step ht
        have heq1 := hasType_unique hc (HasType.const (.inr ρ σ))
        injection heq1 with _ hσ1; subst hσ1
        cases args1 with
        | nil =>
          have := hasType_unique ht h1; subst this
          exact Or.inr ⟨a, rfl⟩
        | cons extra rest =>
          obtain ⟨ρ2, σ2, h1', _, _⟩ := @hasType_appMany_step (.app (.const (.inr ρ σ)) a) extra rest τ ht
          have := hasType_unique h1' h1; cases this
    | sumElim ρ σ ν =>
      cases args with
      | nil => cases ht; exact Or.inr (Or.inl ⟨.sumElim ρ σ ν, [], rfl⟩)
      | cons a args1 =>
        obtain ⟨ρ1, σ1, hc, ha, h1⟩ := hasType_appMany_step ht
        have heq1 := hasType_unique hc (HasType.const (.sumElim ρ σ ν))
        injection heq1 with hρ1 hσ1; subst hρ1; subst hσ1
        cases args1 with
        | nil =>
          have := hasType_unique ht h1; subst this
          exact Or.inr (Or.inl ⟨.sumElim ρ σ ν, [a], rfl⟩)
        | cons b rest =>
          have ha_norm : IsNormal a := isNormal_appMany_arg hnorm a (by simp)
          have ha_ac : IsAlmostClosed a := isAlmostClosed_of_subset hac fun v hv =>
            fv_appMany_arg (.const (.sumElim ρ σ ν)) (a :: b :: rest) a (by simp) v hv
          have ha_sz : rawSize a < n := by
            have := rawSize_appMany_arg (.const (.sumElim ρ σ ν)) (a :: b :: rest) a (by simp)
            omega
          have hcan := ih (rawSize a) ha_sz a (.sum ρ σ) rfl ha ha_ac ha_norm
          cases hcan with
          | inl h =>
            obtain ⟨r1, ha_eq⟩ := h
            rw [ha_eq] at hnorm
            exact absurd ⟨_, redStep_appMany_left rest
              (RedStep.conv (ConvStep.inlBeta ρ σ ν r1 b))⟩ hnorm
          | inr h =>
            obtain ⟨r1, ha_eq⟩ := h
            rw [ha_eq] at hnorm
            exact absurd ⟨_, redStep_appMany_left rest
              (RedStep.conv (ConvStep.inrBeta ρ σ ν r1 b))⟩ hnorm

private theorem data_object_props :
    ∀ (n : Nat) (w : Term) (τ : Ty), rawSize w = n →
      IsDataObject τ w → iterNesting w = 0 ∧ dataSize w = freeVarCount w := by
  refine nat_strong_ind fun n ih => ?_
  intro w τ hsz ⟨hdt, ht, hac, hnorm⟩
  have hcan := canonical_normal_form (rawSize w) w τ rfl ht hac hnorm
  cases hdt with
  | unit =>
    subst hcan
    simp [iterNesting, dataSize, freeVarCount, freeVarOccurrences]
  | list hdt_ρ =>
    obtain ⟨k, hk⟩ := hcan
    cases w with
    | const c =>
      cases c with
      | nil _ => simp [iterNesting, dataSize, freeVarCount, freeVarOccurrences]
      | _ => simp [listEntryCount] at hk
    | app w1 tl =>
      cases w1 with
      | app w2 hd' =>
        cases w2 with
        | app w3 d =>
          cases w3 with
          | const c =>
            cases c with
            | cons ρ' =>
              cases ht with
              | app h12 htl _ =>
                cases h12 with
                | app h11 hhd _ =>
                  cases h11 with
                  | app hc hd_ty _ =>
                    have heqc := hasType_unique hc (HasType.const (.cons ρ'))
                    injection heqc with h1_ty h2_ty
                    injection h2_ty with h3_ty h4_ty
                    injection h4_ty with h5_ty h6_ty
                    injection h6_ty with hρeq
                    subst hρeq; subst h1_ty; subst h3_ty; subst h5_ty
                    have hd_norm : IsNormal d :=
                      isNormal_app_right (isNormal_app_left (isNormal_app_left hnorm))
                    have hhd_norm : IsNormal hd' :=
                      isNormal_app_right (isNormal_app_left hnorm)
                    have htl_norm : IsNormal tl := isNormal_app_right hnorm
                    have hd_ac : IsAlmostClosed d := isAlmostClosed_of_subset hac fun v hv => by
                      simp [freeVarOccurrences, hv]
                    have hhd_ac : IsAlmostClosed hd' := isAlmostClosed_of_subset hac fun v hv => by
                      simp [freeVarOccurrences, hv]
                    have htl_ac : IsAlmostClosed tl := isAlmostClosed_of_subset hac fun v hv => by
                      simp [freeVarOccurrences, hv]
                    obtain ⟨xd, _, hd_eq⟩ :=
                      canonical_normal_form (rawSize d) d .diamond rfl hd_ty hd_ac hd_norm
                    have hhd_sz : rawSize hd' < n := by simp [rawSize] at hsz; omega
                    have htl_sz : rawSize tl < n := by simp [rawSize] at hsz; omega
                    obtain ⟨ih_hd1, ih_hd2⟩ :=
                      ih (rawSize hd') hhd_sz hd' _ rfl ⟨hdt_ρ, hhd, hhd_ac, hhd_norm⟩
                    obtain ⟨ih_tl1, ih_tl2⟩ :=
                      ih (rawSize tl) htl_sz tl (.list _) rfl ⟨IsDataType.list hdt_ρ, htl, htl_ac, htl_norm⟩
                    subst hd_eq
                    constructor
                    · simp [iterNesting, ih_hd1, ih_tl1]
                    · simp only [dataSize, freeVarCount, freeVarOccurrences, List.length_append,
                        List.length_nil, List.length_cons] at ih_hd2 ih_tl2 ⊢
                      omega
            | _ => simp [listEntryCount] at hk
          | _ => simp [listEntryCount] at hk
        | _ => simp [listEntryCount] at hk
      | _ => simp [listEntryCount] at hk
    | var _ | lam _ _ | iter _ _ => simp [listEntryCount] at hk
  | tensor hdt1 hdt2 =>
    obtain ⟨a, b, rfl⟩ := hcan
    cases ht with
    | app ha1 hb _ =>
      cases ha1 with
      | app hc ha _ =>
        have heqc := hasType_unique hc (HasType.const (.tensorIntro _ _))
        injection heqc with h1 h2
        injection h2 with h3 _
        subst h1; subst h3
        have ha_norm : IsNormal a := isNormal_app_right (isNormal_app_left hnorm)
        have hb_norm : IsNormal b := isNormal_app_right hnorm
        have ha_ac : IsAlmostClosed a := isAlmostClosed_of_subset hac fun v hv => by
          simp [freeVarOccurrences, hv]
        have hb_ac : IsAlmostClosed b := isAlmostClosed_of_subset hac fun v hv => by
          simp [freeVarOccurrences, hv]
        have ha_sz : rawSize a < n := by simp [rawSize] at hsz; omega
        have hb_sz : rawSize b < n := by simp [rawSize] at hsz; omega
        obtain ⟨ih_a1, ih_a2⟩ := ih (rawSize a) ha_sz a _ rfl ⟨hdt1, ha, ha_ac, ha_norm⟩
        obtain ⟨ih_b1, ih_b2⟩ := ih (rawSize b) hb_sz b _ rfl ⟨hdt2, hb, hb_ac, hb_norm⟩
        constructor
        · simp [iterNesting, ih_a1, ih_b1]
        · simp only [dataSize, freeVarCount, freeVarOccurrences, List.length_append,
            List.length_nil] at ih_a2 ih_b2 ⊢
          omega
  | sum hdt1 hdt2 =>
    cases hcan with
    | inl h =>
      obtain ⟨a, rfl⟩ := h
      cases ht with
      | app hc ha _ =>
        have heqc := hasType_unique hc (HasType.const (.inl _ _))
        injection heqc with h1 _; subst h1
        have ha_norm : IsNormal a := isNormal_app_right hnorm
        have ha_ac : IsAlmostClosed a := isAlmostClosed_of_subset hac fun v hv => by
          simp [freeVarOccurrences, hv]
        have ha_sz : rawSize a < n := by simp [rawSize] at hsz; omega
        obtain ⟨ih_a1, ih_a2⟩ := ih (rawSize a) ha_sz a _ rfl ⟨hdt1, ha, ha_ac, ha_norm⟩
        constructor
        · simp [iterNesting, ih_a1]
        · simp only [dataSize, freeVarCount, freeVarOccurrences, List.length_append,
            List.length_nil] at ih_a2 ⊢
          omega
    | inr h =>
      obtain ⟨a, rfl⟩ := h
      cases ht with
      | app hc ha _ =>
        have heqc := hasType_unique hc (HasType.const (.inr _ _))
        injection heqc with h1 _; subst h1
        have ha_norm : IsNormal a := isNormal_app_right hnorm
        have ha_ac : IsAlmostClosed a := isAlmostClosed_of_subset hac fun v hv => by
          simp [freeVarOccurrences, hv]
        have ha_sz : rawSize a < n := by simp [rawSize] at hsz; omega
        obtain ⟨ih_a1, ih_a2⟩ := ih (rawSize a) ha_sz a _ rfl ⟨hdt2, ha, ha_ac, ha_norm⟩
        constructor
        · simp [iterNesting, ih_a1]
        · simp only [dataSize, freeVarCount, freeVarOccurrences, List.length_append,
            List.length_nil] at ih_a2 ⊢
          omega

private theorem hashBound_le (n : Nat) (r : Term) : hashBound n r ≤ n := by
  simp only [hashBound]
  cases listEntryCount r with
  | none => exact Nat.le_refl _
  | some k =>
    by_cases h : k ≤ n
    · simp [h]
    · simp [h]

private theorem nat_pow_le_pow_right {a b c : Nat} (ha : 0 < a) (hbc : b ≤ c) :
    a ^ b ≤ a ^ c := by
  induction hbc with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    calc a ^ b ≤ a ^ _ := ih
    _ = a ^ _ * 1 := (Nat.mul_one _).symm
    _ ≤ a ^ _ * a := Nat.mul_le_mul_left _ ha

private theorem nat_pow_le_pow_left {a b : Nat} (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

private theorem nat_mul_pow (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.pow_succ, ih]
    ac_rfl

private theorem theta_le_length_mul_pow (n : Nat) (u : Term) :
    theta n u ≤ termLength u * (n + 1) ^ (iterNesting u) := by
  induction u with
  | var _ => simp [theta, termLength, iterNesting]
  | const _ => simp [theta, termLength, iterNesting]
  | lam _ r ih =>
    simp only [theta, termLength, iterNesting]
    have hpow : 1 ≤ (n + 1) ^ iterNesting r := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hmul : (termLength r + 1) * (n + 1) ^ iterNesting r =
        termLength r * (n + 1) ^ iterNesting r + (n + 1) ^ iterNesting r := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  | app r s ihr ihs =>
    simp only [theta, termLength, iterNesting]
    have h1 : (n + 1) ^ iterNesting r ≤ (n + 1) ^ Nat.max (iterNesting r) (iterNesting s) :=
      nat_pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
    have h2 : (n + 1) ^ iterNesting s ≤ (n + 1) ^ Nat.max (iterNesting r) (iterNesting s) :=
      nat_pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
    have hr := Nat.le_trans ihr (Nat.mul_le_mul_left _ h1)
    have hs := Nat.le_trans ihs (Nat.mul_le_mul_left _ h2)
    rw [Nat.add_mul]
    exact Nat.add_le_add hr hs
  | iter r s ihr ihs =>
    simp only [theta, termLength, iterNesting]
    have hhb : hashBound n r + 1 ≤ n + 1 := Nat.succ_le_succ (hashBound_le n r)
    have h1 : (n + 1) ^ iterNesting r ≤ (n + 1) ^ Nat.max (iterNesting r) (iterNesting s + 1) :=
      nat_pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
    have h2 : (n + 1) ^ (iterNesting s + 1) ≤ (n + 1) ^ Nat.max (iterNesting r) (iterNesting s + 1) :=
      nat_pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
    have hr := Nat.le_trans ihr (Nat.mul_le_mul_left _ h1)
    have hs1 : (hashBound n r + 1) * theta n s ≤ (n + 1) * (termLength s * (n + 1) ^ iterNesting s) :=
      Nat.mul_le_mul hhb ihs
    have hs2 : (n + 1) * (termLength s * (n + 1) ^ iterNesting s) =
        termLength s * (n + 1) ^ (iterNesting s + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    have hs := Nat.le_trans (hs2 ▸ hs1) (Nat.mul_le_mul_left _ h2)
    have hsum := Nat.add_le_add hr hs
    rwa [← Nat.add_mul] at hsum

private theorem freeVarCount_le_termLength (u : Term) :
    freeVarCount u ≤ termLength u := by
  induction u with
  | var _ => simp [freeVarCount, freeVarOccurrences, termLength]
  | const _ => simp [freeVarCount, freeVarOccurrences, termLength]
  | lam x r ih =>
    simp only [freeVarCount, freeVarOccurrences, termLength] at ih ⊢
    have hfilt : ((freeVarOccurrences r).filter (· != x)).length ≤ (freeVarOccurrences r).length :=
      List.length_filter_le _ _
    omega
  | app r s ihr ihs =>
    simp only [freeVarCount, freeVarOccurrences, termLength, List.length_append] at ihr ihs ⊢
    omega
  | iter r s ihr ihs =>
    simp only [freeVarCount, freeVarOccurrences, termLength, List.length_append] at ihr ihs ⊢
    omega

private theorem totalFreeVarCount_le_totalTermLength (ws : List Term) :
    totalFreeVarCount ws ≤ totalTermLength ws := by
  induction ws with
  | nil => simp [totalFreeVarCount, totalTermLength]
  | cons u us ih =>
    simp only [totalFreeVarCount, totalTermLength]
    have := freeVarCount_le_termLength u
    omega

private theorem redSteps_append {a b : Nat} {x y z : Term}
    (h1 : RedSteps a x y) (h2 : RedSteps b y z) : RedSteps (a + b) x z := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hstep _ ih =>
    have := RedSteps.succ hstep (ih h2)
    rwa [Nat.succ_add]

theorem redSteps_preserves {k : Nat} {r w : Term} {ρ : Ty}
    (ht : HasType r ρ) (hsteps : RedSteps k r w) :
    HasType w ρ ∧ ∀ v ∈ freeVarOccurrences w, v ∈ freeVarOccurrences r := by
  induction hsteps with
  | zero _ => exact ⟨ht, fun _ hv => hv⟩
  | succ hstep _ ih =>
    obtain ⟨hs, hsub1⟩ := redStep_preserves ht hstep
    obtain ⟨hw, hsub2⟩ := ih hs
    exact ⟨hw, fun v hv => hsub1 v (hsub2 v hv)⟩

theorem exists_normal_form {t : Term} {τ : Ty} (ht : HasType t τ) :
    ∃ (steps : Nat) (w : Term), RedSteps steps t w ∧ IsNormal w := by
  let N := theta (freeVarCount t) t
  have haux : ∀ (m k : Nat) (u : Term), RedSteps k t u → N - k ≤ m →
      ∃ (j : Nat) (w : Term), RedSteps (k + j) t w ∧ IsNormal w := by
    intro m
    induction m with
    | zero =>
      intro k u hku hle
      refine ⟨0, u, by simpa using hku, ?_⟩
      intro ⟨u', hstep⟩
      have hk1 : RedSteps (k + 1) t u' := redSteps_append hku (RedSteps.succ hstep (RedSteps.zero u'))
      have hbd : k + 1 ≤ N := (corollary_2_22_checked ht).2 (k + 1) u' hk1
      omega
    | succ m ih =>
      intro k u hku hle
      by_cases hred : ∃ u', RedStep u u'
      · obtain ⟨u', hstep⟩ := hred
        have hk1 : RedSteps (k + 1) t u' :=
          redSteps_append hku (RedSteps.succ hstep (RedSteps.zero u'))
        obtain ⟨j, w, hw, hnorm⟩ := ih (k + 1) u' hk1 (by omega)
        exact ⟨j + 1, w, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw, hnorm⟩
      · exact ⟨0, u, by simpa using hku, hred⟩
  obtain ⟨j, w, hw, hnorm⟩ := haux N 0 t (RedSteps.zero t) (Nat.le_refl _)
  exact ⟨j, w, by simpa using hw, hnorm⟩

private theorem totalDataSize_nil : totalDataSize [] = 0 := rfl

private theorem totalDataSize_cons (w : Term) (ws : List Term) :
    totalDataSize (w :: ws) = dataSize w + totalDataSize ws := by
  simp [totalDataSize]

private theorem validDataInputs_props {r : Term} {τs : List Ty} {τ : Ty} {ws : List Term}
    (ht : HasType r (Ty.lolliMany τs τ))
    (hac : IsAlmostClosed r)
    (hvalid : ValidDataInputs r τs ws) :
    HasType (Term.appMany r ws) τ ∧
    IsAlmostClosed (Term.appMany r ws) ∧
    freeVarCount (Term.appMany r ws) = freeVarCount r + totalFreeVarCount ws ∧
    totalFreeVarCount ws = totalDataSize ws ∧
    ∀ n : Nat, theta n (Term.appMany r ws) ≤ theta n r + totalTermLength ws := by
  induction hvalid with
  | nil r =>
    refine ⟨ht, hac, ?_, ?_, ?_⟩
    · simp [Term.appMany, totalFreeVarCount]
    · simp [totalFreeVarCount, totalDataSize]
    · intro n; simp [Term.appMany, totalTermLength]
  | @cons r σ w σs ws hdo hdisj hrest ih =>
    have ht' : HasType (.app r w) (Ty.lolliMany σs τ) :=
      HasType.app ht hdo.2.1 hdisj
    have hac' : IsAlmostClosed (.app r w) := by
      intro v hv
      simp only [freeVarOccurrences, List.mem_append] at hv
      cases hv with
      | inl h => exact hac v h
      | inr h => exact hdo.2.2.1 v h
    obtain ⟨hiter, hds⟩ := data_object_props (rawSize w) w σ rfl hdo
    obtain ⟨ht_all, hac_all, hfv_all, hds_all, hth_all⟩ := ih ht' hac'
    refine ⟨ht_all, hac_all, ?_, ?_, ?_⟩
    · simp only [Term.appMany, totalFreeVarCount] at hfv_all ⊢
      have h1 : freeVarCount (.app r w) = freeVarCount r + freeVarCount w := by
        simp [freeVarCount, freeVarOccurrences, List.length_append]
      omega
    · simp only [totalFreeVarCount, totalDataSize_cons]
      omega
    · intro n
      have h1 := hth_all n
      have hwth : theta n w ≤ termLength w := by
        have := theta_le_length_mul_pow n w
        rw [hiter] at this
        simpa using this
      simp only [Term.appMany, totalTermLength, theta] at h1 ⊢
      omega

theorem theorem_2_25_checked {τs : List Ty} {τ : Ty} {r : Term}
    (_hdata_in : ∀ σ ∈ τs, IsDataType σ)
    (hdata_out : IsDataType τ)
    (ht : HasType r (Ty.lolliMany τs τ))
    (hac : IsAlmostClosed r) :
    ∃ (B : Nat → Nat) (k : Nat),
      BoundedByPolyOfDegree B (Nat.max (iterNesting r) 1) ∧
      ∀ ws : List Term,
        ValidDataInputs r τs ws →
        ∃ (steps : Nat) (w : Term),
          RedSteps steps (Term.appMany r ws) w ∧
          IsDataObject τ w ∧
          steps ≤ B (totalTermLength ws) ∧
          dataSize w ≤ totalDataSize ws + k ∧
          freeVarCount w ≤ totalFreeVarCount ws + k := by
  let d := Nat.max (iterNesting r) 1
  let c0 := termLength r * (termLength r + 1) ^ d + 1
  let B : Nat → Nat := fun L => c0 * (L + 1) ^ d
  refine ⟨B, freeVarCount r, ⟨c0, 0, fun n => Nat.le_add_right _ 0⟩, ?_⟩
  intro ws hvalid
  obtain ⟨ht_t, hac_t, hfv_t, hds_ws, hth_t⟩ := validDataInputs_props ht hac hvalid
  obtain ⟨steps, w, hsteps, hnorm⟩ := exists_normal_form ht_t
  obtain ⟨ht_w, hsub_w⟩ := redSteps_preserves ht_t hsteps
  have hac_w : IsAlmostClosed w := isAlmostClosed_of_subset hac_t hsub_w
  have hdo_w : IsDataObject τ w := ⟨hdata_out, ht_w, hac_w, hnorm⟩
  have hfv_w_le : freeVarCount w ≤ freeVarCount (Term.appMany r ws) :=
    length_le_of_nodup_subset (hasType_nodup_fv ht_w) hsub_w
  obtain ⟨_, hds_w⟩ := data_object_props (rawSize w) w τ rfl hdo_w
  have hsteps_le : steps ≤ theta (freeVarCount (Term.appMany r ws)) (Term.appMany r ws) :=
    (corollary_2_22_checked ht_t).2 steps w hsteps
  have hsteps_B : steps ≤ B (totalTermLength ws) := by
    let n := freeVarCount (Term.appMany r ws)
    let L := totalTermLength ws
    have hn_le_len : n ≤ termLength r + L := by
      have h1 : freeVarCount r ≤ termLength r := freeVarCount_le_termLength r
      have h2 : totalFreeVarCount ws ≤ L := totalFreeVarCount_le_totalTermLength ws
      dsimp only [n]
      omega
    have hn1_le : n + 1 ≤ (termLength r + 1) * (L + 1) := by
      have hmul : (termLength r + 1) * (L + 1) = termLength r * L + termLength r + L + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    have hpow_le : (n + 1) ^ iterNesting r ≤ (termLength r + 1) ^ d * (L + 1) ^ d := by
      calc (n + 1) ^ iterNesting r
          ≤ (n + 1) ^ d := nat_pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
        _ ≤ ((termLength r + 1) * (L + 1)) ^ d := nat_pow_le_pow_left hn1_le d
        _ = (termLength r + 1) ^ d * (L + 1) ^ d := nat_mul_pow _ _ d
    have hthr : theta n r ≤ termLength r * ((termLength r + 1) ^ d * (L + 1) ^ d) :=
      Nat.le_trans (theta_le_length_mul_pow n r) (Nat.mul_le_mul_left _ hpow_le)
    have hL_le : L ≤ (L + 1) ^ d := by
      have hd1 : 1 ≤ d := Nat.le_max_right _ _
      calc L ≤ L + 1 := Nat.le_succ L
        _ = (L + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (L + 1) ^ d := nat_pow_le_pow_right (Nat.succ_pos L) hd1
    have hth_comb : theta n (Term.appMany r ws) ≤ theta n r + L := hth_t n
    have hB_eq : B L = termLength r * ((termLength r + 1) ^ d * (L + 1) ^ d) + (L + 1) ^ d := by
      simp only [B, c0]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have hsteps_n : steps ≤ theta n (Term.appMany r ws) := hsteps_le
    change steps ≤ B L
    omega
  refine ⟨steps, w, hsteps, hdo_w, hsteps_B, ?_, ?_⟩
  · omega
  · omega

end Cor222Proof

namespace Thm47Proof

/-! ## Part 1: Basic properties of `cleanTy`, `inferType`, `tau`, and `dummyTerm` -/

private theorem cleanTy_lolli_eq_unit_iff (ρ σ : Ty) :
    cleanTy (.lolli ρ σ) = .unit ↔ cleanTy σ = .unit := by
  simp only [cleanTy]
  by_cases hσ : cleanTy σ = .unit
  · simp [hσ]
  · by_cases hρ : cleanTy ρ = .unit
    · simp [hσ, hρ]
    · simp [hσ, hρ]

private theorem cleanTy_tensor_eq_unit_iff (ρ σ : Ty) :
    cleanTy (.tensor ρ σ) = .unit ↔ cleanTy ρ = .unit ∧ cleanTy σ = .unit := by
  simp only [cleanTy]
  by_cases hσ : cleanTy σ = .unit
  · simp [hσ]
  · by_cases hρ : cleanTy ρ = .unit
    · simp [hσ, hρ]
    · simp [hσ, hρ]

private theorem cleanTy_prod_eq_unit_iff (ρ σ : Ty) :
    cleanTy (.prod ρ σ) = .unit ↔ cleanTy ρ = .unit ∧ cleanTy σ = .unit := by
  simp only [cleanTy]
  by_cases hσ : cleanTy σ = .unit
  · simp [hσ]
  · by_cases hρ : cleanTy ρ = .unit
    · simp [hσ, hρ]
    · simp [hσ, hρ]

private theorem weaklyTyped_of_hasType {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    WeaklyTyped r ρ := by
  induction ht with
  | var x => exact WeaklyTyped.var x
  | const c => exact WeaklyTyped.const c
  | lam x _ ih => exact WeaklyTyped.lam x ih
  | app _ _ _ ihr ihs => exact WeaklyTyped.app ihr ihs
  | iter _ _ _ ihr ihs => exact WeaklyTyped.iter ihr ihs

private theorem inferType_of_weaklyTyped {r : Term} {ρ : Ty} (hw : WeaklyTyped r ρ) :
    inferType r = some ρ := by
  induction hw with
  | var x => rfl
  | const c => rfl
  | lam x _ ih => simp [inferType, ih]
  | app _ _ ihr ihs => simp [inferType, ihr, ihs]
  | iter _ _ ihr ihs => simp [inferType, ihr, ihs]

private theorem tau_renameFreeVarFormula (A : Formula) (x y : Var) :
    tau (renameFreeVarFormula A x y) = tau A := by
  induction A with
  | pred _ _ => rfl
  | existPred _ _ => rfl
  | imp B C ihB ihC => simp [renameFreeVarFormula, tau, ihB, ihC]
  | tensor B C ihB ihC => simp [renameFreeVarFormula, tau, ihB, ihC]
  | conj B C ihB ihC => simp [renameFreeVarFormula, tau, ihB, ihC]
  | disj B C ihB ihC => simp [renameFreeVarFormula, tau, ihB, ihC]
  | all v B ih =>
    simp only [renameFreeVarFormula]
    split <;> simp [tau, ih]
  | ex v B ih =>
    simp only [renameFreeVarFormula]
    split <;> simp [tau, ih]

private theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  have hle : ∀ n m, m < n → P m := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      by_cases hlt : m < n
      · exact ih m hlt
      · have heq : m = n := by omega
        subst heq
        exact h m ih
  intro n
  exact hle (n + 1) n (Nat.lt_succ_self n)

private theorem tau_substFormula :
    ∀ (n : Nat) (A : Formula) (x : Var) (s : Term),
      formulaSize A = n → tau (substFormula A x s) = tau A := by
  refine nat_strong_ind fun n ih => ?_
  intro A x s hsz
  cases A with
  | pred _ _ => simp [substFormula, tau]
  | existPred _ _ => simp [substFormula, tau]
  | imp B C =>
    simp only [substFormula, tau]
    rw [ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl,
        ih (formulaSize C) (by simp [formulaSize] at hsz; omega) C x s rfl]
  | tensor B C =>
    simp only [substFormula, tau]
    rw [ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl,
        ih (formulaSize C) (by simp [formulaSize] at hsz; omega) C x s rfl]
  | conj B C =>
    simp only [substFormula, tau]
    rw [ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl,
        ih (formulaSize C) (by simp [formulaSize] at hsz; omega) C x s rfl]
  | disj B C =>
    simp only [substFormula, tau]
    rw [ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl,
        ih (formulaSize C) (by simp [formulaSize] at hsz; omega) C x s rfl]
  | all v B =>
    simp only [substFormula]
    split
    · rfl
    · split
      · simp only [tau]
        rw [ih (formulaSize (renameFreeVarFormula B v _))
            (by simp [formulaSize, renameFreeVarFormula_size] at hsz ⊢; omega)
            (renameFreeVarFormula B v _) x s rfl,
            tau_renameFreeVarFormula]
      · simp only [tau]
        exact ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl
  | ex v B =>
    simp only [substFormula]
    split
    · rfl
    · split
      · simp only [tau]
        rw [ih (formulaSize (renameFreeVarFormula B v _))
            (by simp [formulaSize, renameFreeVarFormula_size] at hsz ⊢; omega)
            (renameFreeVarFormula B v _) x s rfl,
            tau_renameFreeVarFormula]
      · simp only [tau]
        exact ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl

private theorem tau_substFormula' (A : Formula) (x : Var) (s : Term) :
    tau (substFormula A x s) = tau A :=
  tau_substFormula (formulaSize A) A x s rfl

private theorem tau_eqChainImp (ρs : List Ty) (xs ys : List Term) (B : Formula) :
    cleanTy (tau (eqChainImp ρs xs ys B)) = cleanTy (tau B) := by
  induction ρs generalizing xs ys with
  | nil => rfl
  | cons ρ ρs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        simp only [eqChainImp, Formula.eqForm, tau, cleanTy]
        rw [ih xs ys]
        by_cases h : cleanTy (tau B) = .unit
        · simp [h]
        · simp [h]

private theorem dummyTerm_props (ρ : Ty) :
    WeaklyTyped (dummyTerm ρ) ρ ∧
    (cleanTy ρ = .unit → freeVarOccurrences (dummyTerm ρ) = []) := by
  induction ρ with
  | unit =>
    exact ⟨WeaklyTyped.const .eps, fun _ => rfl⟩
  | diamond =>
    exact ⟨WeaklyTyped.var ⟨0, .diamond⟩, fun h => by simp [cleanTy] at h⟩
  | list ρ _ =>
    exact ⟨WeaklyTyped.const (.nil ρ), fun h => by simp [cleanTy] at h⟩
  | lolli ρ σ _ ihσ =>
    refine ⟨WeaklyTyped.lam ⟨0, ρ⟩ ihσ.1, fun h => ?_⟩
    have hσ : cleanTy σ = .unit := (cleanTy_lolli_eq_unit_iff ρ σ).mp h
    simp [dummyTerm, freeVarOccurrences, ihσ.2 hσ]
  | tensor ρ σ ihρ ihσ =>
    refine ⟨WeaklyTyped.app (WeaklyTyped.app (WeaklyTyped.const (.tensorIntro ρ σ)) ihρ.1) ihσ.1, fun h => ?_⟩
    obtain ⟨hρ, hσ⟩ := (cleanTy_tensor_eq_unit_iff ρ σ).mp h
    simp [dummyTerm, freeVarOccurrences, ihρ.2 hρ, ihσ.2 hσ]
  | prod ρ σ ihρ ihσ =>
    refine ⟨WeaklyTyped.app (WeaklyTyped.app (WeaklyTyped.app
        (WeaklyTyped.const (.prodIntro ρ σ .unit))
        (WeaklyTyped.lam ⟨0, .unit⟩ ihρ.1))
        (WeaklyTyped.lam ⟨0, .unit⟩ ihσ.1))
        (WeaklyTyped.const .eps), fun h => ?_⟩
    obtain ⟨hρ, hσ⟩ := (cleanTy_prod_eq_unit_iff ρ σ).mp h
    simp [dummyTerm, freeVarOccurrences, ihρ.2 hρ, ihσ.2 hσ]
  | sum ρ σ ihρ _ =>
    exact ⟨WeaklyTyped.app (WeaklyTyped.const (.inl ρ σ)) ihρ.1, fun h => by simp [cleanTy] at h⟩

/-! ## Part 2: `cleanConst` and `cleanTerm` soundness -/

theorem idTerm_hasType (ρ : Ty) :
    HasType (Term.idTerm ρ) (.lolli ρ ρ) ∧ freeVarOccurrences (Term.idTerm ρ) = [] := by
  exact ⟨HasType.lam ⟨0, ρ⟩ (HasType.var ⟨0, ρ⟩), by simp [Term.idTerm, freeVarOccurrences]⟩

theorem disjFV_of_closed_left {r s : Term} (hr : freeVarOccurrences r = []) :
    DisjointFV r s := by
  intro v hv; rw [hr] at hv; cases hv

private theorem disjFV_of_closed_right {r s : Term} (hs : freeVarOccurrences s = []) :
    DisjointFV r s := by
  intro v _ hv; rw [hs] at hv; cases hv

private theorem cleanConst_sound (c : Const) :
    HasType (cleanConst c) (cleanTy c.ty) ∧ freeVarOccurrences (cleanConst c) = [] := by
  unfold cleanConst
  by_cases hunit : cleanTy c.ty = .unit
  · simp only [hunit, beq_self_eq_true, ↓reduceIte]
    exact ⟨HasType.const .eps, rfl⟩
  · have hbeq : (cleanTy c.ty == .unit) = false := beq_false_of_ne hunit
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases c with
    | eps =>
      exact absurd rfl hunit
    | nil ρ =>
      exact ⟨HasType.const (.nil (cleanTy ρ)), rfl⟩
    | cons ρ =>
      simp only [Const.ty, cleanTy] at hunit ⊢
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte, Ty.nat, Term.succNat]
        constructor
        · refine HasType.lam ⟨0, .diamond⟩ (HasType.lam ⟨1, .list .unit⟩ ?_)
          refine HasType.app (HasType.app (HasType.app (HasType.const (.cons .unit))
            (HasType.var ⟨0, .diamond⟩) (disjFV_of_closed_left rfl))
            (HasType.const .eps) (disjFV_of_closed_right rfl))
            (HasType.var ⟨1, .list .unit⟩) ?_
          intro v hv1 hv2
          simp [freeVarOccurrences] at hv1 hv2
          subst hv1; cases hv2
        · simp [freeVarOccurrences]
      · have hρf : (cleanTy ρ == .unit) = false := beq_false_of_ne hρ
        simp only [hρf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨HasType.const (.cons (cleanTy ρ)), rfl⟩
    | tensorIntro ρ σ =>
      simp only [Const.ty] at hunit ⊢
      by_cases hρ : cleanTy ρ = .unit
      · have hσ : cleanTy σ ≠ .unit := by
          intro hs
          apply hunit
          simp [cleanTy, hρ, hs]
        simp only [hρ, beq_self_eq_true, ↓reduceIte, cleanTy, beq_false_of_ne hσ, Bool.false_eq_true]
        exact idTerm_hasType (cleanTy σ)
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hσ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hρ, Bool.false_eq_true, cleanTy]
          exact idTerm_hasType (cleanTy ρ)
        · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, cleanTy]
          exact ⟨HasType.const (.tensorIntro (cleanTy ρ) (cleanTy σ)), rfl⟩
    | tensorElim ρ σ τ =>
      simp only [Const.ty] at hunit ⊢
      have hτ : cleanTy τ ≠ .unit := by
        intro ht
        apply hunit
        simp [cleanTy, ht]
      by_cases hρ : cleanTy ρ = .unit
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hρ, hσ, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            cleanTy, beq_false_of_ne hτ, Bool.false_eq_true]
          exact idTerm_hasType (cleanTy τ)
        · simp only [hρ, beq_self_eq_true, beq_false_of_ne hσ, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, cleanTy, beq_false_of_ne hτ]
          constructor
          · refine HasType.lam ⟨0, cleanTy σ⟩ (HasType.lam ⟨1, .lolli (cleanTy σ) (cleanTy τ)⟩ ?_)
            refine HasType.app (HasType.var _) (HasType.var _) ?_
            intro v hv1 hv2
            simp [freeVarOccurrences] at hv1 hv2
            subst hv1; cases hv2
          · simp [freeVarOccurrences]
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hσ, beq_self_eq_true, beq_false_of_ne hρ, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, cleanTy, beq_false_of_ne hτ]
          constructor
          · refine HasType.lam ⟨0, cleanTy ρ⟩ (HasType.lam ⟨1, .lolli (cleanTy ρ) (cleanTy τ)⟩ ?_)
            refine HasType.app (HasType.var _) (HasType.var _) ?_
            intro v hv1 hv2
            simp [freeVarOccurrences] at hv1 hv2
            subst hv1; cases hv2
          · simp [freeVarOccurrences]
        · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, beq_false_of_ne hτ,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, cleanTy]
          exact ⟨HasType.const (.tensorElim (cleanTy ρ) (cleanTy σ) (cleanTy τ)), rfl⟩
    | prodIntro ρ σ τ =>
      simp only [Const.ty] at hunit ⊢
      by_cases hρ : cleanTy ρ = .unit
      · have hσ : cleanTy σ ≠ .unit := by
          intro hs; apply hunit; simp [cleanTy, hρ, hs]
        by_cases hτ : cleanTy τ = .unit
        · simp only [hρ, hτ, beq_self_eq_true, ↓reduceIte, cleanTy, beq_false_of_ne hσ, Bool.false_eq_true]
          exact idTerm_hasType (cleanTy σ)
        · simp only [hρ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hτ, beq_false_of_ne hσ,
            Bool.false_eq_true, cleanTy]
          constructor
          · refine HasType.lam ⟨0, .lolli (cleanTy τ) (cleanTy σ)⟩ (HasType.lam ⟨1, cleanTy τ⟩ ?_)
            refine HasType.app (HasType.var _) (HasType.var _) ?_
            intro v hv1 hv2
            simp [freeVarOccurrences] at hv1 hv2
            subst hv1; cases hv2
          · simp [freeVarOccurrences]
      · by_cases hσ : cleanTy σ = .unit
        · by_cases hτ : cleanTy τ = .unit
          · simp only [hσ, hτ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hρ, Bool.false_eq_true, cleanTy]
            exact idTerm_hasType (cleanTy ρ)
          · simp only [hσ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hρ, beq_false_of_ne hτ,
              Bool.false_eq_true, cleanTy]
            constructor
            · refine HasType.lam ⟨0, .lolli (cleanTy τ) (cleanTy ρ)⟩ (HasType.lam ⟨1, cleanTy τ⟩ ?_)
              refine HasType.app (HasType.var _) (HasType.var _) ?_
              intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              subst hv1; cases hv2
            · simp [freeVarOccurrences]
        · by_cases hτ : cleanTy τ = .unit
          · simp only [hτ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hρ, beq_false_of_ne hσ,
              Bool.false_eq_true, cleanTy]
            constructor
            · refine HasType.lam ⟨0, cleanTy ρ⟩ (HasType.lam ⟨1, cleanTy σ⟩ ?_)
              refine HasType.app (HasType.app (HasType.app
                (HasType.const (.prodIntro (cleanTy ρ) (cleanTy σ) .unit))
                (HasType.lam ⟨2, .unit⟩ (HasType.var ⟨0, cleanTy ρ⟩))
                (disjFV_of_closed_left rfl))
                (HasType.lam ⟨3, .unit⟩ (HasType.var ⟨1, cleanTy σ⟩)) ?_)
                (HasType.const .eps) (disjFV_of_closed_right rfl)
              intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              rw [hv1] at hv2; cases hv2
            · simp [freeVarOccurrences]
          · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, beq_false_of_ne hτ,
              Bool.false_eq_true, ↓reduceIte, cleanTy]
            exact ⟨HasType.const (.prodIntro (cleanTy ρ) (cleanTy σ) (cleanTy τ)), rfl⟩
    | fst ρ σ =>
      simp only [Const.ty] at hunit ⊢
      have hρ : cleanTy ρ ≠ .unit := by
        intro hr; apply hunit; simp [cleanTy, hr]
      by_cases hσ : cleanTy σ = .unit
      · simp only [hσ, beq_self_eq_true, ↓reduceIte, cleanTy, beq_false_of_ne hρ, Bool.false_eq_true]
        exact idTerm_hasType (cleanTy ρ)
      · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.const (.fst (cleanTy ρ) (cleanTy σ)), rfl⟩
    | snd ρ σ =>
      simp only [Const.ty] at hunit ⊢
      have hσ : cleanTy σ ≠ .unit := by
        intro hs; apply hunit; simp [cleanTy, hs]
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte, cleanTy, beq_false_of_ne hσ, Bool.false_eq_true]
        exact idTerm_hasType (cleanTy σ)
      · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.const (.snd (cleanTy ρ) (cleanTy σ)), rfl⟩
    | inl ρ σ =>
      simp only [Const.ty] at hunit ⊢
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.app (HasType.const (.inl .unit (cleanTy σ))) (HasType.const .eps)
          (disjFV_of_closed_left rfl), rfl⟩
      · simp only [beq_false_of_ne hρ, Bool.false_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.const (.inl (cleanTy ρ) (cleanTy σ)), rfl⟩
    | inr ρ σ =>
      simp only [Const.ty] at hunit ⊢
      by_cases hσ : cleanTy σ = .unit
      · simp only [hσ, beq_self_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.app (HasType.const (.inr (cleanTy ρ) .unit)) (HasType.const .eps)
          (disjFV_of_closed_left rfl), rfl⟩
      · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.const (.inr (cleanTy ρ) (cleanTy σ)), rfl⟩
    | sumElim ρ σ τ =>
      simp only [Const.ty] at hunit ⊢
      have hτ : cleanTy τ ≠ .unit := by
        intro ht; apply hunit; simp [cleanTy, ht]
      by_cases hρ : cleanTy ρ = .unit
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hρ, hσ, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            cleanTy, beq_false_of_ne hτ, Bool.false_eq_true]
          constructor
          · refine HasType.lam ⟨0, .sum .unit .unit⟩ (HasType.lam ⟨1, .prod (cleanTy τ) (cleanTy τ)⟩ ?_)
            refine HasType.app (HasType.app (HasType.const (.sumElim .unit .unit (cleanTy τ)))
              (HasType.var ⟨0, .sum .unit .unit⟩) (disjFV_of_closed_left rfl)) ?_ ?_
            · refine HasType.app (HasType.app (HasType.app
                (HasType.const (.prodIntro (.lolli .unit (cleanTy τ)) (.lolli .unit (cleanTy τ))
                  (.prod (cleanTy τ) (cleanTy τ))))
                (HasType.lam ⟨4, .prod (cleanTy τ) (cleanTy τ)⟩ (HasType.lam ⟨2, .unit⟩
                  (HasType.app (HasType.const (.fst (cleanTy τ) (cleanTy τ)))
                    (HasType.var ⟨4, .prod (cleanTy τ) (cleanTy τ)⟩) (disjFV_of_closed_left rfl))))
                (disjFV_of_closed_left rfl))
                (HasType.lam ⟨4, .prod (cleanTy τ) (cleanTy τ)⟩ (HasType.lam ⟨3, .unit⟩
                  (HasType.app (HasType.const (.snd (cleanTy τ) (cleanTy τ)))
                    (HasType.var ⟨4, .prod (cleanTy τ) (cleanTy τ)⟩) (disjFV_of_closed_left rfl))))
                (disjFV_of_closed_left (by simp [freeVarOccurrences])))
                (HasType.var ⟨1, .prod (cleanTy τ) (cleanTy τ)⟩)
                (disjFV_of_closed_left (by simp [freeVarOccurrences]))
            · intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              subst hv1; cases hv2
          · simp [freeVarOccurrences]
        · simp only [hρ, beq_self_eq_true, beq_false_of_ne hσ, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, cleanTy, beq_false_of_ne hτ]
          constructor
          · refine HasType.lam ⟨0, .sum .unit (cleanTy σ)⟩
              (HasType.lam ⟨1, .prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))⟩ ?_)
            refine HasType.app (HasType.app (HasType.const (.sumElim .unit (cleanTy σ) (cleanTy τ)))
              (HasType.var ⟨0, .sum .unit (cleanTy σ)⟩) (disjFV_of_closed_left rfl)) ?_ ?_
            · refine HasType.app (HasType.app (HasType.app
                (HasType.const (.prodIntro (.lolli .unit (cleanTy τ)) (.lolli (cleanTy σ) (cleanTy τ))
                  (.prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ)))))
                (HasType.lam ⟨3, .prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))⟩ (HasType.lam ⟨2, .unit⟩
                  (HasType.app (HasType.const (.fst (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))))
                    (HasType.var _) (disjFV_of_closed_left rfl))))
                (disjFV_of_closed_left rfl))
                (HasType.lam ⟨3, .prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))⟩
                  (HasType.app (HasType.const (.snd (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))))
                    (HasType.var _) (disjFV_of_closed_left rfl)))
                (disjFV_of_closed_left (by simp [freeVarOccurrences])))
                (HasType.var ⟨1, .prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))⟩)
                (disjFV_of_closed_left (by simp [freeVarOccurrences]))
            · intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              subst hv1; cases hv2
          · simp [freeVarOccurrences]
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hσ, beq_self_eq_true, beq_false_of_ne hρ, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, cleanTy, beq_false_of_ne hτ]
          constructor
          · refine HasType.lam ⟨0, .sum (cleanTy ρ) .unit⟩
              (HasType.lam ⟨1, .prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)⟩ ?_)
            refine HasType.app (HasType.app (HasType.const (.sumElim (cleanTy ρ) .unit (cleanTy τ)))
              (HasType.var ⟨0, .sum (cleanTy ρ) .unit⟩) (disjFV_of_closed_left rfl)) ?_ ?_
            · refine HasType.app (HasType.app (HasType.app
                (HasType.const (.prodIntro (.lolli (cleanTy ρ) (cleanTy τ)) (.lolli .unit (cleanTy τ))
                  (.prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ))))
                (HasType.lam ⟨3, .prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)⟩
                  (HasType.app (HasType.const (.fst (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)))
                    (HasType.var _) (disjFV_of_closed_left rfl)))
                (disjFV_of_closed_left rfl))
                (HasType.lam ⟨3, .prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)⟩ (HasType.lam ⟨2, .unit⟩
                  (HasType.app (HasType.const (.snd (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)))
                    (HasType.var _) (disjFV_of_closed_left rfl))))
                (disjFV_of_closed_left (by simp [freeVarOccurrences])))
                (HasType.var ⟨1, .prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)⟩)
                (disjFV_of_closed_left (by simp [freeVarOccurrences]))
            · intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              subst hv1; cases hv2
          · simp [freeVarOccurrences]
        · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, beq_false_of_ne hτ,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, cleanTy]
          exact ⟨HasType.const (.sumElim (cleanTy ρ) (cleanTy σ) (cleanTy τ)), rfl⟩

private theorem restoreUnitIteratorArg_sound {step : Term} {τ : Ty}
    (ht : HasType step (.lolli .diamond (.lolli τ τ)))
    (hclosed : freeVarOccurrences step = []) :
    HasType (restoreUnitIteratorArg step) (.lolli .diamond (.lolli .unit (.lolli τ τ))) ∧
    freeVarOccurrences (restoreUnitIteratorArg step) = [] := by
  unfold restoreUnitIteratorArg
  constructor
  · refine HasType.lam _ (HasType.lam _ ?_)
    exact HasType.app ht (HasType.var _) (disjFV_of_closed_left hclosed)
  · simp [freeVarOccurrences, hclosed]

private theorem cleanTerm_of_hasType {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    HasType (cleanTerm r) (cleanTy ρ) ∧
    (∀ v ∈ freeVarOccurrences (cleanTerm r),
      ∃ x ∈ freeVarOccurrences r, cleanTy x.ty ≠ .unit ∧ v = cleanVar x) := by
  induction ht with
  | var x =>
    have hinf : inferType (.var x) = some x.ty := rfl
    simp only [cleanTerm, hinf]
    by_cases hu : cleanTy x.ty = .unit
    · simp only [hu, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨HasType.var (cleanVar x), fun v hv => ?_⟩
      simp only [freeVarOccurrences, List.mem_singleton] at hv
      exact ⟨x, by simp [freeVarOccurrences], hu, hv⟩
  | const c =>
    have hinf : inferType (.const c) = some c.ty := rfl
    simp only [cleanTerm, hinf]
    by_cases hu : cleanTy c.ty = .unit
    · simp only [hu, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨htc, hfvc⟩ := cleanConst_sound c
      exact ⟨htc, fun v hv => by rw [hfvc] at hv; cases hv⟩
  | @lam x body σ hbody ih =>
    have hinf : inferType (.lam x body) = some (.lolli x.ty σ) :=
      inferType_of_weaklyTyped (weaklyTyped_of_hasType (HasType.lam x hbody))
    simp only [cleanTerm, hinf]
    by_cases hu : cleanTy (.lolli x.ty σ) = .unit
    · simp only [hu, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · have hσ : cleanTy σ ≠ .unit := fun h => hu ((cleanTy_lolli_eq_unit_iff _ _).mpr h)
      simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hx : cleanTy x.ty = .unit
      · simp only [hx, beq_self_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli x.ty σ) = cleanTy σ := by
          simp [cleanTy, hx, beq_false_of_ne hσ]
        rw [hty]
        refine ⟨ih.1, fun v hv => ?_⟩
        obtain ⟨y, hy, hyu, rfl⟩ := ih.2 v hv
        have hyx : y ≠ x := fun h => hyu (h ▸ hx)
        exact ⟨y, by simp [freeVarOccurrences, hy, hyx], hyu, rfl⟩
      · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli x.ty σ) = .lolli (cleanTy x.ty) (cleanTy σ) := by
          simp [cleanTy, beq_false_of_ne hx, beq_false_of_ne hσ]
        rw [hty]
        refine ⟨HasType.lam (cleanVar x) ih.1, fun v hv => ?_⟩
        simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne, ne_eq] at hv
        obtain ⟨y, hy, hyu, rfl⟩ := ih.2 v hv.1
        have hyx : y ≠ x := fun h => hv.2 (congrArg cleanVar h)
        exact ⟨y, by simp [freeVarOccurrences, hy, hyx], hyu, rfl⟩
  | @app r s ρ σ hr hs hdisj ihr ihs =>
    have hinf : inferType (.app r s) = some σ :=
      inferType_of_weaklyTyped (weaklyTyped_of_hasType (HasType.app hr hs hdisj))
    have hinfs : inferType s = some ρ := inferType_of_weaklyTyped (weaklyTyped_of_hasType hs)
    simp only [cleanTerm, hinf, hinfs]
    by_cases hσ : cleanTy σ = .unit
    · simp only [hσ, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte]
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli ρ σ) = cleanTy σ := by
          simp [cleanTy, hρ, beq_false_of_ne hσ]
        refine ⟨hty ▸ ihr.1, fun v hv => ?_⟩
        obtain ⟨x, hx, hxu, rfl⟩ := ihr.2 v hv
        exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩
      · simp only [beq_false_of_ne hρ, Bool.false_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli ρ σ) = .lolli (cleanTy ρ) (cleanTy σ) := by
          simp [cleanTy, beq_false_of_ne hρ, beq_false_of_ne hσ]
        have hdisj' : DisjointFV (cleanTerm r) (cleanTerm s) := by
          intro v hv1 hv2
          obtain ⟨x1, hx1, _, rfl⟩ := ihr.2 v hv1
          obtain ⟨x2, hx2, _, heq⟩ := ihs.2 (cleanVar x1) hv2
          have hx12 : x1 = x2 := cleanVar_injective heq
          subst hx12
          exact hdisj x1 hx1 hx2
        refine ⟨HasType.app (hty ▸ ihr.1) ihs.1 hdisj', fun v hv => ?_⟩
        simp only [freeVarOccurrences, List.mem_append] at hv
        cases hv with
        | inl h1 =>
          obtain ⟨x, hx, hxu, rfl⟩ := ihr.2 v h1
          exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩
        | inr h2 =>
          obtain ⟨x, hx, hxu, rfl⟩ := ihs.2 v h2
          exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩
  | @iter r s ρ τ hr hs hclosed ihr ihs =>
    have hinf : inferType (.iter r s) = some (.lolli τ τ) :=
      inferType_of_weaklyTyped (weaklyTyped_of_hasType (HasType.iter hr hs hclosed))
    have hinfr : inferType r = some (.list ρ) := inferType_of_weaklyTyped (weaklyTyped_of_hasType hr)
    simp only [cleanTerm, hinf, hinfr]
    by_cases hτ : cleanTy (.lolli τ τ) = .unit
    · simp only [hτ, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · have hτ' : cleanTy τ ≠ .unit := fun h => hτ ((cleanTy_lolli_eq_unit_iff _ _).mpr h)
      simp only [beq_false_of_ne hτ, Bool.false_eq_true, ↓reduceIte]
      have hs_closed : freeVarOccurrences (cleanTerm s) = [] := by
        cases hfv : freeVarOccurrences (cleanTerm s) with
        | nil => rfl
        | cons v _ =>
          obtain ⟨x, hx, _, _⟩ := ihs.2 v (by rw [hfv]; simp)
          rw [hclosed] at hx; cases hx
      have hty_res : cleanTy (.lolli τ τ) = .lolli (cleanTy τ) (cleanTy τ) := by
        simp [cleanTy, beq_false_of_ne hτ']
      rw [hty_res]
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte]
        have hs_ty : cleanTy (.lolli .diamond (.lolli ρ (.lolli τ τ))) =
            .lolli .diamond (.lolli (cleanTy τ) (cleanTy τ)) := by
          simp [cleanTy, hρ, beq_false_of_ne hτ']
        obtain ⟨hstep_t, hstep_cl⟩ := restoreUnitIteratorArg_sound (hs_ty ▸ ihs.1) hs_closed
        have hr_ty : HasType (cleanTerm r) (.list .unit) := by
          have : cleanTy (.list ρ) = .list .unit := by simp [cleanTy, hρ]
          exact this ▸ ihr.1
        refine ⟨HasType.iter hr_ty hstep_t hstep_cl, fun v hv => ?_⟩
        simp only [freeVarOccurrences, hstep_cl, List.append_nil] at hv
        obtain ⟨x, hx, hxu, rfl⟩ := ihr.2 v hv
        exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩
      · simp only [beq_false_of_ne hρ, Bool.false_eq_true, ↓reduceIte]
        have hs_ty : cleanTy (.lolli .diamond (.lolli ρ (.lolli τ τ))) =
            .lolli .diamond (.lolli (cleanTy ρ) (.lolli (cleanTy τ) (cleanTy τ))) := by
          simp [cleanTy, beq_false_of_ne hρ, beq_false_of_ne hτ']
        have hr_ty : HasType (cleanTerm r) (.list (cleanTy ρ)) := ihr.1
        refine ⟨HasType.iter hr_ty (hs_ty ▸ ihs.1) hs_closed, fun v hv => ?_⟩
        simp only [freeVarOccurrences, hs_closed, List.append_nil] at hv
        obtain ⟨x, hx, hxu, rfl⟩ := ihr.2 v hv
        exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩

/-! ## Part 3: Core axiom extraction soundness -/

private theorem cleanTerm_of_weaklyTyped_unit {r : Term} {ρ : Ty}
    (hw : WeaklyTyped r ρ) (hunit : cleanTy ρ = .unit) :
    cleanTerm r = .const .eps := by
  unfold cleanTerm
  rw [inferType_of_weaklyTyped hw]
  simp [hunit]

private theorem cleanTerm_var_eq (x : Var) :
    cleanTerm (.var x) =
      if cleanTy x.ty == .unit then .const .eps else .var (cleanVar x) := by
  conv_lhs => unfold cleanTerm
  rfl

private theorem cleanTerm_lam_eq {x : Var} {body : Term} {σ : Ty}
    (hw : WeaklyTyped (.lam x body) (.lolli x.ty σ)) :
    cleanTerm (.lam x body) =
      if cleanTy (.lolli x.ty σ) == .unit then .const .eps
      else if cleanTy x.ty == .unit then cleanTerm body
      else .lam (cleanVar x) (cleanTerm body) := by
  conv_lhs => unfold cleanTerm
  rw [inferType_of_weaklyTyped hw]

private theorem cleanTerm_app_eq {t s : Term} {ρ σ : Ty}
    (hwt : WeaklyTyped t (.lolli ρ σ)) (hws : WeaklyTyped s ρ) :
    cleanTerm (.app t s) =
      if cleanTy σ == .unit then .const .eps
      else if cleanTy ρ == .unit then cleanTerm t
      else .app (cleanTerm t) (cleanTerm s) := by
  conv_lhs => unfold cleanTerm
  rw [inferType_of_weaklyTyped (WeaklyTyped.app hwt hws)]
  dsimp only
  rw [inferType_of_weaklyTyped hws]

private theorem cleanTerm_iter_eq {t s : Term} {ρ τ : Ty}
    (hwt : WeaklyTyped t (.list ρ))
    (hws : WeaklyTyped s (.lolli .diamond (.lolli ρ (.lolli τ τ)))) :
    cleanTerm (.iter t s) =
      if cleanTy (.lolli τ τ) == .unit then .const .eps
      else .iter (cleanTerm t)
        (if cleanTy ρ == .unit then restoreUnitIteratorArg (cleanTerm s) else cleanTerm s) := by
  conv_lhs => unfold cleanTerm
  rw [inferType_of_weaklyTyped (WeaklyTyped.iter hwt hws)]
  dsimp only
  rw [inferType_of_weaklyTyped hwt]

private theorem extractAxiom_sound (c : CoreAxiom) (hc : c.IsValid) :
    WeaklyTyped (extractAxiom c) (tau c.formula) ∧
    freeVarOccurrences (extractAxiom c) = [] ∧
    HasType (cleanTerm (extractAxiom c)) (tauClean c.formula) ∧
    freeVarOccurrences (cleanTerm (extractAxiom c)) = [] := by
  have from_hasType : ∀ {t : Term} {ρ : Ty},
      HasType t ρ → freeVarOccurrences t = [] →
      WeaklyTyped t ρ ∧ freeVarOccurrences t = [] ∧
      HasType (cleanTerm t) (cleanTy ρ) ∧ freeVarOccurrences (cleanTerm t) = [] := by
    intro t ρ ht hcl
    obtain ⟨htc, hfvc⟩ := cleanTerm_of_hasType ht
    have hcl' : freeVarOccurrences (cleanTerm t) = [] := by
      cases h : freeVarOccurrences (cleanTerm t) with
      | nil => rfl
      | cons v _ =>
        obtain ⟨x, hx, _, _⟩ := hfvc v (by rw [h]; simp)
        rw [hcl] at hx; cases hx
    exact ⟨weaklyTyped_of_hasType ht, hcl, htc, hcl'⟩
  have from_harrop : ∀ {ρ : Ty}, cleanTy ρ = .unit →
      WeaklyTyped (dummyTerm ρ) ρ ∧ freeVarOccurrences (dummyTerm ρ) = [] ∧
      HasType (cleanTerm (dummyTerm ρ)) (cleanTy ρ) ∧
      freeVarOccurrences (cleanTerm (dummyTerm ρ)) = [] := by
    intro ρ hunit
    obtain ⟨hw, hcl⟩ := dummyTerm_props ρ
    have hct := cleanTerm_of_weaklyTyped_unit hw hunit
    rw [hct, hunit]
    exact ⟨hw, hcl hunit, HasType.const .eps, rfl⟩
  cases c with
  | ax3 A B C =>
    exact from_hasType (HasType.const (.prodIntro (tau A) (tau B) (tau C))) rfl
  | ax4_left A₀ A₁ =>
    exact from_hasType (HasType.const (.fst (tau A₀) (tau A₁))) rfl
  | ax4_right A₀ A₁ =>
    exact from_hasType (HasType.const (.snd (tau A₀) (tau A₁))) rfl
  | ax5 A B =>
    exact from_hasType (HasType.const (.tensorIntro (tau A) (tau B))) rfl
  | ax6 A B C =>
    exact from_hasType (HasType.const (.tensorElim (tau A) (tau B) (tau C))) rfl
  | ax7_left A₀ A₁ =>
    exact from_hasType (HasType.const (.inl (tau A₀) (tau A₁))) rfl
  | ax7_right A₀ A₁ =>
    exact from_hasType (HasType.const (.inr (tau A₀) (tau A₁))) rfl
  | ax8 A B C =>
    refine from_hasType ?_ (by simp [extractAxiom, freeVarOccurrences])
    refine HasType.lam ⟨0, .prod (.lolli (tau A) (tau C)) (.lolli (tau B) (tau C))⟩
      (HasType.lam ⟨1, .sum (tau A) (tau B)⟩ ?_)
    refine HasType.app (HasType.app (HasType.const (.sumElim (tau A) (tau B) (tau C)))
      (HasType.var ⟨1, .sum (tau A) (tau B)⟩) (disjFV_of_closed_left rfl))
      (HasType.var ⟨0, .prod (.lolli (tau A) (tau C)) (.lolli (tau B) (tau C))⟩) ?_
    intro v hv1 hv2
    simp [freeVarOccurrences] at hv1 hv2
    subst hv1; cases hv2
  | ax9 x A =>
    exact from_hasType (idTerm_hasType (tau A)).1 (idTerm_hasType (tau A)).2
  | ax10 x A B =>
    refine from_hasType ?_ (by simp [extractAxiom, freeVarOccurrences])
    refine HasType.lam ⟨0, tau A⟩ (HasType.lam ⟨1, .lolli (tau A) (tau B)⟩ ?_)
    refine HasType.app (HasType.var _) (HasType.var _) ?_
    intro v hv1 hv2
    simp [freeVarOccurrences] at hv1 hv2
    subst hv1; cases hv2
  | ax11 P rs =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.bot, Formula.eqForm, tau, cleanTy])
  | ax12_refl ρ r =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax12_symm ρ r s =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax12_trans ρ r s t =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax13 ρ r r' =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax14 ρ σ f g x y =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax15 P xs ys =>
    refine from_harrop ?_
    simp only [CoreAxiom.formula]
    rw [tau_eqChainImp]
    simp [tau, cleanTy]
  | ax16 ρ x y =>
    refine from_hasType ?_ (by simp [extractAxiom, Term.idTerm, freeVarOccurrences])
    exact HasType.lam ⟨1, .unit⟩ (idTerm_hasType ρ).1
  | ax17 x =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax18 ρ σ x f g =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax19 ρ σ z z' =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax20_imp ρ σ x f =>
    exact from_hasType (idTerm_hasType (.lolli ρ σ)).1 (idTerm_hasType (.lolli ρ σ)).2
  | ax20_mpr ρ σ x f =>
    exact from_hasType (idTerm_hasType (.lolli ρ σ)).1 (idTerm_hasType (.lolli ρ σ)).2
  | ax21_imp ρ σ z =>
    exact from_hasType (idTerm_hasType (.prod ρ σ)).1 (idTerm_hasType (.prod ρ σ)).2
  | ax21_mpr ρ σ z =>
    exact from_hasType (idTerm_hasType (.prod ρ σ)).1 (idTerm_hasType (.prod ρ σ)).2
  | ax22 c =>
    exact from_hasType (HasType.const c) rfl
  | ax23 ρ σ x y z A =>
    simp only [extractAxiom, CoreAxiom.formula, tau, tauClean, tau_substFormula']
    refine from_hasType ?_ (by simp [freeVarOccurrences])
    refine HasType.lam ⟨0, .lolli ρ (.lolli σ (tau A))⟩ (HasType.lam ⟨1, .tensor ρ σ⟩ ?_)
    refine HasType.app (HasType.app (HasType.const (.tensorElim ρ σ (tau A)))
      (HasType.var ⟨1, .tensor ρ σ⟩) (disjFV_of_closed_left rfl))
      (HasType.var ⟨0, .lolli ρ (.lolli σ (tau A))⟩) ?_
    intro v hv1 hv2
    simp [freeVarOccurrences] at hv1 hv2
    subst hv1; cases hv2
  | ax24 ρ σ x y z A =>
    simp only [extractAxiom, CoreAxiom.formula, tau, tauClean, tau_substFormula']
    refine from_hasType ?_ (by simp [freeVarOccurrences])
    refine HasType.lam ⟨0, .prod (.lolli ρ (tau A)) (.lolli σ (tau A))⟩
      (HasType.lam ⟨1, .sum ρ σ⟩ ?_)
    refine HasType.app (HasType.app (HasType.const (.sumElim ρ σ (tau A)))
      (HasType.var ⟨1, .sum ρ σ⟩) (disjFV_of_closed_left rfl))
      (HasType.var ⟨0, .prod (.lolli ρ (tau A)) (.lolli σ (tau A))⟩) ?_
    intro v hv1 hv2
    simp [freeVarOccurrences] at hv1 hv2
    subst hv1; cases hv2
  | ax25 ρ x A =>
    have hharrop : tauClean A = .unit := hc.1.2
    refine from_harrop ?_
    simp only [CoreAxiom.formula, tau]
    exact (cleanTy_lolli_eq_unit_iff _ _).mpr hharrop

/-! ## Part 4: Context disjointness, free assumption variables, and weak typing -/

private theorem derives_disjointCtx {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) : DisjointProofCtx Δ Γ := by
  induction hd with
  | assumption _ _ _ _ hdisj _ _ => exact hdisj
  | axiomRule _ _ _ hdisj _ _ => exact hdisj
  | impIntro hunion _ ih =>
    intro u hu v hv
    exact ih u hu v ((hunion.2.2 v).mpr (Or.inl hv))
  | impElim hunion _ _ ih1 ih2 =>
    intro u hu v hv
    cases (hunion.2.2 v).mp hv with
    | inl h1 => exact ih1 u hu v h1
    | inr h2 => exact ih2 u hu v h2
  | allIntro _ _ _ ih => exact ih
  | allElim _ _ _ ih => exact ih
  | passification hunΓ hunΔ _ _ ih =>
    intro x hx y hy
    cases (hunΔ.2.2 x).mp hx with
    | inl hΔ => exact ih x hΔ y ((hunΓ.2.2 y).mpr (Or.inr hy))
    | inr hu =>
      simp only [List.mem_singleton] at hu
      subst hu
      exact hunΓ.1 x (by simp) y hy
  | contraction _ _ hunΔ _ _ ih =>
    intro x hx y hy
    exact ih x ((hunΔ.2.2 x).mpr (Or.inr hx)) y hy
  | @listInd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihN _ => exact ihN

private def freeAssumpVars : ProofTerm → List AssumpVar
  | .assump w => [w]
  | .ax _ => []
  | .lamAssump w body => (freeAssumpVars body).filter (· != w)
  | .lamTerm _ body => freeAssumpVars body
  | .appProof M₁ M₂ => freeAssumpVars M₁ ++ freeAssumpVars M₂
  | .appTerm M₁ _ => freeAssumpVars M₁
  | .ind N M₁ => freeAssumpVars N ++ freeAssumpVars M₁

private theorem freeAssumpVars_subst (M : ProofTerm) (u v : AssumpVar) :
    ∀ w ∈ freeAssumpVars (substAssumpProof M u v),
      (w ∈ freeAssumpVars M ∧ w ≠ u) ∨ w = v := by
  induction M with
  | assump z =>
    intro w hw
    simp only [substAssumpProof] at hw
    by_cases hzu : z = u
    · simp only [hzu, beq_self_eq_true, ↓reduceIte, freeAssumpVars, List.mem_singleton] at hw
      exact Or.inr hw
    · simp only [beq_false_of_ne hzu, Bool.false_eq_true, ↓reduceIte, freeAssumpVars,
        List.mem_singleton] at hw
      subst hw
      exact Or.inl ⟨by simp [freeAssumpVars], hzu⟩
  | ax _ => intro w hw; cases hw
  | lamAssump z body ih =>
    intro w hw
    simp only [substAssumpProof] at hw
    by_cases hzu : z = u
    · simp only [hzu, beq_self_eq_true, ↓reduceIte, freeAssumpVars, List.mem_filter,
        bne_iff_ne, ne_eq] at hw
      exact Or.inl ⟨by simp [freeAssumpVars, hzu, hw.1, hw.2], hw.2⟩
    · simp only [beq_false_of_ne hzu, Bool.false_eq_true, ↓reduceIte, freeAssumpVars,
        List.mem_filter, bne_iff_ne, ne_eq] at hw
      cases ih w hw.1 with
      | inl h => exact Or.inl ⟨by simp [freeAssumpVars, h.1, hw.2], h.2⟩
      | inr h => exact Or.inr h
  | lamTerm _ body ih => exact ih
  | appProof M₁ M₂ ih1 ih2 =>
    intro w hw
    simp only [substAssumpProof, freeAssumpVars, List.mem_append] at hw ⊢
    cases hw with
    | inl h1 =>
      cases ih1 w h1 with
      | inl h => exact Or.inl ⟨Or.inl h.1, h.2⟩
      | inr h => exact Or.inr h
    | inr h2 =>
      cases ih2 w h2 with
      | inl h => exact Or.inl ⟨Or.inr h.1, h.2⟩
      | inr h => exact Or.inr h
  | appTerm M₁ _ ih => exact ih
  | ind N M₁ ihN ihM =>
    intro w hw
    simp only [substAssumpProof, freeAssumpVars, List.mem_append] at hw ⊢
    cases hw with
    | inl h1 =>
      cases ihN w h1 with
      | inl h => exact Or.inl ⟨Or.inl h.1, h.2⟩
      | inr h => exact Or.inr h
    | inr h2 =>
      cases ihM w h2 with
      | inl h => exact Or.inl ⟨Or.inr h.1, h.2⟩
      | inr h => exact Or.inr h

private theorem derives_freeAssumpVars {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    ∀ w ∈ freeAssumpVars M, w ∈ Δ ∨ w ∈ Γ := by
  induction hd with
  | assumption Δ Γ Γ' u _ hunion _ =>
    intro w hw
    simp only [freeAssumpVars, List.mem_singleton] at hw
    subst hw
    exact Or.inr ((hunion.2.2 w).mpr (Or.inr (by simp)))
  | axiomRule _ _ _ _ _ _ =>
    intro w hw; cases hw
  | @impIntro Δ Γ Γ' u M B hunion _ ih =>
    intro w hw
    simp only [freeAssumpVars, List.mem_filter, bne_iff_ne, ne_eq] at hw
    cases ih w hw.1 with
    | inl hΔ => exact Or.inl hΔ
    | inr hΓ' =>
      cases (hunion.2.2 w).mp hΓ' with
      | inl hΓ => exact Or.inr hΓ
      | inr hu =>
        simp only [List.mem_singleton] at hu
        exact absurd hu hw.2
  | impElim hunion _ _ ih1 ih2 =>
    intro w hw
    simp only [freeAssumpVars, List.mem_append] at hw
    cases hw with
    | inl h1 =>
      cases ih1 w h1 with
      | inl hΔ => exact Or.inl hΔ
      | inr hΓ1 => exact Or.inr ((hunion.2.2 w).mpr (Or.inl hΓ1))
    | inr h2 =>
      cases ih2 w h2 with
      | inl hΔ => exact Or.inl hΔ
      | inr hΓ2 => exact Or.inr ((hunion.2.2 w).mpr (Or.inr hΓ2))
  | allIntro _ _ _ ih => exact ih
  | allElim _ _ _ ih => exact ih
  | passification hunΓ hunΔ _ _ ih =>
    intro w hw
    cases ih w hw with
    | inl hΔ => exact Or.inl ((hunΔ.2.2 w).mpr (Or.inl hΔ))
    | inr hΓ' =>
      cases (hunΓ.2.2 w).mp hΓ' with
      | inl hu => exact Or.inl ((hunΔ.2.2 w).mpr (Or.inr hu))
      | inr hΓ => exact Or.inr hΓ
  | @contraction Δ Δ' Γ Γ' u v M B _ _ hunΔ hunΓ _ ih =>
    intro w hw
    cases freeAssumpVars_subst M u v w hw with
    | inl h =>
      cases ih w h.1 with
      | inl hΔ' =>
        cases (hunΔ.2.2 w).mp hΔ' with
        | inl hu =>
          simp only [List.mem_singleton] at hu
          exact absurd hu h.2
        | inr hΔ => exact Or.inl hΔ
      | inr hΓ' => exact Or.inr hΓ'
    | inr hv =>
      subst hv
      exact Or.inr ((hunΓ.2.2 w).mpr (Or.inl (by simp)))
  | @listInd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihN ihM =>
    intro w hw
    simp only [freeAssumpVars, List.mem_append] at hw
    cases hw with
    | inl h1 => exact ihN w h1
    | inr h2 =>
      cases ihM w h2 with
      | inl hΔ => exact Or.inl hΔ
      | inr hnil => cases hnil

private def AllAxiomsValid : ProofTerm → Prop
  | .assump _ => True
  | .ax c => c.IsValid
  | .lamAssump _ body => AllAxiomsValid body
  | .lamTerm _ body => AllAxiomsValid body
  | .appProof M₁ M₂ => AllAxiomsValid M₁ ∧ AllAxiomsValid M₂
  | .appTerm M₁ _ => AllAxiomsValid M₁
  | .ind N M₁ => AllAxiomsValid N ∧ AllAxiomsValid M₁

private theorem allAxiomsValid_subst (M : ProofTerm) (u v : AssumpVar) (hv : AllAxiomsValid M) :
    AllAxiomsValid (substAssumpProof M u v) := by
  induction M with
  | assump z =>
    simp only [substAssumpProof]; split <;> trivial
  | ax _ => exact hv
  | lamAssump z body ih =>
    simp only [substAssumpProof]; split
    · exact hv
    · exact ih hv
  | lamTerm _ _ ih => exact ih hv
  | appProof _ _ ih1 ih2 => exact ⟨ih1 hv.1, ih2 hv.2⟩
  | appTerm _ _ ih => exact ih hv
  | ind _ _ ih1 ih2 => exact ⟨ih1 hv.1, ih2 hv.2⟩

private theorem derives_allAxiomsValid {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) : AllAxiomsValid M := by
  induction hd with
  | assumption _ _ _ _ _ _ _ => trivial
  | axiomRule _ _ _ _ _ hval => exact hval
  | impIntro _ _ ih => exact ih
  | impElim _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | allIntro _ _ _ ih => exact ih
  | allElim _ _ _ ih => exact ih
  | passification _ _ _ _ ih => exact ih
  | contraction _ _ _ _ _ ih => exact allAxiomsValid_subst _ _ _ ih
  | @listInd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihN ihM => exact ⟨ihN, ihM⟩

private theorem extractProof_fv_in_freeAssumpVars_of_valid {M : ProofTerm} (hv : AllAxiomsValid M) :
    ∀ x ∈ freeVarOccurrences (extractProof M), ∃ w ∈ freeAssumpVars M, x = assumpRealizerVar w := by
  induction M with
  | assump w =>
    intro x hx
    simp only [extractProof, freeVarOccurrences, List.mem_singleton] at hx
    exact ⟨w, by simp [freeAssumpVars], hx⟩
  | ax c =>
    intro x hx
    simp only [extractProof] at hx
    rw [(extractAxiom_sound c hv).2.1] at hx
    cases hx
  | lamAssump w body ih =>
    intro x hx
    simp only [extractProof, freeVarOccurrences, List.mem_filter, bne_iff_ne, ne_eq] at hx
    obtain ⟨z, hz, rfl⟩ := ih hv x hx.1
    have hzw : z ≠ w := fun heq => hx.2 (congrArg assumpRealizerVar heq)
    exact ⟨z, by simp [freeAssumpVars, hz, hzw], rfl⟩
  | lamTerm _ _ ih => exact ih hv
  | appProof M₁ M₂ ih1 ih2 =>
    intro x hx
    simp only [extractProof, freeVarOccurrences, List.mem_append] at hx
    cases hx with
    | inl h1 =>
      obtain ⟨z, hz, rfl⟩ := ih1 hv.1 x h1
      exact ⟨z, by simp [freeAssumpVars, hz], rfl⟩
    | inr h2 =>
      obtain ⟨z, hz, rfl⟩ := ih2 hv.2 x h2
      exact ⟨z, by simp [freeAssumpVars, hz], rfl⟩
  | appTerm _ _ ih => exact ih hv
  | ind N M₁ ihN ihM =>
    intro x hx
    simp only [extractProof, freeVarOccurrences, List.mem_append] at hx
    cases hx with
    | inl h1 =>
      obtain ⟨z, hz, rfl⟩ := ihN hv.1 x h1
      exact ⟨z, by simp [freeAssumpVars, hz], rfl⟩
    | inr h2 =>
      obtain ⟨z, hz, rfl⟩ := ihM hv.2 x h2
      exact ⟨z, by simp [freeAssumpVars, hz], rfl⟩

private theorem extractProof_fv_in_freeAssumpVars {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    ∀ x ∈ freeVarOccurrences (extractProof M), ∃ w ∈ freeAssumpVars M, x = assumpRealizerVar w :=
  extractProof_fv_in_freeAssumpVars_of_valid (derives_allAxiomsValid hd)

/-! ## Part 5: `mapAssumpProof`, weak typing, and `extractCleaned` invariance -/

private def mapAssumpProof (σ : AssumpVar → AssumpVar) : ProofTerm → ProofTerm
  | .assump w => .assump (σ w)
  | .ax c => .ax c
  | .lamAssump w body => .lamAssump w (mapAssumpProof (fun z => if z == w then w else σ z) body)
  | .lamTerm x body => .lamTerm x (mapAssumpProof σ body)
  | .appProof M₁ M₂ => .appProof (mapAssumpProof σ M₁) (mapAssumpProof σ M₂)
  | .appTerm M₁ r => .appTerm (mapAssumpProof σ M₁) r
  | .ind N M₁ => .ind (mapAssumpProof σ N) (mapAssumpProof σ M₁)

private theorem substAssumpProof_eq_map (M : ProofTerm) (u v : AssumpVar) :
    substAssumpProof M u v = mapAssumpProof (fun z => if z == u then v else z) M := by
  have hgen : ∀ (M : ProofTerm) (σ : AssumpVar → AssumpVar),
      (∀ z, σ z = if z == u then v else z) →
      substAssumpProof M u v = mapAssumpProof σ M := by
    intro M
    induction M with
    | assump w =>
      intro σ hσ
      simp only [substAssumpProof, mapAssumpProof, hσ]
      by_cases hwu : w = u <;> simp [hwu]
    | ax _ => intro _ _; rfl
    | lamAssump w body ih =>
      intro σ hσ
      simp only [substAssumpProof, mapAssumpProof]
      by_cases hwu : w = u
      · simp only [hwu, beq_self_eq_true, ↓reduceIte]
        -- On `body`, `fun z => if z == u then u else σ z` is identity!
        have hid : ∀ N : ProofTerm, mapAssumpProof (fun z => z) N = N := by
          intro N
          induction N with
          | assump _ => rfl
          | ax _ => rfl
          | lamAssump z b ihb =>
            simp only [mapAssumpProof]
            have hf : (fun y => if y == z then z else y) = (fun y => y) := by
              funext y; by_cases h : y = z <;> simp [h]
            rw [hf, ihb]
          | lamTerm _ b ihb => simp [mapAssumpProof, ihb]
          | appProof a b iha ihb => simp [mapAssumpProof, iha, ihb]
          | appTerm a _ iha => simp [mapAssumpProof, iha]
          | ind a b iha ihb => simp [mapAssumpProof, iha, ihb]
        have hf : (fun z => if z == u then u else σ z) = (fun z => z) := by
          funext z; rw [hσ]; by_cases h : z = u <;> simp [h]
        rw [hf, hid]
      · simp only [beq_false_of_ne hwu, Bool.false_eq_true, ↓reduceIte]
        congr 1
        refine ih _ fun z => ?_
        rw [hσ]
        by_cases hzw : z = w
        · subst hzw; simp [beq_false_of_ne hwu]
        · simp [beq_false_of_ne hzw]
    | lamTerm x body ih => intro σ hσ; exact congrArg (ProofTerm.lamTerm x) (ih σ hσ)
    | appProof a b iha ihb => intro σ hσ; exact congrArg₂ ProofTerm.appProof (iha σ hσ) (ihb σ hσ)
    | appTerm a r iha => intro σ hσ; exact congrArg (fun t => ProofTerm.appTerm t r) (iha σ hσ)
    | ind a b iha ihb => intro σ hσ; exact congrArg₂ ProofTerm.ind (iha σ hσ) (ihb σ hσ)
  exact hgen M _ fun _ => rfl

private theorem mapAssumpProof_substAssumpProof (M : ProofTerm) (u₀ v₀ : AssumpVar)
    (hnb : v₀ ∉ boundAssumpVars M) (σ : AssumpVar → AssumpVar) (hσv : σ v₀ = v₀) :
    mapAssumpProof σ (substAssumpProof M u₀ v₀) =
    mapAssumpProof (fun z => if z == u₀ then v₀ else σ z) M := by
  induction M generalizing σ with
  | assump w =>
    simp only [substAssumpProof]
    by_cases hwu : w = u₀
    · simp [hwu, mapAssumpProof, hσv]
    · simp [beq_false_of_ne hwu, mapAssumpProof]
  | ax _ => rfl
  | lamAssump w body ih =>
    simp only [boundAssumpVars, List.mem_cons, not_or] at hnb
    obtain ⟨hvw, hnb_body⟩ := hnb
    have hσ'v : (if v₀ == w then w else σ v₀) = v₀ := by
      simp [beq_false_of_ne hvw, hσv]
    simp only [substAssumpProof, mapAssumpProof]
    by_cases hwu : w = u₀
    · simp only [hwu, beq_self_eq_true, ↓reduceIte, mapAssumpProof]
      congr 1
      have hf : (fun z => if z == u₀ then u₀ else σ z) =
          (fun z => if z == u₀ then u₀ else if z == u₀ then v₀ else σ z) := by
        funext z; by_cases h : z = u₀ <;> simp [h]
      rw [hf]
    · simp only [beq_false_of_ne hwu, Bool.false_eq_true, ↓reduceIte, mapAssumpProof]
      congr 1
      rw [ih hnb_body (fun z => if z == w then w else σ z) hσ'v]
      have hf : (fun z => if z == u₀ then v₀ else if z == w then w else σ z) =
          (fun z => if z == w then w else if z == u₀ then v₀ else σ z) := by
        funext z
        by_cases hzw : z = w
        · subst hzw; simp [beq_false_of_ne hwu]
        · by_cases hzu : z = u₀
          · subst hzu; simp [beq_false_of_ne hzw]
          · simp [beq_false_of_ne hzw, beq_false_of_ne hzu]
      rw [hf]
  | lamTerm x body ih => exact congrArg (ProofTerm.lamTerm x) (ih hnb σ hσv)
  | appProof a b iha ihb =>
    simp only [boundAssumpVars, List.mem_append, not_or] at hnb
    exact congrArg₂ ProofTerm.appProof (iha hnb.1 σ hσv) (ihb hnb.2 σ hσv)
  | appTerm a r iha => exact congrArg (fun t => ProofTerm.appTerm t r) (iha hnb σ hσv)
  | ind a b iha ihb =>
    simp only [boundAssumpVars, List.mem_append, not_or] at hnb
    exact congrArg₂ ProofTerm.ind (iha hnb.1 σ hσv) (ihb hnb.2 σ hσv)

private theorem weaklyTyped_mapAssumpProof {M : ProofTerm} {ρ : Ty}
    (hw : WeaklyTyped (extractProof M) ρ)
    (σ : AssumpVar → AssumpVar) (hσ : ∀ w, (σ w).formula = w.formula) :
    WeaklyTyped (extractProof (mapAssumpProof σ M)) ρ := by
  induction M generalizing ρ σ with
  | assump w =>
    cases hw
    simp only [mapAssumpProof, extractProof, assumpRealizerVar]
    rw [← hσ w]
    exact WeaklyTyped.var (assumpRealizerVar (σ w))
  | ax _ => exact hw
  | lamAssump w body ih =>
    cases hw with
    | lam _ hbody =>
      refine WeaklyTyped.lam (assumpRealizerVar w) (ih hbody _ fun z => ?_)
      by_cases hzw : z = w <;> simp [hzw, hσ]
  | lamTerm _ body ih => exact ih hw σ hσ
  | appProof a b iha ihb =>
    cases hw with
    | app ha hb => exact WeaklyTyped.app (iha ha σ hσ) (ihb hb σ hσ)
  | appTerm a _ iha => exact iha hw σ hσ
  | ind a b iha ihb =>
    cases hw with
    | iter ha hb => exact WeaklyTyped.iter (iha ha σ hσ) (ihb hb σ hσ)

private theorem derives_weaklyTyped {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    WeaklyTyped (extractProof M) (tau A) := by
  induction hd with
  | assumption _ _ _ u _ _ _ => exact WeaklyTyped.var (assumpRealizerVar u)
  | axiomRule _ _ c _ _ hval => exact (extractAxiom_sound c hval).1
  | impIntro _ _ ih => exact WeaklyTyped.lam _ ih
  | impElim _ _ _ ih1 ih2 => exact WeaklyTyped.app ih1 ih2
  | allIntro _ _ _ ih => exact ih
  | allElim r _ _ ih =>
    simp only [extractProof, tau_substFormula']
    exact ih
  | passification _ _ _ _ ih => exact ih
  | @contraction _ _ _ _ u v M B huv _ _ _ _ ih =>
    rw [substAssumpProof_eq_map]
    refine weaklyTyped_mapAssumpProof ih _ fun z => ?_
    by_cases hzu : z = u
    · subst hzu; simp [huv]
    · simp [beq_false_of_ne hzu]
  | listInd τ t p x l A _ _ _ _ _ _ _ _ _ _ _ ihN ihM =>
    simp only [extractProof, tau, indStepFormula, tau_substFormula'] at ihN ihM ⊢
    exact WeaklyTyped.iter ihN ihM

private theorem extractCleaned_mapAssumpProof {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    ∀ (σ : AssumpVar → AssumpVar),
      (∀ w, (σ w).formula = w.formula) →
      (∀ w ∈ Γ, σ w = w) →
      extractCleaned (mapAssumpProof σ M) = extractCleaned M := by
  induction hd with
  | @assumption Δ Γ Γ' u _ hunion _ =>
    intro σ _ hfix
    have hu : u ∈ Γ' := (hunion.2.2 u).mpr (Or.inr (by simp))
    simp [mapAssumpProof, hfix u hu]
  | axiomRule _ _ _ _ _ _ =>
    intro _ _ _; rfl
  | @impIntro Δ Γ Γ' u M B hunion hdM ih =>
    intro σ hty hfix
    have hwM : WeaklyTyped (extractProof M) (tau B) := derives_weaklyTyped hdM
    have hw1 : WeaklyTyped (.lam (assumpRealizerVar u) (extractProof M))
        (.lolli (assumpRealizerVar u).ty (tau B)) := WeaklyTyped.lam _ hwM
    have hσ' : ∀ z, ((fun z => if z == u then u else σ z) z).formula = z.formula := by
      intro z; by_cases h : z = u
      · subst h; simp
      · simp [beq_false_of_ne h, hty]
    have hw2 : WeaklyTyped (.lam (assumpRealizerVar u)
        (extractProof (mapAssumpProof (fun z => if z == u then u else σ z) M)))
        (.lolli (assumpRealizerVar u).ty (tau B)) :=
      WeaklyTyped.lam _ (weaklyTyped_mapAssumpProof hwM _ hσ')
    have hsub : extractCleaned (mapAssumpProof (fun z => if z == u then u else σ z) M) =
        extractCleaned M := by
      refine ih _ hσ' (fun w hw => ?_)
      cases (hunion.2.2 w).mp hw with
      | inl hΓ =>
        by_cases hwu : w = u
        · subst hwu; simp
        · simp [beq_false_of_ne hwu, hfix w hΓ]
      | inr hu => simp only [List.mem_singleton] at hu; subst hu; simp
    simp only [extractCleaned, mapAssumpProof, extractProof] at hsub ⊢
    rw [cleanTerm_lam_eq hw1, cleanTerm_lam_eq hw2, hsub]
  | @impElim Δ Γ₁ Γ₂ Γ M N A B hunion hdM hdN ihM ihN =>
    intro σ hty hfix
    have hwM : WeaklyTyped (extractProof M) (.lolli (tau A) (tau B)) := derives_weaklyTyped hdM
    have hwN : WeaklyTyped (extractProof N) (tau A) := derives_weaklyTyped hdN
    have hwM2 : WeaklyTyped (extractProof (mapAssumpProof σ M)) (.lolli (tau A) (tau B)) :=
      weaklyTyped_mapAssumpProof hwM σ hty
    have hwN2 : WeaklyTyped (extractProof (mapAssumpProof σ N)) (tau A) :=
      weaklyTyped_mapAssumpProof hwN σ hty
    have hfix1 : ∀ w ∈ Γ₁, σ w = w := fun w hw => hfix w ((hunion.2.2 w).mpr (Or.inl hw))
    have hfix2 : ∀ w ∈ Γ₂, σ w = w := fun w hw => hfix w ((hunion.2.2 w).mpr (Or.inr hw))
    have hM := ihM σ hty hfix1
    have hN := ihN σ hty hfix2
    simp only [extractCleaned, mapAssumpProof, extractProof] at hM hN ⊢
    rw [cleanTerm_app_eq hwM hwN, cleanTerm_app_eq hwM2 hwN2, hM, hN]
  | allIntro _ _ _ ih =>
    intro σ hty hfix
    exact ih σ hty hfix
  | allElim _ _ _ ih =>
    intro σ hty hfix
    exact ih σ hty hfix
  | @passification Δ Δ' Γ Γ' u M A _ _ hharrop hdM _ =>
    intro σ hty _
    have hw1 : WeaklyTyped (extractProof M) (tau A) := derives_weaklyTyped hdM
    have hw2 : WeaklyTyped (extractProof (mapAssumpProof σ M)) (tau A) :=
      weaklyTyped_mapAssumpProof hw1 σ hty
    simp only [extractCleaned]
    rw [cleanTerm_of_weaklyTyped_unit hw1 hharrop, cleanTerm_of_weaklyTyped_unit hw2 hharrop]
  | @contraction Δ Δ' Γ Γ' u v M B huv hnb hunΔ hunΓ hdM ih =>
    intro σ hty hfix
    have hv_in : v ∈ Γ' := (hunΓ.2.2 v).mpr (Or.inl (by simp))
    have hσv : σ v = v := hfix v hv_in
    have hdisj : DisjointProofCtx Δ' Γ' := derives_disjointCtx hdM
    have hu_in : u ∈ Δ' := (hunΔ.2.2 u).mpr (Or.inl (by simp))
    rw [mapAssumpProof_substAssumpProof M u v hnb σ hσv, substAssumpProof_eq_map M u v]
    have h1 := ih (fun z => if z == u then v else σ z)
      (fun z => by
        by_cases h : z = u
        · subst h; simp [huv.symm]
        · simp [beq_false_of_ne h, hty])
      (fun w hw => by
        have hwu : w ≠ u := fun heq => hdisj u hu_in w hw (congrArg AssumpVar.id heq.symm)
        simp [beq_false_of_ne hwu, hfix w hw])
    have h2 := ih (fun z => if z == u then v else z)
      (fun z => by
        by_cases h : z = u
        · subst h; simp [huv.symm]
        · simp [beq_false_of_ne h])
      (fun w hw => by
        have hwu : w ≠ u := fun heq => hdisj u hu_in w hw (congrArg AssumpVar.id heq.symm)
        simp [beq_false_of_ne hwu])
    rw [h1, h2]
  | @listInd Δ Γ N M τ t p x l A _ _ _ _ _ _ _ _ _ hdN hdM ihN ihM =>
    intro σ hty hfix
    have hwN : WeaklyTyped (extractProof N) (.list τ) := derives_weaklyTyped hdN
    have hwM : WeaklyTyped (extractProof M) (.lolli .diamond (.lolli τ (.lolli (tau A) (tau A)))) := by
      simpa [indStepFormula, tau, tau_substFormula'] using derives_weaklyTyped hdM
    have hwN2 : WeaklyTyped (extractProof (mapAssumpProof σ N)) (.list τ) :=
      weaklyTyped_mapAssumpProof hwN σ hty
    have hwM2 : WeaklyTyped (extractProof (mapAssumpProof σ M))
        (.lolli .diamond (.lolli τ (.lolli (tau A) (tau A)))) :=
      weaklyTyped_mapAssumpProof hwM σ hty
    have hN := ihN σ hty hfix
    have hM := ihM σ hty (fun _ h => by cases h)
    simp only [extractCleaned, mapAssumpProof, extractProof] at hN hM ⊢
    rw [cleanTerm_iter_eq hwN hwM, cleanTerm_iter_eq hwN2 hwM2, hN, hM]

/-! ## Part 6: Main induction for `extractCleaned` typing and active-context FVs -/

private theorem mem_extractCleanCtx_iff {Γ : ProofContext} {v : Var} :
    v ∈ extractCleanCtx Γ ↔
      ∃ u ∈ Γ, tauClean u.formula ≠ .unit ∧ v = cleanVar (assumpRealizerVar u) := by
  simp only [extractCleanCtx, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
    exact ⟨u, hu, hne, rfl⟩
  · rintro ⟨u, hu, hne, rfl⟩
    exact ⟨u, ⟨hu, hne⟩, rfl⟩

theorem derives_cleaned_sound {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    HasType (extractCleaned M) (tauClean A) ∧
    (∀ v ∈ freeVarOccurrences (extractCleaned M), v ∈ extractCleanCtx Γ) := by
  induction hd with
  | @assumption Δ Γ Γ' u _ hunion _ =>
    have hu : u ∈ Γ' := (hunion.2.2 u).mpr (Or.inr (by simp))
    simp only [extractCleaned, extractProof, tauClean]
    rw [cleanTerm_var_eq]
    simp only [assumpRealizerVar]
    by_cases hunit : cleanTy (tau u.formula) = .unit
    · simp only [hunit, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hunit, Bool.false_eq_true, ↓reduceIte]
      refine ⟨HasType.var (cleanVar (assumpRealizerVar u)), fun v hv => ?_⟩
      simp only [freeVarOccurrences, List.mem_singleton] at hv
      exact mem_extractCleanCtx_iff.mpr ⟨u, hu, hunit, hv⟩
  | axiomRule _ _ c _ _ hval =>
    obtain ⟨_, _, htc, hfvc⟩ := extractAxiom_sound c hval
    simp only [extractCleaned, extractProof]
    exact ⟨htc, fun v hv => by rw [hfvc] at hv; cases hv⟩
  | @impIntro Δ Γ Γ' u M B hunion hdM ih =>
    have hwM : WeaklyTyped (extractProof M) (tau B) := derives_weaklyTyped hdM
    have hw : WeaklyTyped (.lam (assumpRealizerVar u) (extractProof M))
        (.lolli (assumpRealizerVar u).ty (tau B)) := WeaklyTyped.lam _ hwM
    simp only [extractCleaned, extractProof, tauClean]
    rw [cleanTerm_lam_eq hw]
    simp only [assumpRealizerVar, tau]
    by_cases hunit : cleanTy (.lolli (tau u.formula) (tau B)) = .unit
    · simp only [hunit, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · have hB : cleanTy (tau B) ≠ .unit := fun h => hunit ((cleanTy_lolli_eq_unit_iff _ _).mpr h)
      simp only [beq_false_of_ne hunit, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : cleanTy (tau u.formula) = .unit
      · simp only [hu, beq_self_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli (tau u.formula) (tau B)) = tauClean B := by
          simp [cleanTy, hu, beq_false_of_ne hB, tauClean]
        rw [hty]
        refine ⟨ih.1, fun v hv => ?_⟩
        obtain ⟨w, hwΓ', hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ih.2 v hv)
        cases (hunion.2.2 w).mp hwΓ' with
        | inl hΓ => exact mem_extractCleanCtx_iff.mpr ⟨w, hΓ, hwu, rfl⟩
        | inr hwu' =>
          simp only [List.mem_singleton] at hwu'
          subst hwu'
          exact absurd hu hwu
      · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli (tau u.formula) (tau B)) = .lolli (tauClean u.formula) (tauClean B) := by
          simp [cleanTy, beq_false_of_ne hu, beq_false_of_ne hB, tauClean]
        rw [hty]
        refine ⟨HasType.lam (cleanVar (assumpRealizerVar u)) ih.1, fun v hv => ?_⟩
        simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne, ne_eq] at hv
        obtain ⟨w, hwΓ', hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ih.2 v hv.1)
        cases (hunion.2.2 w).mp hwΓ' with
        | inl hΓ => exact mem_extractCleanCtx_iff.mpr ⟨w, hΓ, hwu, rfl⟩
        | inr hwu' =>
          simp only [List.mem_singleton] at hwu'
          subst hwu'
          exact absurd rfl hv.2
  | @impElim Δ Γ₁ Γ₂ Γ M N A B hunion hdM hdN ihM ihN =>
    have hwM : WeaklyTyped (extractProof M) (.lolli (tau A) (tau B)) := derives_weaklyTyped hdM
    have hwN : WeaklyTyped (extractProof N) (tau A) := derives_weaklyTyped hdN
    simp only [extractCleaned, extractProof, tauClean]
    rw [cleanTerm_app_eq hwM hwN]
    by_cases hB : cleanTy (tau B) = .unit
    · simp only [hB, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hB, Bool.false_eq_true, ↓reduceIte]
      by_cases hA : cleanTy (tau A) = .unit
      · simp only [hA, beq_self_eq_true, ↓reduceIte]
        have hty : tauClean (.imp A B) = cleanTy (tau B) := by
          simp [tauClean, tau, cleanTy, hA, beq_false_of_ne hB]
        refine ⟨hty ▸ ihM.1, fun v hv => ?_⟩
        obtain ⟨w, hw1, hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ihM.2 v hv)
        exact mem_extractCleanCtx_iff.mpr ⟨w, (hunion.2.2 w).mpr (Or.inl hw1), hwu, rfl⟩
      · simp only [beq_false_of_ne hA, Bool.false_eq_true, ↓reduceIte]
        have hty : tauClean (.imp A B) = .lolli (tauClean A) (cleanTy (tau B)) := by
          simp [tauClean, tau, cleanTy, beq_false_of_ne hA, beq_false_of_ne hB]
        have hdisj : DisjointFV (extractCleaned M) (extractCleaned N) := by
          intro v hv1 hv2
          obtain ⟨w1, hw1, _, rfl⟩ := mem_extractCleanCtx_iff.mp (ihM.2 v hv1)
          obtain ⟨w2, hw2, _, heq⟩ := mem_extractCleanCtx_iff.mp (ihN.2 _ hv2)
          have hrv : assumpRealizerVar w1 = assumpRealizerVar w2 := cleanVar_injective heq
          have hid : w1.id = w2.id := by
            have := congrArg Var.id hrv
            simp only [assumpRealizerVar] at this
            omega
          exact hunion.1 w1 hw1 w2 hw2 hid
        refine ⟨HasType.app (hty ▸ ihM.1) ihN.1 hdisj, fun v hv => ?_⟩
        simp only [freeVarOccurrences, List.mem_append] at hv
        cases hv with
        | inl h1 =>
          obtain ⟨w, hw1, hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ihM.2 v h1)
          exact mem_extractCleanCtx_iff.mpr ⟨w, (hunion.2.2 w).mpr (Or.inl hw1), hwu, rfl⟩
        | inr h2 =>
          obtain ⟨w, hw2, hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ihN.2 v h2)
          exact mem_extractCleanCtx_iff.mpr ⟨w, (hunion.2.2 w).mpr (Or.inr hw2), hwu, rfl⟩
  | allIntro _ _ _ ih => exact ih
  | allElim _ _ _ ih =>
    simp only [extractCleaned, extractProof, tauClean, tau_substFormula']
    exact ih
  | @passification _ _ _ _ _ M A _ _ hharrop hdM _ =>
    have hw : WeaklyTyped (extractProof M) (tau A) := derives_weaklyTyped hdM
    have hct := cleanTerm_of_weaklyTyped_unit hw hharrop
    have htc : tauClean A = .unit := hharrop
    simp only [extractCleaned, hct, htc]
    exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
  | @contraction Δ Δ' Γ Γ' u v M B huv _ hunΔ hunΓ hdM ih =>
    have hdisj : DisjointProofCtx Δ' Γ' := derives_disjointCtx hdM
    have hu_in : u ∈ Δ' := (hunΔ.2.2 u).mpr (Or.inl (by simp))
    have heq : extractCleaned (substAssumpProof M u v) = extractCleaned M := by
      rw [substAssumpProof_eq_map]
      refine extractCleaned_mapAssumpProof hdM (fun z => if z == u then v else z)
        (fun z => by
          by_cases h : z = u
          · subst h; simp [huv.symm]
          · simp [beq_false_of_ne h])
        (fun w hw => by
          have hwu : w ≠ u := fun heq => hdisj u hu_in w hw (congrArg AssumpVar.id heq.symm)
          simp [beq_false_of_ne hwu])
    rw [heq]
    exact ih
  | @listInd Δ Γ N M τ t p x l A _ _ _ _ _ _ _ _ _ hdN hdM ihN ihM =>
    have hwN : WeaklyTyped (extractProof N) (.list τ) := derives_weaklyTyped hdN
    have hwM : WeaklyTyped (extractProof M) (.lolli .diamond (.lolli τ (.lolli (tau A) (tau A)))) := by
      simpa [indStepFormula, tau, tau_substFormula'] using derives_weaklyTyped hdM
    have hM_cl : freeVarOccurrences (extractCleaned M) = [] := by
      cases h : freeVarOccurrences (extractCleaned M) with
      | nil => rfl
      | cons v _ =>
        have hmem := ihM.2 v (by rw [h]; simp)
        simp [extractCleanCtx] at hmem
    simp only [extractCleaned, extractProof, tauClean, tau, tau_substFormula']
    rw [cleanTerm_iter_eq hwN hwM]
    by_cases hunit : cleanTy (.lolli (tau A) (tau A)) = .unit
    · simp only [hunit, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · have hA : cleanTy (tau A) ≠ .unit := fun h => hunit ((cleanTy_lolli_eq_unit_iff _ _).mpr h)
      simp only [beq_false_of_ne hunit, Bool.false_eq_true, ↓reduceIte]
      have hty_res : cleanTy (.lolli (tau A) (tau A)) = .lolli (cleanTy (tau A)) (cleanTy (tau A)) := by
        simp [cleanTy, beq_false_of_ne hA]
      rw [hty_res]
      by_cases hτ : cleanTy τ = .unit
      · simp only [hτ, beq_self_eq_true, ↓reduceIte]
        have hr_ty : HasType (extractCleaned N) (.list .unit) := by
          have h1 : tauClean (.existPred (.list τ) t) = .list .unit := by simp [tauClean, tau, cleanTy, hτ]
          exact h1 ▸ ihN.1
        have hs_ty : HasType (extractCleaned M) (.lolli .diamond (.lolli (cleanTy (tau A)) (cleanTy (tau A)))) := by
          have h1 : tauClean (indStepFormula τ p x l A) =
              .lolli .diamond (.lolli (cleanTy (tau A)) (cleanTy (tau A))) := by
            simp [tauClean, indStepFormula, tau, tau_substFormula', cleanTy, hτ, beq_false_of_ne hA]
          exact h1 ▸ ihM.1
        obtain ⟨hstep_t, hstep_cl⟩ := restoreUnitIteratorArg_sound hs_ty hM_cl
        refine ⟨HasType.iter hr_ty hstep_t hstep_cl, fun v hv => ?_⟩
        simp only [extractCleaned] at hstep_cl
        simp only [freeVarOccurrences, hstep_cl, List.append_nil] at hv
        exact ihN.2 v hv
      · simp only [beq_false_of_ne hτ, Bool.false_eq_true, ↓reduceIte]
        have hr_ty : HasType (extractCleaned N) (.list (cleanTy τ)) := by
          have h1 : tauClean (.existPred (.list τ) t) = .list (cleanTy τ) := by simp [tauClean, tau, cleanTy]
          exact h1 ▸ ihN.1
        have hs_ty : HasType (extractCleaned M)
            (.lolli .diamond (.lolli (cleanTy τ) (.lolli (cleanTy (tau A)) (cleanTy (tau A))))) := by
          have h1 : tauClean (indStepFormula τ p x l A) =
              .lolli .diamond (.lolli (cleanTy τ) (.lolli (cleanTy (tau A)) (cleanTy (tau A)))) := by
            simp [tauClean, indStepFormula, tau, tau_substFormula', cleanTy,
              beq_false_of_ne hτ, beq_false_of_ne hA]
          exact h1 ▸ ihM.1
        refine ⟨HasType.iter hr_ty hs_ty hM_cl, fun v hv => ?_⟩
        simp only [extractCleaned] at hM_cl
        simp only [freeVarOccurrences, hM_cl, List.append_nil] at hv
        exact ihN.2 v hv

theorem theorem_4_7_checked {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A)
    (_hfresh : FreshRealizerVars Δ Γ M A) :
    WeaklyTyped (extractProof M) (tau A) ∧
    (∀ v ∈ freeVarOccurrences (extractProof M),
      v ∈ extractCtx Δ ∨ v ∈ extractCtx Γ) ∧
    HasType (extractCleaned M) (tauClean A) ∧
    (∀ v ∈ freeVarOccurrences (extractCleaned M),
      v ∈ extractCleanCtx Γ) := by
  have hw := derives_weaklyTyped hd
  have hfv_raw : ∀ v ∈ freeVarOccurrences (extractProof M),
      v ∈ extractCtx Δ ∨ v ∈ extractCtx Γ := by
    intro v hv
    obtain ⟨w, hwM, rfl⟩ := extractProof_fv_in_freeAssumpVars hd v hv
    cases derives_freeAssumpVars hd w hwM with
    | inl hΔ => exact Or.inl (List.mem_map.mpr ⟨w, hΔ, rfl⟩)
    | inr hΓ => exact Or.inr (List.mem_map.mpr ⟨w, hΓ, rfl⟩)
  obtain ⟨hct, hcfv⟩ := derives_cleaned_sound hd
  exact ⟨hw, hfv_raw, hct, hcfv⟩

end Thm47Proof

namespace Cor48Proof

private theorem closed_of_clean_empty {M : ProofTerm}
    (hfv : ∀ v ∈ freeVarOccurrences (extractCleaned M), v ∈ extractCleanCtx []) :
    freeVarOccurrences (extractCleaned M) = [] := by
  cases h : freeVarOccurrences (extractCleaned M) with
  | nil => rfl
  | cons v _ =>
    have hmem := hfv v (by rw [h]; simp)
    simp [extractCleanCtx] at hmem

private theorem no_closed_diamond {t : Term}
    (ht : HasType t .diamond) (hcl : freeVarOccurrences t = []) : False := by
  have hpos := Cor222Proof.hasType_diamond_fv_pos ht
  simp [freeVarCount, hcl] at hpos

private theorem no_one_fv_tensor_diamond {t : Term}
    (ht : HasType t (.tensor .diamond .diamond))
    (hac : IsAlmostClosed t)
    (hfv : freeVarCount t ≤ 1) : False := by
  obtain ⟨steps, w, hsteps, hnorm⟩ := Cor222Proof.exists_normal_form ht
  obtain ⟨htw, hsub⟩ := Cor222Proof.redSteps_preserves ht hsteps
  have hacw : IsAlmostClosed w := Cor222Proof.isAlmostClosed_of_subset hac hsub
  have hfvw : freeVarCount w ≤ 1 :=
    Nat.le_trans (Cor222Proof.length_le_of_nodup_subset (Cor222Proof.hasType_nodup_fv htw) hsub) hfv
  obtain ⟨a, b, rfl⟩ := Cor222Proof.canonical_normal_form (rawSize w) w (.tensor .diamond .diamond) rfl htw hacw hnorm
  cases htw with
  | app ha1 htb _ =>
    cases ha1 with
    | app hc hta _ =>
      have heq := Cor222Proof.hasType_unique hc (HasType.const (.tensorIntro .diamond .diamond))
      injection heq with h1 h2
      injection h2 with h3 _
      subst h1; subst h3
      have ha := Cor222Proof.hasType_diamond_fv_pos hta
      have hb := Cor222Proof.hasType_diamond_fv_pos htb
      simp only [freeVarCount, freeVarOccurrences, List.length_append, List.length_nil] at hfvw ha hb
      omega

theorem corollary_4_8_checked :
    ¬ ClosedProvable (.imp Formula.bot Formula.lozenge) ∧
    ¬ ClosedProvable (.imp Formula.lozenge (.tensor Formula.lozenge Formula.lozenge)) ∧
    ¬ (∀ A B C : Formula,
        A.WellFormed → B.WellFormed → C.WellFormed →
        ClosedProvable (.imp (.imp A (.imp B C)) (.imp (.conj A B) C))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: ¬ ClosedProvable (⊥ → ✸)
    rintro ⟨M, hd⟩
    obtain ⟨ht, hfv⟩ := Thm47Proof.derives_cleaned_sound hd
    have hcl := closed_of_clean_empty hfv
    have hty : tauClean (.imp Formula.bot Formula.lozenge) = .diamond := rfl
    exact no_closed_diamond (hty ▸ ht) hcl
  · -- Part 2: ¬ ClosedProvable (✸ → ✸ ⊗ ✸)
    rintro ⟨M, hd⟩
    obtain ⟨ht, hfv⟩ := Thm47Proof.derives_cleaned_sound hd
    have hcl := closed_of_clean_empty hfv
    have hty : tauClean (.imp Formula.lozenge (.tensor Formula.lozenge Formula.lozenge)) =
        .lolli .diamond (.tensor .diamond .diamond) := rfl
    let x : Var := ⟨0, .diamond⟩
    have ht_app : HasType (.app (extractCleaned M) (.var x)) (.tensor .diamond .diamond) :=
      HasType.app (hty ▸ ht) (HasType.var x) (Thm47Proof.disjFV_of_closed_left hcl)
    have hac : IsAlmostClosed (.app (extractCleaned M) (.var x)) := by
      intro v hv
      simp only [freeVarOccurrences, hcl, List.nil_append, List.mem_singleton] at hv
      subst hv; rfl
    have hfv1 : freeVarCount (.app (extractCleaned M) (.var x)) ≤ 1 := by
      simp [freeVarCount, freeVarOccurrences, hcl]
    exact no_one_fv_tensor_diamond ht_app hac hfv1
  · -- Part 3: ¬ ∀ A B C, WellFormed → ClosedProvable ((A → B → C) → (A ∧ B) → C)
    intro hall
    have hwfL : Formula.lozenge.WellFormed := WeaklyTyped.var ⟨0, .diamond⟩
    have hwfT : (Formula.tensor Formula.lozenge Formula.lozenge).WellFormed := ⟨hwfL, hwfL⟩
    obtain ⟨M, hd⟩ := hall Formula.lozenge Formula.lozenge (.tensor Formula.lozenge Formula.lozenge)
      hwfL hwfL hwfT
    obtain ⟨ht, hfv⟩ := Thm47Proof.derives_cleaned_sound hd
    have hcl := closed_of_clean_empty hfv
    have hty : tauClean (.imp (.imp Formula.lozenge (.imp Formula.lozenge (.tensor Formula.lozenge Formula.lozenge)))
        (.imp (.conj Formula.lozenge Formula.lozenge) (.tensor Formula.lozenge Formula.lozenge))) =
        .lolli (.lolli .diamond (.lolli .diamond (.tensor .diamond .diamond)))
          (.lolli (.prod .diamond .diamond) (.tensor .diamond .diamond)) := rfl
    let f : Term := .const (.tensorIntro .diamond .diamond)
    have htf : HasType f (.lolli .diamond (.lolli .diamond (.tensor .diamond .diamond))) :=
      HasType.const (.tensorIntro .diamond .diamond)
    have ht1 : HasType (.app (extractCleaned M) f)
        (.lolli (.prod .diamond .diamond) (.tensor .diamond .diamond)) :=
      HasType.app (hty ▸ ht) htf (Thm47Proof.disjFV_of_closed_left hcl)
    have hcl1 : freeVarOccurrences (.app (extractCleaned M) f) = [] := by
      simp [freeVarOccurrences, hcl, f]
    let x : Var := ⟨0, .diamond⟩
    let p : Term :=
      .app (.app (.app (.const (.prodIntro .diamond .diamond .diamond))
        (Term.idTerm .diamond)) (Term.idTerm .diamond)) (.var x)
    have htp : HasType p (.prod .diamond .diamond) := by
      have hid := Thm47Proof.idTerm_hasType .diamond
      refine HasType.app (HasType.app (HasType.app
        (HasType.const (.prodIntro .diamond .diamond .diamond))
        hid.1 (Thm47Proof.disjFV_of_closed_left rfl))
        hid.1 (Thm47Proof.disjFV_of_closed_left (by simp [freeVarOccurrences, hid.2])))
        (HasType.var x)
        (Thm47Proof.disjFV_of_closed_left (by simp [freeVarOccurrences, hid.2]))
    have htp_fv : freeVarOccurrences p = [x] := by
      simp [p, Term.idTerm, freeVarOccurrences]
    have ht2 : HasType (.app (.app (extractCleaned M) f) p) (.tensor .diamond .diamond) :=
      HasType.app ht1 htp (Thm47Proof.disjFV_of_closed_left hcl1)
    have hac2 : IsAlmostClosed (.app (.app (extractCleaned M) f) p) := by
      intro v hv
      simp only [freeVarOccurrences, hcl, f, htp_fv, List.nil_append, List.mem_singleton] at hv
      subst hv; rfl
    have hfv2 : freeVarCount (.app (.app (extractCleaned M) f) p) ≤ 1 := by
      simp [freeVarCount, freeVarOccurrences, hcl, f, htp_fv]
    exact no_one_fv_tensor_diamond ht2 hac2 hfv2

end Cor48Proof

theorem _root_.solution :
    ¬ ClosedProvable (.imp Formula.bot Formula.lozenge) ∧
    ¬ ClosedProvable (.imp Formula.lozenge (.tensor Formula.lozenge Formula.lozenge)) ∧
    ¬ (∀ A B C : Formula,
        A.WellFormed → B.WellFormed → C.WellFormed →
        ClosedProvable (.imp (.imp A (.imp B C)) (.imp (.conj A B) C))) :=
  Cor48Proof.corollary_4_8_checked

end ABHS2004V2
