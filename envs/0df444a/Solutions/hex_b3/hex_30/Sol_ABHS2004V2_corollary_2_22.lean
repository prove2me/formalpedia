-- Prove2me | solution 1 for ABHS2004V2.corollary_2_22
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-06T02:41:25.132593+00:00
-- url     : https://prove2.me/submissions/4d994227-2ae3-4044-90a4-03305cd2c06d

import Lean
import Definitions.hex_d8.hex_d2.Def_ABHS2004V2_TermSystem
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

private theorem hasType_nodup_fv {r : Term} {ρ : Ty} (ht : HasType r ρ) :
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

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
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

private theorem hasType_diamond_fv_pos {d : Term} (hd : HasType d .diamond) :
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
    exact Nat.le_refl _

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
    exact Nat.le_refl _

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

end Cor222Proof

theorem _root_.solution {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    (∀ (n : Nat) (r' : Term), RedStepBounded n r r' → theta n r' < theta n r) ∧
    (∀ (k : Nat) (r' : Term), RedSteps k r r' → k ≤ theta (freeVarCount r) r) :=
  Cor222Proof.corollary_2_22_checked ht

end ABHS2004V2
