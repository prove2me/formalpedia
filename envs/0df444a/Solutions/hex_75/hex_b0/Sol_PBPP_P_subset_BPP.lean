-- Prove2me | solution 1 for PBPP.P_subset_BPP
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T18:00:12.056453+00:00
-- url     : https://prove2.me/submissions/24f87673-6473-4109-b80b-1e0a01f3ea0a

import Mathlib
import Definitions.hex_77.hex_d7.Def_PBPP_BitstringEncoding
import Definitions.hex_83.hex_85.Def_PBPP_Complexity
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Turing

namespace PBPPAux

variable (M : FinTM2)

abbrev G : Option M.K → Type
  | none => M.Γ M.k₀
  | some k => M.Γ k

abbrev SG := M.σ × Option (M.Γ M.k₀)
abbrev Lab := M.Λ ⊕ (Bool ⊕ Unit)

def tr : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (Lab M) (SG M)
  | .push k f q => .push (some k) (fun v => f v.1) (tr q)
  | .peek k f q => .peek (some k) (fun v o => (f v.1 o, v.2)) (tr q)
  | .pop k f q => .pop (some k) (fun v o => (f v.1 o, v.2)) (tr q)
  | .load f q => .load (fun v => (f v.1, v.2)) (tr q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (tr q₁) (tr q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .halt

def ext (S : ∀ k, List (M.Γ k)) (T : List (M.Γ M.k₀)) : ∀ k, List (G M k)
  | none => T
  | some k => S k

def emb (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (G M) (Lab M) (SG M) :=
  ⟨c.l.map Sum.inl, (c.var, none), ext M c.stk []⟩

def phase (e : M.Γ M.k₀ ≃ Bool) : Lab M → TM2.Stmt (G M) (Lab M) (SG M)
  | .inl l => tr M (M.m l)
  | .inr (.inl false) =>
      .pop (some M.k₀) (fun v o => (v.1, o))
       (.branch (fun v => match v.2 with | some g => e g | none => false)
         (.pop (some M.k₀) (fun v o => (v.1, o))
            (.push none (fun v => v.2.getD (e.symm false)) (.goto fun _ => .inr (.inl false))))
         (.goto fun _ => .inr (.inl true)))
  | .inr (.inl true) =>
      .pop (some M.k₀) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isNone) (.goto fun _ => .inr (.inr ())) (.goto fun _ => .inr (.inl true)))
  | .inr (.inr _) =>
      .pop none (fun v o => (v.1, o))
        (.branch (fun v => v.2.isNone) (.goto fun _ => .inl M.main)
          (.push (some M.k₀) (fun v => v.2.getD (e.symm false)) (.goto fun _ => .inr (.inr ()))))

@[reducible] noncomputable def mach (e : M.Γ M.k₀ ≃ Bool) : FinTM2 where
  K := Option M.K
  kDecidableEq := inferInstance
  kFin := letI := M.kFin; inferInstance
  k₀ := some M.k₀
  k₁ := some M.k₁
  Γ := G M
  Λ := Lab M
  main := .inr (.inl false)
  ΛFin := letI := M.ΛFin; inferInstance
  σ := SG M
  initialState := (M.initialState, none)
  σFin := letI := M.σFin; letI := M.Γk₀Fin; inferInstance
  Γk₀Fin := M.Γk₀Fin
  m := phase M e

@[simp] theorem ext_none (S : ∀ k, List (M.Γ k)) (T : List (M.Γ M.k₀)) : ext M S T none = T := rfl
@[simp] theorem ext_some (S : ∀ k, List (M.Γ k)) (T : List (M.Γ M.k₀)) (k : M.K) :
    ext M S T (some k) = S k := rfl

theorem ext_update_none (S : ∀ k, List (M.Γ k)) (T l : List (M.Γ M.k₀)) :
    Function.update (ext M S T) none l = ext M S l := by
  funext k'
  rcases k' with _ | k'
  · simp [ext]
  · rw [Function.update_of_ne (by simp)]; rfl

theorem ext_update (S : ∀ k, List (M.Γ k)) (T : List (M.Γ M.k₀)) (k : M.K) (l : List (M.Γ k)) :
    Function.update (ext M S T) (some k) l = ext M (Function.update S k l) T := by
  funext k'
  rcases k' with _ | k'
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [ext]
    · rw [Function.update_of_ne (by simpa using h)]; simp [ext, Function.update_of_ne h]

theorem step_tr (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (o : Option (M.Γ M.k₀))
    (S : ∀ k, List (M.Γ k)) (T : List (M.Γ M.k₀)) :
    TM2.stepAux (tr M q) (v, o) (ext M S T) =
      ⟨(TM2.stepAux q v S).l.map Sum.inl, ((TM2.stepAux q v S).var, o),
        ext M (TM2.stepAux q v S).stk T⟩ := by
  induction q generalizing v S with
  | push k f q ih => simp only [tr, TM2.stepAux]; rw [← ih]; rw [ext_update]; rfl
  | peek k f q ih => simp only [tr, TM2.stepAux]; rw [← ih]; rfl
  | pop k f q ih => simp only [tr, TM2.stepAux]; rw [← ih, ext_update]; rfl
  | load f q ih => simp only [tr, TM2.stepAux]; rw [← ih]
  | branch f q₁ q₂ ih₁ ih₂ => 
      simp only [tr, TM2.stepAux]; cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [tr, TM2.stepAux]
  | halt => simp [tr, TM2.stepAux]

theorem step_emb (e : M.Γ M.k₀ ≃ Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.step (mach M e).m (emb M c) = (TM2.step M.m c).map (emb M) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · simp only [emb, Option.map_some, TM2.step]
    show some (TM2.stepAux (tr M (M.m l)) (v, none) (ext M S [])) = _
    rw [step_tr]


abbrev Cf := TM2.Cfg (G M) (Lab M) (SG M)

noncomputable abbrev Fn (e : M.Γ M.k₀ ≃ Bool) : Option (Cf M) → Option (Cf M) :=
  flip bind (TM2.step (mach M e).m)

theorem Fn_some (e : M.Γ M.k₀ ≃ Bool) (c : Cf M) : Fn M e (some c) = TM2.step (mach M e).m c := rfl

variable (e : M.Γ M.k₀ ≃ Bool) (S : ∀ k, List (M.Γ k)) (v : M.σ) (o : Option (M.Γ M.k₀))

theorem step0_true (g : M.Γ M.k₀) (X : List (M.Γ M.k₀)) (T : List (M.Γ M.k₀)) :
    Fn M e (some (⟨some (.inr (.inl false)), (v, o),
        ext M (Function.update S M.k₀ (e.symm true :: g :: X)) T⟩ : Cf M)) =
    some ⟨some (.inr (.inl false)), (v, some g),
        ext M (Function.update S M.k₀ X) (g :: T)⟩ := by
  simp [Fn_some, TM2.step, mach, phase, TM2.stepAux, ext_update, ext_update_none]

theorem step0_false (X T : List (M.Γ M.k₀)) :
    Fn M e (some (⟨some (.inr (.inl false)), (v, o),
        ext M (Function.update S M.k₀ (e.symm false :: X)) T⟩ : Cf M)) =
    some ⟨some (.inr (.inl true)), (v, some (e.symm false)),
        ext M (Function.update S M.k₀ X) T⟩ := by
  simp [Fn_some, TM2.step, mach, phase, TM2.stepAux, ext_update, ext_update_none]

theorem step1_nil (T : List (M.Γ M.k₀)) :
    Fn M e (some (⟨some (.inr (.inl true)), (v, o),
        ext M (Function.update S M.k₀ []) T⟩ : Cf M)) =
    some ⟨some (.inr (.inr ())), (v, none),
        ext M (Function.update S M.k₀ []) T⟩ := by
  simp [Fn_some, TM2.step, mach, phase, TM2.stepAux, ext_update, ext_update_none]

theorem step1_cons (g : M.Γ M.k₀) (X T : List (M.Γ M.k₀)) :
    Fn M e (some (⟨some (.inr (.inl true)), (v, o),
        ext M (Function.update S M.k₀ (g :: X)) T⟩ : Cf M)) =
    some ⟨some (.inr (.inl true)), (v, some g),
        ext M (Function.update S M.k₀ X) T⟩ := by
  simp [Fn_some, TM2.step, mach, phase, TM2.stepAux, ext_update, ext_update_none]

theorem step2_nil (X : List (M.Γ M.k₀)) :
    Fn M e (some (⟨some (.inr (.inr ())), (v, o),
        ext M (Function.update S M.k₀ X) []⟩ : Cf M)) =
    some ⟨some (.inl M.main), (v, none),
        ext M (Function.update S M.k₀ X) []⟩ := by
  simp [Fn_some, TM2.step, mach, phase, TM2.stepAux, ext_update, ext_update_none]

theorem step2_cons (g : M.Γ M.k₀) (X T : List (M.Γ M.k₀)) :
    Fn M e (some (⟨some (.inr (.inr ())), (v, o),
        ext M (Function.update S M.k₀ X) (g :: T)⟩ : Cf M)) =
    some ⟨some (.inr (.inr ())), (v, some g),
        ext M (Function.update S M.k₀ (g :: X)) T⟩ := by
  simp [Fn_some, TM2.step, mach, phase, TM2.stepAux, ext_update, ext_update_none]

open PBPP.BitstringEncoding in
theorem phase0 (l rest : List Bool)
    (T : List (M.Γ M.k₀)) (o : Option (M.Γ M.k₀)) :
    (Fn M e)^[l.length + 1]
      (some (⟨some (.inr (.inl false)), (v, o),
        ext M (Function.update S M.k₀ ((delimit l ++ rest).map e.symm)) T⟩ : Cf M)) =
    some ⟨some (.inr (.inl true)), (v, some (e.symm false)),
        ext M (Function.update S M.k₀ (rest.map e.symm)) ((l.map e.symm).reverse ++ T)⟩ := by
  induction l generalizing T o with
  | nil =>
    have : ((delimit [] ++ rest).map e.symm) = e.symm false :: rest.map e.symm := by
      simp [delimit]
    rw [this]
    simp only [List.length_nil, zero_add, Function.iterate_one, step0_false, List.map_nil,
      List.reverse_nil, List.nil_append]
  | cons c l ih =>
    have : ((delimit (c :: l) ++ rest).map e.symm) =
        e.symm true :: e.symm c :: ((delimit l ++ rest).map e.symm) := by simp [delimit]
    rw [this, List.length_cons, Function.iterate_succ_apply, step0_true, ih]
    simp

theorem phase1 (X T : List (M.Γ M.k₀)) (o : Option (M.Γ M.k₀)) :
    (Fn M e)^[X.length + 1]
      (some (⟨some (.inr (.inl true)), (v, o), ext M (Function.update S M.k₀ X) T⟩ : Cf M)) =
    some ⟨some (.inr (.inr ())), (v, none), ext M (Function.update S M.k₀ []) T⟩ := by
  induction X generalizing o with
  | nil => simp only [List.length_nil, zero_add, Function.iterate_one, step1_nil]
  | cons g X ih =>
    rw [List.length_cons, Function.iterate_succ_apply, step1_cons, ih]

theorem phase2 (T X : List (M.Γ M.k₀)) (o : Option (M.Γ M.k₀)) :
    (Fn M e)^[T.length + 1]
      (some (⟨some (.inr (.inr ())), (v, o), ext M (Function.update S M.k₀ X) T⟩ : Cf M)) =
    some ⟨some (.inl M.main), (v, none),
      ext M (Function.update S M.k₀ (T.reverse ++ X)) []⟩ := by
  induction T generalizing X o with
  | nil => simp only [List.length_nil, zero_add, Function.iterate_one, step2_nil, List.reverse_nil, List.nil_append]
  | cons g T ih =>
    rw [List.length_cons, Function.iterate_succ_apply, step2_cons, ih]
    simp


theorem semi : Function.Semiconj (Option.map (emb M)) (flip bind (TM2.step M.m)) (Fn M e) := by
  intro c
  cases c with
  | none => rfl
  | some c => exact (step_emb M e c).symm

theorem init_stk (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun k => ([] : List (M.Γ k))) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h, Function.update_of_ne h]

theorem init_eq (s : List (M.Γ M.k₀)) :
    (initList (mach M e) s : Cf M) = ⟨some (.inr (.inl false)), (M.initialState, none),
      ext M (Function.update (fun k => ([] : List (M.Γ k))) M.k₀ s) []⟩ := by
  show TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  rcases k with _ | k
  · simp [initList, ext]
  · by_cases h : k = M.k₀
    · subst h; simp [initList, ext]
    · simp [initList, ext, h, Function.update_of_ne h]

theorem halt_eq (s : List (M.Γ M.k₁)) :
    emb M (haltList M s) = (haltList (mach M e) s : Cf M) := by
  show _ = TM2.Cfg.mk _ _ _
  simp only [emb, haltList, Option.map_none]
  congr 1
  funext k
  rcases k with _ | k
  · simp [haltList, ext]
  · by_cases h : k = M.k₁
    · subst h; simp [haltList, ext]
    · simp [haltList, ext, h]

theorem poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

open PBPP.BitstringEncoding in
theorem sim_main (l' rest : List Bool) (t : ℕ) (out : List (M.Γ M.k₁))
    (ht : (flip bind M.step)^[t] (some (initList M (l'.map e.symm))) = some (haltList M out)) :
    (Fn M e)^[t + ((l'.length + 1) + ((rest.length + 1) + (l'.length + 1)))]
      (some (initList (mach M e) ((delimit l' ++ rest).map e.symm) : Cf M)) =
    some (haltList (mach M e) out : Cf M) := by
  have p0 := phase0 M e (fun k => ([] : List (M.Γ k))) M.initialState l' rest [] none
  have p1 := phase1 M e (fun k => ([] : List (M.Γ k))) M.initialState (rest.map e.symm)
    ((l'.map e.symm).reverse ++ []) (some (e.symm false))
  have p2 := phase2 M e (fun k => ([] : List (M.Γ k))) M.initialState
    ((l'.map e.symm).reverse ++ []) [] none
  rw [List.length_map] at p1
  simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
    add_zero, List.reverse_append, List.reverse_reverse, List.reverse_nil, List.nil_append] at p2
  have hsplit : ∀ (a b : ℕ) (x : Option (Cf M)), (Fn M e)^[a + b] x = (Fn M e)^[a] ((Fn M e)^[b] x) :=
    fun a b x => Function.iterate_add_apply _ a b x
  rw [hsplit t, hsplit (l'.length + 1), hsplit (rest.length + 1) (l'.length + 1), init_eq]
  rw [p0, p1]
  simp only [List.append_nil] at p2 ⊢
  rw [p2]
  have hc : (⟨some (.inl M.main), (M.initialState, none),
      ext M (Function.update (fun k => ([] : List (M.Γ k))) M.k₀ (l'.map e.symm)) []⟩ : Cf M)
      = emb M (initList M (l'.map e.symm)) := by
    simp only [emb, init_stk]
    rfl
  rw [hc]
  have this := (semi M e).iterate_right t (some (initList M (l'.map e.symm)))
  have ht' : (flip bind (TM2.step M.m))^[t] (some (initList M (l'.map e.symm) : TM2.Cfg M.Γ M.Λ M.σ))
      = some (haltList M out : TM2.Cfg M.Γ M.Λ M.σ) := ht
  refine Eq.trans this.symm ?_
  rw [ht']
  exact congrArg some (halt_eq M e out)

open PBPP.BitstringEncoding in
theorem compFst {β βΓ : Type} (eb : β → List βΓ) (f : List Bool → β)
    (h : TM2ComputableInPolyTime (fun x : List Bool => bitEncode x) eb f) :
    Nonempty (TM2ComputableInPolyTime
      (fun a : List Bool × List Bool => delimit (bitEncode a.1) ++ bitEncode a.2) eb
      (fun a => f a.1)) := by
  refine ⟨{ tm := mach h.tm h.inputAlphabet
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := Polynomial.X + Polynomial.C 2 + h.time
            outputsFun := ?_ }⟩
  intro a
  obtain ⟨⟨t, ht⟩, htle⟩ := h.outputsFun a.1
  refine ⟨⟨t + ((bitEncode a.1).length + 1 + (((bitEncode a.2).length + 1) +
      ((bitEncode a.1).length + 1))), ?_⟩, ?_⟩
  · exact sim_main h.tm h.inputAlphabet (bitEncode a.1) (bitEncode a.2) t _ ht
  · have hm := poly_mono h.time (a := (bitEncode a.1).length)
      (b := (delimit (bitEncode a.1) ++ bitEncode a.2).length)
      (by simp [length_delimit]; omega)
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, length_delimit,
      List.length_append] at hm htle ⊢
    omega

end PBPPAux

theorem solution : PBPP.P ⊆ PBPP.BPP := by
  intro L hL
  obtain ⟨h⟩ := hL
  obtain ⟨h2⟩ := PBPPAux.compFst _ L h
  refine ⟨0, fun p => L p.1, ⟨h2⟩, fun x => ?_⟩
  have hc : (Finset.univ.filter fun r : Fin (Polynomial.eval x.length (0 : Polynomial ℕ)) → Bool =>
      (fun p : List Bool × List Bool => L p.1) (x, List.ofFn r) = L x) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro r _
    rfl
  rw [hc]
  simp
  norm_num
