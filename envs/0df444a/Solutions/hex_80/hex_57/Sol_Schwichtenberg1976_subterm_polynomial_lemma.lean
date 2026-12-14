-- Prove2me | solution 1 for Schwichtenberg1976.subterm_polynomial_lemma
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:55:09.576784+00:00
-- url     : https://prove2.me/submissions/551be387-9360-4342-b96d-a119e38ab339

import Definitions.hex_1b.hex_8f.Def_Schwichtenberg1976_Lambda

open Schwichtenberg1976

namespace P2M_8057498b

theorem ty_nu_ne_endo : Ty.nu ≠ Ty.endo := by decide
theorem ty_nu_ne_zero : Ty.nu ≠ Ty.zero := by decide
theorem ty_endo_ne_zero : Ty.endo ≠ Ty.zero := by decide

theorem var_ne_of_ty_ne {a b : Var} (h : a.ty ≠ b.ty) : a ≠ b := by
  intro hab; exact h (hab ▸ rfl)

theorem refl' (t : Term) : ReducesTo t t := ReducesTo.refl_alpha (AlphaEq.refl t)

/-! ### substitution equations -/

theorem subst_var (v x : Var) (s : Term) :
    substTerm (.var v) x s = if v = x then s else .var v := by
  rw [substTerm.eq_1]; simp [beq_iff_eq]

theorem subst_var_eq (x : Var) (s : Term) : substTerm (.var x) x s = s := by
  rw [subst_var]; simp

theorem subst_var_ne {v x : Var} (h : v ≠ x) (s : Term) : substTerm (.var v) x s = .var v := by
  rw [subst_var]; simp [h]

theorem subst_app (r u : Term) (x : Var) (s : Term) :
    substTerm (.app r u) x s = .app (substTerm r x s) (substTerm u x s) := by
  rw [substTerm.eq_2]

theorem subst_lam_ne (v : Var) (b : Term) (x : Var) (s : Term) (h1 : v ≠ x)
    (h2 : v ∉ freeVarOccurrences s) :
    substTerm (.lam v b) x s = .lam v (substTerm b x s) := by
  rw [substTerm.eq_3]; simp [beq_iff_eq, h1, h2]

theorem subst_lam_eq (b : Term) (x : Var) (s : Term) :
    substTerm (.lam x b) x s = .lam x b := by
  rw [substTerm.eq_3]; simp

/-! ### iterApp -/

theorem subst_iterApp (a b : Term) (x : Var) (s : Term) (n : Nat) :
    substTerm (iterApp a b n) x s = iterApp (substTerm a x s) (substTerm b x s) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterApp]; rw [subst_app, ih]

theorem rename_iterApp (a b : Term) (x y : Var) (n : Nat) :
    renameFreeVar (iterApp a b n) x y = iterApp (renameFreeVar a x y) (renameFreeVar b x y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterApp, renameFreeVar]; rw [ih]

theorem iterApp_add (a b : Term) (p m : Nat) :
    iterApp a (iterApp a b m) p = iterApp a b (p + m) := by
  induction p with
  | zero => simp [iterApp]
  | succ p ih =>
    rw [show p + 1 + m = (p + m) + 1 by omega]
    simp only [iterApp]; rw [ih]

theorem mem_fvo_iterApp (a b : Term) (n : Nat) (x : Var) :
    x ∈ freeVarOccurrences (iterApp a b n) ↔
      (0 < n ∧ x ∈ freeVarOccurrences a) ∨ x ∈ freeVarOccurrences b := by
  induction n with
  | zero => simp [iterApp]
  | succ n ih =>
    simp only [iterApp, freeVarOccurrences, List.mem_append, ih]
    constructor
    · rintro (h | (⟨_, h⟩ | h))
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr h
    · rintro (⟨_, h⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem mem_allVars_iterApp (a b : Term) (n : Nat) (x : Var) :
    x ∈ allVars (iterApp a b n) ↔ (0 < n ∧ x ∈ allVars a) ∨ x ∈ allVars b := by
  induction n with
  | zero => simp [iterApp]
  | succ n ih =>
    simp only [iterApp, allVars, List.mem_append, ih]
    constructor
    · rintro (h | (⟨_, h⟩ | h))
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr h
    · rintro (⟨_, h⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-! ### church numerals are closed -/

def α₁ : Var := ⟨1, Ty.endo⟩
def x₀ : Var := ⟨0, Ty.zero⟩

theorem churchNumeral_eq (n : Nat) :
    churchNumeral n = .lam α₁ (.lam x₀ (iterApp (.var α₁) (.var x₀) n)) := rfl

theorem fvo_churchNumeral (n : Nat) : freeVarOccurrences (churchNumeral n) = [] := by
  rw [churchNumeral_eq]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  simp only [freeVarOccurrences, List.mem_filter, mem_fvo_iterApp, bne_iff_ne, ne_eq] at hx
  rcases hx with ⟨⟨h | h, h2⟩, h3⟩
  · simp at h; exact h3 h.2
  · simp at h; exact h2 h


/-! ### substitution of a closed term -/

theorem subst_closed_noop (s : Term) (hs : freeVarOccurrences s = []) (x : Var) :
    ∀ t, x ∉ freeVarOccurrences t → substTerm t x s = t
  | .var v, h => by
      have hv : v ≠ x := by
        intro e; apply h; simp [freeVarOccurrences, e]
      rw [subst_var_ne hv]
  | .app r u, h => by
      simp only [freeVarOccurrences, List.mem_append, not_or] at h
      rw [subst_app, subst_closed_noop s hs x r h.1, subst_closed_noop s hs x u h.2]
  | .lam v b, h => by
      by_cases hv : v = x
      · subst hv; rw [subst_lam_eq]
      · rw [subst_lam_ne v b x s hv (by simp [hs])]
        congr 1
        apply subst_closed_noop s hs x b
        intro hx; apply h
        simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨hx, fun e => hv e.symm⟩

/-! ### sequential substitution -/

theorem substMany_nil (t : Term) : substMany t [] = t := rfl
theorem substMany_cons (t : Term) (x : Var) (s : Term) (rest : List (Var × Term)) :
    substMany t ((x, s) :: rest) = substMany (substTerm t x s) rest := rfl

theorem substMany_app (a b : Term) :
    ∀ σ : List (Var × Term), substMany (.app a b) σ = .app (substMany a σ) (substMany b σ)
  | [] => rfl
  | (x, s) :: rest => by
      rw [substMany_cons, subst_app, substMany_app _ _ rest]; rfl

theorem substMany_lam (y : Var) (b : Term) :
    ∀ σ : List (Var × Term), (∀ p ∈ σ, p.1 ≠ y ∧ freeVarOccurrences p.2 = []) →
      substMany (.lam y b) σ = .lam y (substMany b σ)
  | [] => fun _ => rfl
  | (x, s) :: rest => fun h => by
      have h0 := h (x, s) (List.mem_cons_self ..)
      rw [substMany_cons, subst_lam_ne y b x s (fun e => h0.1 e.symm) (by simp [h0.2]),
        substMany_lam y _ rest (fun p hp => h p (List.mem_cons_of_mem _ hp))]
      rfl

theorem substMany_var_notin (x : Var) :
    ∀ σ : List (Var × Term), (∀ p ∈ σ, p.1 ≠ x) → substMany (.var x) σ = .var x
  | [] => fun _ => rfl
  | (x', s) :: rest => fun h => by
      have h0 := h (x', s) (List.mem_cons_self ..)
      rw [substMany_cons, subst_var_ne (fun e => h0 e.symm),
        substMany_var_notin x rest (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem substMany_closed (t : Term) (ht : freeVarOccurrences t = []) :
    ∀ σ : List (Var × Term), (∀ p ∈ σ, freeVarOccurrences p.2 = []) → substMany t σ = t
  | [] => fun _ => rfl
  | (x, s) :: rest => fun h => by
      have h0 := h (x, s) (List.mem_cons_self ..)
      rw [substMany_cons, subst_closed_noop s h0 x t (by simp [ht]),
        substMany_closed t ht rest (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem substMany_var_hit (x : Var) (t : Term) (ht : freeVarOccurrences t = []) :
    ∀ σ : List (Var × Term), (∀ p ∈ σ, freeVarOccurrences p.2 = []) → (x, t) ∈ σ →
      (∀ p ∈ σ, p.1 = x → p.2 = t) → substMany (.var x) σ = t
  | [] => fun _ hm _ => by simp at hm
  | (x', s) :: rest => fun hcl hm huniq => by
      rw [substMany_cons]
      by_cases hx : x = x'
      · subst hx
        have hst : s = t := huniq (x, s) (List.mem_cons_self ..) rfl
        subst hst
        rw [subst_var_eq]
        exact substMany_closed s ht rest (fun p hp => hcl p (List.mem_cons_of_mem _ hp))
      · rw [subst_var_ne hx]
        have hm' : (x, t) ∈ rest := by
          rcases List.mem_cons.mp hm with h | h
          · exact absurd (congrArg Prod.fst h) hx
          · exact h
        exact substMany_var_hit x t ht rest (fun p hp => hcl p (List.mem_cons_of_mem _ hp)) hm'
          (fun p hp => huniq p (List.mem_cons_of_mem _ hp))


/-! ### renaming -/

theorem rename_var_ne {v x : Var} (h : v ≠ x) (y : Var) : renameFreeVar (.var v) x y = .var v := by
  simp [renameFreeVar, h]

theorem rename_var_eq (x y : Var) : renameFreeVar (.var x) x y = .var y := by
  simp [renameFreeVar]

theorem reduces_rename_id {α x y : Var} (hαx : α ≠ x) (hαy : α ≠ y) (hty : x.ty = y.ty)
    (n : Nat) :
    ReducesTo (.lam x (iterApp (.var α) (.var x) n)) (.lam y (iterApp (.var α) (.var y) n)) := by
  by_cases hyx : y = x
  · subst hyx; exact refl' _
  · have hnot : y ∉ allVars (iterApp (.var α) (.var x) n) := by
      rw [mem_allVars_iterApp]
      simp only [allVars, List.mem_singleton]
      rintro (⟨_, h⟩ | h)
      · exact hαy h.symm
      · exact hyx h
    have h := AlphaEq.lam_rename x y (iterApp (.var α) (.var x) n) hty (Or.inr hnot)
    rw [rename_iterApp, rename_var_ne hαx, rename_var_eq] at h
    exact ReducesTo.refl_alpha h

theorem reduces_rename_const {α x y w : Var} (hαx : α ≠ x) (hwx : w ≠ x) (hαy : α ≠ y)
    (hwy : w ≠ y) (hty : x.ty = y.ty) (n : Nat) :
    ReducesTo (.lam x (iterApp (.var α) (.var w) n)) (.lam y (iterApp (.var α) (.var w) n)) := by
  by_cases hyx : y = x
  · subst hyx; exact refl' _
  · have hnot : y ∉ allVars (iterApp (.var α) (.var w) n) := by
      rw [mem_allVars_iterApp]
      simp only [allVars, List.mem_singleton]
      rintro (⟨_, h⟩ | h)
      · exact hαy h.symm
      · exact hwy h.symm
    have h := AlphaEq.lam_rename x y (iterApp (.var α) (.var w) n) hty (Or.inr hnot)
    rw [rename_iterApp, rename_var_ne hαx, rename_var_ne hwx] at h
    exact ReducesTo.refl_alpha h

/-! ### variable ids -/

theorem id_le_maxVarId_of_mem_fvo :
    ∀ (t : Term) (x : Var), x ∈ freeVarOccurrences t → x.id ≤ maxVarId t
  | .var v, x, h => by
      simp only [freeVarOccurrences, List.mem_singleton] at h
      subst h; simp [maxVarId]
  | .app r u, x, h => by
      simp only [freeVarOccurrences, List.mem_append] at h
      simp only [maxVarId]
      rcases h with h | h
      · exact Nat.le_trans (id_le_maxVarId_of_mem_fvo r x h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (id_le_maxVarId_of_mem_fvo u x h) (Nat.le_max_right _ _)
  | .lam v b, x, h => by
      simp only [freeVarOccurrences, List.mem_filter] at h
      simp only [maxVarId]
      exact Nat.le_trans (id_le_maxVarId_of_mem_fvo b x h.1) (Nat.le_max_right _ _)

/-! ### applying a Church numeral -/

theorem numeral_beta (n : Nat) (T : Term) :
    ∃ u : Var, u.ty = .zero ∧ u ∉ freeVarOccurrences T ∧
      ReducesTo (.app (churchNumeral n) T) (.lam u (iterApp T (.var u) n)) := by
  have hb := ReducesTo.beta α₁ (.lam x₀ (iterApp (.var α₁) (.var x₀) n)) T
  rw [← churchNumeral_eq] at hb
  have hx₀α₁ : x₀ ≠ α₁ := by decide
  by_cases hmem : x₀ ∈ freeVarOccurrences T
  · rw [substTerm.eq_3, if_neg (by simp [hx₀α₁]), if_pos hmem] at hb
    let u : Var := ⟨Nat.max (maxVarId (iterApp (.var α₁) (.var x₀) n))
      (Nat.max (maxVarId T) α₁.id) + 1, Ty.zero⟩
    have hb2 : ReducesTo (.app (churchNumeral n) T)
        (.lam u (substTerm (renameFreeVar (iterApp (.var α₁) (.var x₀) n) x₀ u) α₁ T)) := hb
    have huα : u ≠ α₁ := var_ne_of_ty_ne (show Ty.zero ≠ Ty.endo by decide)
    rw [rename_iterApp, rename_var_ne (Ne.symm hx₀α₁), rename_var_eq, subst_iterApp,
      subst_var_eq, subst_var_ne huα] at hb2
    refine ⟨u, rfl, ?_, hb2⟩
    intro hu
    have h0 := id_le_maxVarId_of_mem_fvo T u hu
    have h1 : maxVarId T ≤ Nat.max (maxVarId T) α₁.id := Nat.le_max_left _ _
    have h2 : Nat.max (maxVarId T) α₁.id ≤ Nat.max (maxVarId (iterApp (.var α₁) (.var x₀) n))
      (Nat.max (maxVarId T) α₁.id) := Nat.le_max_right _ _
    have h3 : u.id = Nat.max (maxVarId (iterApp (.var α₁) (.var x₀) n))
      (Nat.max (maxVarId T) α₁.id) + 1 := rfl
    omega
  · rw [subst_lam_ne x₀ _ α₁ T hx₀α₁ hmem, subst_iterApp, subst_var_eq,
      subst_var_ne hx₀α₁] at hb
    exact ⟨x₀, rfl, hmem, hb⟩

/-! ### iterating the reduct -/

theorem iter_id {α y : Var} (hαy : α ≠ y) (p : Nat) (b : Term) :
    ∀ n : Nat, ReducesTo (iterApp (.lam y (iterApp (.var α) (.var y) p)) b n)
      (iterApp (.var α) b (n * p))
  | 0 => by rw [Nat.zero_mul]; exact refl' _
  | n + 1 => by
      have ih := iter_id hαy p b n
      have h1 : ReducesTo (iterApp (.lam y (iterApp (.var α) (.var y) p)) b (n+1))
          (.app (.lam y (iterApp (.var α) (.var y) p)) (iterApp (.var α) b (n * p))) :=
        ReducesTo.app (refl' _) ih
      have h2 := ReducesTo.beta y (iterApp (.var α) (.var y) p) (iterApp (.var α) b (n * p))
      rw [subst_iterApp, subst_var_ne hαy, subst_var_eq, iterApp_add] at h2
      rw [show (n + 1) * p = p + n * p by rw [Nat.succ_mul, Nat.add_comm]]
      exact ReducesTo.trans h1 h2

theorem iter_const {α y w : Var} (hαy : α ≠ y) (hwy : w ≠ y) (p : Nat) (b : Term) (n : Nat)
    (hn : n ≠ 0) :
    ReducesTo (iterApp (.lam y (iterApp (.var α) (.var w) p)) b n)
      (iterApp (.var α) (.var w) p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 := ReducesTo.beta y (iterApp (.var α) (.var w) p)
    (iterApp (.lam y (iterApp (.var α) (.var w) p)) b m)
  rw [subst_iterApp, subst_var_ne hαy, subst_var_ne hwy] at h2
  exact h2


/-! ### the substitution list -/

def σv {k : Nat} (Fs : Fin k → Var) (v : Fin k → Nat) : List (Var × Term) :=
  (List.finRange k).map (fun i => (Fs i, churchNumeral (v i)))

theorem mem_σv {k : Nat} {Fs : Fin k → Var} {v : Fin k → Nat} {p : Var × Term}
    (hp : p ∈ σv Fs v) : ∃ i, p = (Fs i, churchNumeral (v i)) := by
  simp only [σv, List.mem_map] at hp
  obtain ⟨i, _, rfl⟩ := hp
  exact ⟨i, rfl⟩

section Main
variable {k : Nat} (Fs : Fin k → Var) (α : Var)

def IdType (s : Term) : Prop :=
  ∃ P : (Fin k → Nat) → Nat, IsPolynomial P ∧ ∀ v : Fin k → Nat, (∀ i, v i ≠ 0) →
    ∀ y : Var, y.ty = .zero →
      ReducesTo (substMany s (σv Fs v)) (.lam y (iterApp (.var α) (.var y) (P v)))

def ConstType (s : Term) : Prop :=
  ∃ (P : (Fin k → Nat) → Nat) (z : Var), IsPolynomial P ∧ z.ty = .zero ∧
    z ∈ freeVarOccurrences s ∧
    ∀ v : Fin k → Nat, (∀ i, v i ≠ 0) → ∀ y : Var, y.ty = .zero → y ≠ z →
      ReducesTo (substMany s (σv Fs v)) (.lam y (iterApp (.var α) (.var z) (P v)))

def Good (s : Term) : Prop := s = .var α ∨ IdType Fs α s ∨ ConstType Fs α s

def GoodChain (s : Term) : Prop :=
  ∃ (Q : (Fin k → Nat) → Nat) (w : Var), IsPolynomial Q ∧ w.ty = .zero ∧
    w ∈ freeVarOccurrences s ∧
    ∀ v : Fin k → Nat, (∀ i, v i ≠ 0) →
      ReducesTo (substMany s (σv Fs v)) (iterApp (.var α) (.var w) (Q v))

end Main

theorem main_ind {k : Nat} (Fs : Fin k → Var) (α : Var)
    (hFs_ty : ∀ i, (Fs i).ty = Ty.nu) (hFs_inj : Function.Injective Fs)
    (hα_ty : α.ty = Ty.endo) :
    ∀ n : Nat, ∀ s : Term, rawSize s < n →
      (IsType00Subterm (List.ofFn Fs) α s → Good Fs α s) ∧
      (∀ z, IsBasicType00Chain (List.ofFn Fs) α z s → GoodChain Fs α s)
  | 0 => fun s hs => absurd hs (Nat.not_lt_zero _)
  | n + 1 => fun s hs => by
    have ih := main_ind Fs α hFs_ty hFs_inj hα_ty n
    have hσ : ∀ v, ∀ p ∈ σv Fs v, p.1.ty = Ty.nu ∧ freeVarOccurrences p.2 = [] := by
      intro v p hp
      obtain ⟨i, rfl⟩ := mem_σv hp
      exact ⟨hFs_ty i, fvo_churchNumeral _⟩
    have hvar : ∀ v (x : Var), x.ty ≠ Ty.nu → substMany (.var x) (σv Fs v) = .var x := by
      intro v x hx
      apply substMany_var_notin
      intro p hp e
      exact hx (e ▸ (hσ v p hp).1)
    have hlam : ∀ v (y : Var) b, y.ty ≠ Ty.nu →
        substMany (.lam y b) (σv Fs v) = .lam y (substMany b (σv Fs v)) := by
      intro v y b hy
      apply substMany_lam
      intro p hp
      exact ⟨fun e => hy (e ▸ (hσ v p hp).1), (hσ v p hp).2⟩
    have hF : ∀ v (i : Fin k), substMany (.var (Fs i)) (σv Fs v) = churchNumeral (v i) := by
      intro v i
      apply substMany_var_hit _ _ (fvo_churchNumeral _)
      · intro p hp; exact (hσ v p hp).2
      · simp only [σv, List.mem_map]; exact ⟨i, List.mem_finRange i, rfl⟩
      · intro p hp e
        obtain ⟨j, rfl⟩ := mem_σv hp
        have : j = i := hFs_inj e
        subst this; rfl
    have hαne : ∀ y : Var, y.ty = Ty.zero → α ≠ y := by
      intro y hy e
      have h' : α.ty = y.ty := by rw [e]
      rw [hα_ty, hy] at h'
      exact absurd h' (by decide)
    have hαnu : α.ty ≠ Ty.nu := by rw [hα_ty]; decide
    have hzeronu : ∀ y : Var, y.ty = Ty.zero → y.ty ≠ Ty.nu := by
      intro y hy; rw [hy]; decide
    constructor
    · intro h
      cases h with
      | basic hb =>
        cases hb with
        | alpha => exact Or.inl rfl
        | @appF F s' hFmem hs' =>
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hFmem
          have hsz : rawSize s' < n := by simp only [rawSize] at hs; omega
          have hgood := (ih s' hsz).1 hs'
          right
          rcases hgood with rfl | ⟨P', hP', hred⟩ | ⟨P', z', hP', hz'ty, hz'mem, hred⟩
          · left
            refine ⟨fun v => v i, IsPolynomial.proj i, ?_⟩
            intro v hv y hy
            rw [substMany_app, hF, hvar v α hαnu]
            obtain ⟨u, hu, _, hbeta⟩ := numeral_beta (v i) (.var α)
            exact ReducesTo.trans hbeta
              (reduces_rename_id (hαne u hu) (hαne y hy) (by rw [hu, hy]) _)
          · left
            refine ⟨fun v => v i * P' v, IsPolynomial.mul (IsPolynomial.proj i) hP', ?_⟩
            intro v hv y hy
            rw [substMany_app, hF]
            have h1 := hred v hv x₀ rfl
            obtain ⟨u, hu, _, hbeta⟩ :=
              numeral_beta (v i) (.lam x₀ (iterApp (.var α) (.var x₀) (P' v)))
            have h2 := ReducesTo.app (refl' (churchNumeral (v i))) h1
            have h3 := ReducesTo.lam u (iter_id (hαne x₀ rfl) (P' v) (.var u) (v i))
            exact ReducesTo.trans h2 (ReducesTo.trans hbeta (ReducesTo.trans h3
              (reduces_rename_id (hαne u hu) (hαne y hy) (by rw [hu, hy]) _)))
          · right
            refine ⟨P', z', hP', hz'ty, ?_, ?_⟩
            · simp only [freeVarOccurrences, List.mem_append]; exact Or.inr hz'mem
            · intro v hv y hy hyz
              rw [substMany_app, hF]
              let y₀ : Var := ⟨z'.id + 1, Ty.zero⟩
              have hy₀z : y₀ ≠ z' := by
                intro e; have h' := congrArg Var.id e; simp [y₀] at h'
              have h1 := hred v hv y₀ rfl hy₀z
              obtain ⟨u, hu, hufv, hbeta⟩ :=
                numeral_beta (v i) (.lam y₀ (iterApp (.var α) (.var z') (P' v)))
              have h2 := ReducesTo.app (refl' (churchNumeral (v i))) h1
              have h3 := ReducesTo.lam u
                (iter_const (hαne y₀ rfl) (Ne.symm hy₀z) (P' v) (.var u) (v i) (hv i))
              have hz'T : z' ∈ freeVarOccurrences
                  (.lam y₀ (iterApp (.var α) (.var z') (P' v))) := by
                simp only [freeVarOccurrences, List.mem_filter]
                refine ⟨(mem_fvo_iterApp _ _ _ _).mpr (Or.inr ?_), ?_⟩
                · simp [freeVarOccurrences]
                · exact bne_iff_ne.mpr (fun e => hy₀z e.symm)
              have huz : z' ≠ u := by
                intro e; apply hufv; rw [← e]; exact hz'T
              exact ReducesTo.trans h2 (ReducesTo.trans hbeta (ReducesTo.trans h3
                (reduces_rename_const (hαne u hu) huz (hαne y hy) (Ne.symm hyz)
                  (by rw [hu, hy]) _)))
      | @chainLam y z body hy hz hc =>
        have hsz : rawSize body < n := by simp only [rawSize] at hs; omega
        obtain ⟨Q, w, hQ, hwty, hwmem, hred⟩ := (ih body hsz).2 z hc
        right
        by_cases hwy : w = y
        · left
          refine ⟨Q, hQ, ?_⟩
          intro v hv y' hy'
          rw [hlam v y body (hzeronu y hy)]
          have h1 := ReducesTo.lam y (hred v hv)
          rw [hwy] at h1
          exact ReducesTo.trans h1
            (reduces_rename_id (hαne y hy) (hαne y' hy') (by rw [hy, hy']) _)
        · right
          refine ⟨Q, w, hQ, hwty, ?_, ?_⟩
          · simp only [freeVarOccurrences, List.mem_filter]
            exact ⟨hwmem, bne_iff_ne.mpr hwy⟩
          · intro v hv y' hy' hy'w
            rw [hlam v y body (hzeronu y hy)]
            exact ReducesTo.trans (ReducesTo.lam y (hred v hv))
              (reduces_rename_const (hαne y hy) hwy (hαne y' hy') (Ne.symm hy'w)
                (by rw [hy, hy']) _)
    · intro z h
      cases h with
      | base z hz =>
        refine ⟨fun _ => 0, z, IsPolynomial.const 0, hz, by simp [freeVarOccurrences], ?_⟩
        intro v hv
        rw [hvar v z (hzeronu z hz)]
        exact refl' _
      | @step z s₁ body hb hc =>
        have hsz1 : rawSize s₁ < n := by simp only [rawSize] at hs; omega
        have hsz2 : rawSize body < n := by simp only [rawSize] at hs; omega
        obtain ⟨Q', w', hQ', hw'ty, hw'mem, hred'⟩ := (ih body hsz2).2 z hc
        have hgood := (ih s₁ hsz1).1 (IsType00Subterm.basic hb)
        rcases hgood with rfl | ⟨P, hP, hred⟩ | ⟨P, z₁, hP, hz₁ty, hz₁mem, hred⟩
        · refine ⟨fun v => Q' v + 1, w', IsPolynomial.add hQ' (IsPolynomial.const 1), hw'ty,
            ?_, ?_⟩
          · simp only [freeVarOccurrences, List.mem_append]; exact Or.inr hw'mem
          · intro v hv
            rw [substMany_app, hvar v α hαnu]
            exact ReducesTo.app (refl' _) (hred' v hv)
        · refine ⟨fun v => P v + Q' v, w', IsPolynomial.add hP hQ', hw'ty, ?_, ?_⟩
          · simp only [freeVarOccurrences, List.mem_append]; exact Or.inr hw'mem
          · intro v hv
            rw [substMany_app]
            have h1 := hred v hv x₀ rfl
            have h2 := ReducesTo.app h1 (hred' v hv)
            have h3 := ReducesTo.beta x₀ (iterApp (.var α) (.var x₀) (P v))
              (iterApp (.var α) (.var w') (Q' v))
            rw [subst_iterApp, subst_var_ne (hαne x₀ rfl), subst_var_eq, iterApp_add] at h3
            exact ReducesTo.trans h2 h3
        · refine ⟨P, z₁, hP, hz₁ty, ?_, ?_⟩
          · simp only [freeVarOccurrences, List.mem_append]; exact Or.inl hz₁mem
          · intro v hv
            rw [substMany_app]
            let y₀ : Var := ⟨z₁.id + 1, Ty.zero⟩
            have hy₀z : y₀ ≠ z₁ := by
              intro e; have h' := congrArg Var.id e; simp [y₀] at h'
            have h1 := hred v hv y₀ rfl hy₀z
            have h2 := ReducesTo.app h1 (hred' v hv)
            have h3 := ReducesTo.beta y₀ (iterApp (.var α) (.var z₁) (P v))
              (iterApp (.var α) (.var w') (Q' v))
            rw [subst_iterApp, subst_var_ne (hαne y₀ rfl), subst_var_ne (Ne.symm hy₀z)] at h3
            exact ReducesTo.trans h2 h3

end P2M_8057498b

theorem solution
    (k : Nat) (Fs : Fin k → Var) (α : Var)
    (hFs_ty : ∀ i : Fin k, (Fs i).ty = Ty.nu)
    (hFs_inj : Function.Injective Fs)
    (hα_ty : α.ty = Ty.endo)
    (s : Term)
    (hs : IsType00Subterm (List.ofFn Fs) α s) :
    s = .var α ∨
    ∃ (P : (Fin k → Nat) → Nat) (z : Var),
      IsPolynomial P ∧
      z.ty = .zero ∧
      ∀ v : Fin k → Nat,
        (∀ i : Fin k, v i ≠ 0) →
        ∃ y : Var,
          y.ty = .zero ∧
          (z = y ∨ z ∈ freeVars s) ∧
          ReducesTo
            (substMany s ((List.finRange k).map (fun i => (Fs i, churchNumeral (v i)))))
            (.lam y (iterApp (.var α) (.var z) (P v))) := by
  have hgood := (P2M_8057498b.main_ind Fs α hFs_ty hFs_inj hα_ty (rawSize s + 1) s
    (Nat.lt_succ_self _)).1 hs
  rcases hgood with h | ⟨P, hP, hred⟩ | ⟨P, z, hP, hzty, hzmem, hred⟩
  · exact Or.inl h
  · right
    refine ⟨P, P2M_8057498b.x₀, hP, rfl, ?_⟩
    intro v hv
    exact ⟨P2M_8057498b.x₀, rfl, Or.inl rfl, hred v hv _ rfl⟩
  · right
    refine ⟨P, z, hP, hzty, ?_⟩
    intro v hv
    refine ⟨⟨z.id + 1, Ty.zero⟩, rfl, Or.inr (List.mem_eraseDups.mpr hzmem), hred v hv _ rfl ?_⟩
    intro e; have h' := congrArg Var.id e; simp at h'
