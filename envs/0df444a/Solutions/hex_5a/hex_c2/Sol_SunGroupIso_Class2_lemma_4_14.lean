-- Prove2me | solution 1 for SunGroupIso.Class2.lemma_4_14
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T16:54:18.129312+00:00
-- url     : https://prove2.me/submissions/19019c14-7705-484a-908f-73df081fff2e

import Mathlib
import Definitions.hex_f4.hex_bc.Def_GroupIsoPoly_encPair
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_f7.hex_f5.Def_SunGroupIso_Class2_Restriction

set_option autoImplicit false

open scoped Classical commutatorElement

namespace TMSufAux

open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Number of push/pop nodes of a statement (an upper bound on the pops of one step). -/
def sz : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => sz q + 1
  | .peek _ _ q => sz q
  | .pop _ _ q => sz q + 1
  | .load _ q => sz q
  | .branch _ q₁ q₂ => sz q₁ + sz q₂
  | .goto _ => 0
  | .halt => 0

theorem drop_suffix_drop {α : Type} (l : List α) {m n : ℕ} (h : m ≤ n) : l.drop n <:+ l.drop m := by
  have : l.drop n = (l.drop m).drop (n - m) := by
    rw [List.drop_drop]; congr 1; omega
  rw [this]
  exact List.drop_suffix _ _

theorem suffix_drop_drop {α : Type} {u w : List α} (h : u <:+ w) (j : ℕ) : u.drop j <:+ w.drop j := by
  refine List.suffix_of_suffix_length_le ((List.drop_suffix _ _).trans h) (List.drop_suffix _ _) ?_
  have := h.length_le
  simp only [List.length_drop]
  omega

theorem drop_succ_suffix_cons {α : Type} (x : α) (l : List α) (n : ℕ) : l.drop (n + 1) <:+ (x :: l).drop n := by
  refine List.suffix_of_suffix_length_le ((List.drop_suffix _ _).trans (List.suffix_cons _ _))
    (List.drop_suffix _ _) ?_
  simp only [List.length_drop, List.length_cons]
  omega

theorem stepAux_suf (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)) (k : K),
    (S k).drop (sz q) <:+ (TM2.stepAux q v S).stk k := by
  induction q with
  | push k' f q ih =>
    intro v S k
    simp only [TM2.stepAux, sz]
    refine List.IsSuffix.trans ?_ (ih v _ k)
    by_cases h : k = k'
    · subst h
      rw [Function.update_self]
      exact drop_succ_suffix_cons _ _ _
    · rw [Function.update_of_ne h]
      exact drop_suffix_drop _ (Nat.le_succ _)
  | peek k' f q ih => intro v S k; simp only [TM2.stepAux, sz]; exact ih _ S k
  | pop k' f q ih =>
    intro v S k
    simp only [TM2.stepAux, sz]
    refine List.IsSuffix.trans ?_ (ih _ _ k)
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.drop_tail]
    · rw [Function.update_of_ne h]
      exact drop_suffix_drop _ (Nat.le_succ _)
  | load a q ih => intro v S k; simp only [TM2.stepAux, sz]; exact ih _ S k
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S k
    simp only [TM2.stepAux, sz]
    cases f v
    · simp only [cond_false]
      exact (drop_suffix_drop _ (Nat.le_add_left _ _)).trans (ih₂ v S k)
    · simp only [cond_true]
      exact (drop_suffix_drop _ (Nat.le_add_right _ _)).trans (ih₁ v S k)
  | goto f => intro v S k; simp [TM2.stepAux, sz]
  | halt => intro v S k; simp [TM2.stepAux, sz]

theorem step_suf (tm : FinTM2) :
    ∀ (c c' : tm.Cfg), tm.step c = some c' → ∀ k,
      (c.stk k).drop ((@Finset.univ _ tm.ΛFin).sum (fun l => sz (tm.m l))) <:+ c'.stk k := by
  let _ := tm.ΛFin
  rintro ⟨l, v, S⟩ c' h k
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    have h' : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    subst h'
    have hle : sz (tm.m l) ≤ ∑ l', sz (tm.m l') :=
      Finset.single_le_sum (f := fun l' => sz (tm.m l')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    exact (drop_suffix_drop _ hle).trans (stepAux_suf (tm.m l) v S k)

theorem iter_none (tm : FinTM2) (n : ℕ) : (flip bind tm.step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem iter_suf (tm : FinTM2) (B : ℕ)
    (hB : ∀ c c' : tm.Cfg, tm.step c = some c' → ∀ k, (c.stk k).drop B <:+ c'.stk k) :
    ∀ (n : ℕ) (c c' : tm.Cfg), (flip bind tm.step)^[n] (some c) = some c' → ∀ k,
      (c.stk k).drop (n * B) <:+ c'.stk k := by
  intro n
  induction n with
  | zero => intro c c' h k; simp at h; subst h; simp
  | succ n ih =>
    intro c c' h k
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some c' at h
    cases hc : tm.step c with
    | none => rw [hc, iter_none] at h; exact absurd h (by simp)
    | some c₁ =>
      rw [hc] at h
      have h1 := suffix_drop_drop (hB c c₁ hc k) (n * B)
      have h2 := ih c₁ c' h k
      have e : (c.stk k).drop ((n + 1) * B) = ((c.stk k).drop B).drop (n * B) := by
        rw [List.drop_drop]; congr 1; ring
      rw [e]
      exact h1.trans h2

theorem initList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk tm.k₀ = s := by
  simp [initList]

theorem haltList_stk_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) (k : tm.K) (h : k = tm.k₁) :
    (haltList tm s).stk k = s.map (fun x => cast (congrArg tm.Γ h.symm) x) := by
  subst h
  simp [haltList]

theorem haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) (k : tm.K) (h : ¬ k = tm.k₁) :
    (haltList tm s).stk k = [] := by
  simp [haltList, h]

theorem outputs_suffix (M : Turing.TM2ComputableAux Bool Bool) : ∃ B : ℕ, ∀ (inp out : List Bool) (t : ℕ),
    HMBinPacking.OutputsWithin M inp out t → ∃ ψ : Bool → Bool, inp.drop (t * B) <:+ out.map ψ := by
  refine ⟨(@Finset.univ _ M.tm.ΛFin).sum (fun l => sz (M.tm.m l)), ?_⟩
  rintro inp out t ⟨h⟩
  have hev := h.evals_in_steps
  have hst := h.steps_le_m
  simp only [Option.map_some] at hev
  have hiter := iter_suf M.tm _ (step_suf M.tm) h.steps _ _ hev M.tm.k₀
  rw [initList_stk] at hiter
  have hmono := drop_suffix_drop (inp.map M.inputAlphabet.symm)
    (Nat.mul_le_mul_right ((@Finset.univ _ M.tm.ΛFin).sum (fun l => sz (M.tm.m l))) hst)
  have hsuf := hmono.trans hiter
  rw [← List.map_drop] at hsuf
  by_cases hk : M.tm.k₀ = M.tm.k₁
  · rw [haltList_stk_eq _ _ _ hk] at hsuf
    refine ⟨fun b => M.inputAlphabet (cast (congrArg M.tm.Γ hk.symm) (M.outputAlphabet.symm b)), ?_⟩
    have := hsuf.map M.inputAlphabet
    simpa [List.map_map, Function.comp_def] using this
  · rw [haltList_stk_ne _ _ _ hk, List.suffix_nil, List.map_eq_nil_iff] at hsuf
    exact ⟨id, by rw [hsuf]; exact List.nil_suffix⟩

end TMSufAux

namespace S5Aux

open SunGroupIso.Class2

theorem hr2c : ∀ g : DihedralGroup 4, g * DihedralGroup.r 2 = DihedralGroup.r 2 * g := by decide

theorem hcomm : ∀ x y : DihedralGroup 4, x * y * x⁻¹ * y⁻¹ = 1 ∨
    x * y * x⁻¹ * y⁻¹ = DihedralGroup.r 2 := by decide

theorem hnc : DihedralGroup.r 1 * DihedralGroup.sr 0 ≠
    DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup 4) := by decide

theorem hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
  rw [DihedralGroup.nat_card]
  norm_num

theorem hclass : IsPGroupClass2 2 (DihedralGroup 4) := by
  refine ⟨IsPGroup.of_card hcard, ?_, ⟨_, _, hnc⟩⟩
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_center_iff, commutatorElement_def]
  intro c
  rcases hcomm a b with h | h
  · rw [h, one_mul, mul_one]
  · rw [h]; exact hr2c c

/-- A labelling of `D₄` in which the identity carries the last label `7`. -/
theorem exists_label : ∃ e : DihedralGroup 4 ≃ Fin 8, e.symm (Fin.last 7) = 1 := by
  let e₀ : DihedralGroup 4 ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp [DihedralGroup.card])
  refine ⟨(Equiv.swap 1 (e₀.symm (Fin.last 7))).trans e₀, ?_⟩
  simp [Equiv.symm_swap]

theorem encOn_last {G : Type} {n : ℕ} (e : G ≃ Fin (n + 1)) (S : Set G) (f : G → List Bool)
    (h : e.symm (Fin.last n) ∈ S) : f (e.symm (Fin.last n)) <:+ encOn e S f := by
  unfold encOn
  rw [List.ofFn_succ_last, List.flatten_append]
  simp only [if_pos h, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact List.suffix_append _ _

theorem flat_rep : ∀ κ : ℕ, (List.replicate κ [false]).flatten = List.replicate κ false
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, flat_rep k]

theorem encVec_zero (q κ : ℕ) :
    encVec encZMod (0 : Fin κ → ZMod q) = ExponomialAssortment.FPTAS.encodeNat κ ++ List.replicate κ false := by
  have h : List.ofFn (0 : Fin κ → ZMod q) = List.replicate κ (0 : ZMod q) := List.ofFn_const κ (0 : ZMod q)
  have h2 : encZMod (0 : ZMod q) = [false] := by
    simp [encZMod, ExponomialAssortment.FPTAS.encodeNat]
  simp only [encVec, encList, h, List.length_replicate, List.map_replicate, h2, flat_rep]

theorem out_suffix {α : Type} (f : α → List Bool) (L₀ : List α) (x : α) (W : List Bool)
    (hW : W <:+ f x) : W <:+ encList f (L₀.concat x) :=
  hW.trans ⟨ExponomialAssortment.FPTAS.encodeNat (L₀.concat x).length ++ (L₀.map f).flatten, by
    simp [encList, List.concat_eq_append]⟩

theorem inp_suffix (P : List Bool) (j : ℕ) : [true, true, false] <:+ (P ++ encUnary (j + 2)).drop j := by
  have : P ++ encUnary (j + 2) = (P ++ List.replicate j true) ++ [true, true, false] := by
    simp [encUnary, List.replicate_add, List.append_assoc]
  rw [this, List.drop_append_of_le_length (by simp)]
  exact List.suffix_append _ _

theorem suf_eq {α : Type} {l₁ l₂ l : List α} (h₁ : l₁ <:+ l) (h₂ : l₂ <:+ l)
    (hl : l₁.length = l₂.length) : l₁ = l₂ :=
  (List.suffix_of_suffix_length_le h₁ h₂ hl.le).eq_of_length hl

theorem final_contra (ψ : Bool → Bool) (κ : ℕ) (hκ : 0 < κ) (O : List Bool)
    (h1 : [true, true, false] <:+ O.map ψ)
    (h2 : ExponomialAssortment.FPTAS.encodeNat κ ++ List.replicate κ false <:+ O) : False := by
  have h2' := h2.map ψ
  rcases Nat.lt_or_ge κ 2 with hk | hk
  · obtain rfl : κ = 1 := by omega
    have h3 : [ψ false, ψ true, ψ false] <:+
        (ExponomialAssortment.FPTAS.encodeNat 1 ++ List.replicate 1 false).map ψ := by
      simp only [ExponomialAssortment.FPTAS.encodeNat, Nat.one_bits]
      exact List.suffix_cons _ _
    have := suf_eq h1 (h3.trans h2') rfl
    cases hψ : ψ false <;> simp [hψ] at this
  · obtain ⟨j, rfl⟩ : ∃ j, κ = j + 2 := ⟨κ - 2, by omega⟩
    have h3 : [ψ false, ψ false] <:+
        (ExponomialAssortment.FPTAS.encodeNat (j + 2) ++ List.replicate (j + 2) false).map ψ :=
      ⟨(ExponomialAssortment.FPTAS.encodeNat (j + 2) ++ List.replicate j false).map ψ, by
        simp [List.replicate_add, List.append_assoc]⟩
    have h4 : [true, false] <:+ O.map ψ := (List.suffix_cons _ _).trans h1
    have := suf_eq h4 (h3.trans h2') rfl
    cases hψ : ψ false <;> simp [hψ] at this

end S5Aux

open SunGroupIso.Class2

open ExponomialAssortment.FPTAS (encodeNat)
open GroupIsoPoly (encPair cayley)

theorem solution : ¬ (∃ M : Turing.TM2ComputableAux Bool Bool, ∃ C : ℕ,
      ∀ (p n N : ℕ) (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
        (eG : G ≃ Fin N) (eH : H ≃ Fin N) (δ : ℕ),
        p.Prime → IsPGroupClass2 p G → IsPGroupClass2 p H → Nat.card G = p ^ n → 0 < δ →
        Nonempty (Subgroup.center G ≃* Subgroup.center H) → Nonempty (Qt G ≃* Qt H) →
        let K : ℕ := ppow p (C * (n : ℝ) ^ ((17 : ℝ) / 9) * Real.log p ^ ((8 : ℝ) / 9))
        let s : ℝ := C * (δ : ℝ) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 9) * Real.log p ^ 2
        let inp : List Bool := encPair N (cayley eG) (cayley eH) ++ encUnary δ
        ∃ L : List (Σ κ : ℕ, (G → Fin κ → ZMod (p ^ δ)) × (H → Fin κ → ZMod (p ^ δ))),
          L.length ≤ K ∧
          (∀ κ lam lam', ⟨κ, lam, lam'⟩ ∈ L →
            0 < κ ∧ κ ≤ n ^ 2 ∧
            (∀ g ∈ Dsub p δ G, ∀ g' ∈ Dsub p δ G, lam (g * g') = lam g + lam g') ∧
            (∀ h ∈ Dsub p δ H, ∀ h' ∈ Dsub p δ H, lam' (h * h') = lam' h + lam' h') ∧
            ∃ J : Subgroup G, J ≤ Dsub p δ G ∧ Subgroup.center G ≤ J ∧
              (∃ S : List G, (S.length : ℝ) ≤ s ∧ (∀ x ∈ S, x ∈ Dsub p δ G) ∧
                Subgroup.closure ((J : Set G) ∪ {x | x ∈ S}) = Dsub p δ G) ∧
              (∃ S : List G, (S.length : ℝ) ≤ s ∧
                Subgroup.closure {x | x ∈ S} =
                  Subgroup.closure {c | ∃ g ∈ Dsub p δ G, lam g = 0 ∧ ∃ j ∈ J, c = ⁅g, j⁆})) ∧
          (Nonempty (G ≃* H) →
            ∃ κ lam lam', ⟨κ, lam, lam'⟩ ∈ L ∧ ∃ f : G ≃* H,
              (Dsub p δ G).map f.toMonoidHom = Dsub p δ H ∧ ∀ g ∈ Dsub p δ G, lam g = lam' (f g)) ∧
          HMBinPacking.OutputsWithin M inp
            (encList (fun x => encodeNat x.1 ++ encLabel eG p δ x.2.1 ++ encLabel eH p δ x.2.2) L)
            (K)) := by
  rintro ⟨M, C, H⟩
  obtain ⟨B, hB⟩ := TMSufAux.outputs_suffix M
  obtain ⟨e, he⟩ := S5Aux.exists_label
  have h := H 2 3 8 (DihedralGroup 4) (DihedralGroup 4) e e
    (ppow 2 ((C : ℝ) * ((3 : ℕ) : ℝ) ^ ((17 : ℝ) / 9) * Real.log ((2 : ℕ) : ℝ) ^ ((8 : ℝ) / 9)) * B + 2)
    Nat.prime_two S5Aux.hclass S5Aux.hclass S5Aux.hcard (by omega) ⟨MulEquiv.refl _⟩ ⟨MulEquiv.refl _⟩
  generalize ppow 2 ((C : ℝ) * ((3 : ℕ) : ℝ) ^ ((17 : ℝ) / 9) * Real.log ((2 : ℕ) : ℝ) ^ ((8 : ℝ) / 9)) = X at h
  obtain ⟨L, -, hprop, hiso, hout⟩ := h
  obtain ⟨ψ, hψ⟩ := hB _ _ _ hout
  obtain ⟨κ₀, lam₀, lam₀', hmem₀, -⟩ := hiso ⟨MulEquiv.refl _⟩
  rcases List.eq_nil_or_concat L with rfl | ⟨L₀, ⟨κ, lam, lam'⟩, rfl⟩
  · simp at hmem₀
  · obtain ⟨hκ, -, -, hadd', -⟩ := hprop κ lam lam' (by simp)
    have h1 : lam' 1 = 0 := by
      have h0 := hadd' 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
      rw [mul_one] at h0
      have h0' : lam' 1 + 0 = lam' 1 + lam' 1 := by rw [add_zero]; exact h0
      exact (add_left_cancel h0').symm
    have hlast : encVec encZMod (lam' (e.symm (Fin.last 7))) <:+ encLabel e 2 (X * B + 2) lam' :=
      S5Aux.encOn_last e _ (fun x => encVec encZMod (lam' x)) (by rw [he]; exact Subgroup.one_mem _)
    rw [he, h1, S5Aux.encVec_zero] at hlast
    have hW : encodeNat κ ++ List.replicate κ false <:+
        encodeNat κ ++ encLabel e 2 (X * B + 2) lam ++ encLabel e 2 (X * B + 2) lam' :=
      hlast.trans (List.suffix_append _ _)
    exact S5Aux.final_contra ψ κ hκ _ ((S5Aux.inp_suffix _ _).trans hψ)
      (S5Aux.out_suffix _ _ _ _ hW)
