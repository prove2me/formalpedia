-- Prove2me | solution 1 for LimitsLifting.Approximation.proposition_4_15
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:48:09.417126+00:00
-- url     : https://prove2.me/submissions/a22bea4c-a98f-491a-84ce-1c38e73139a0

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
import Definitions.hex_db.hex_bd.Def_LimitsLifting_Approximation_ApproxModel
import Definitions.hex_f4.hex_95.Def_LimitsLifting_Approximation_CanonicalCover
import Definitions.hex_63.hex_48.Def_LimitsLifting_Approximation_RectangleScheme

open MultiplierAssoc206.Resolution LimitsLifting.Approximation

namespace LL415

open Classical

/-- Straight-line evaluation: the `k`-th value is computed from the first `k` values. -/
lemma foldl_spec {G V : Type*} (H : List V → G → V) : ∀ l : List G,
    (l.foldl (fun acc g => acc ++ [H acc g]) []).length = l.length ∧
    ∀ k (h1 : k < (l.foldl (fun acc g => acc ++ [H acc g]) []).length) (h2 : k < l.length),
      (l.foldl (fun acc g => acc ++ [H acc g]) [])[k] =
        H ((l.foldl (fun acc g => acc ++ [H acc g]) []).take k) l[k] := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l g ih =>
    obtain ⟨hlen, hk⟩ := ih
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set L := l.foldl (fun acc g => acc ++ [H acc g]) []
    refine ⟨by simp [hlen], ?_⟩
    intro k h1 h2
    simp only [List.length_append, List.length_singleton] at h1 h2
    rcases Nat.lt_or_ge k L.length with hkL | hkL
    · rw [List.getElem_append_left hkL, hk k hkL (by omega),
        List.take_append_of_le_length hkL.le, List.getElem_append_left (by omega)]
    · have hk' : k = L.length := by omega
      subst hk'
      simp [hlen]

lemma mem_vars {n : ℕ} {C : Clause (Fin n)} {i : Fin n} {b : Bool} (h : (i, b) ∈ C) :
    i ∈ clauseVars C := by
  unfold clauseVars; simp only [Finset.mem_image]; exact ⟨(i, b), h, rfl⟩

lemma vars_sign {n : ℕ} {C : Clause (Fin n)} {i : Fin n} (h : i ∈ clauseVars C) :
    ∃ b, (i, b) ∈ C := by
  unfold clauseVars at h; simp only [Finset.mem_image] at h
  obtain ⟨⟨j, b⟩, hl, rfl⟩ := h; exact ⟨b, hl⟩

lemma sign_unique {n : ℕ} {C : Clause (Fin n)} (hC : ¬ IsTautology C) {j : Fin n} {b b' : Bool}
    (h : (j, b) ∈ C) (h' : (j, b') ∈ C) : b = b' := by
  by_contra hne
  apply hC
  refine ⟨j, ?_, ?_⟩
  · cases b <;> cases b' <;> simp_all
  · cases b <;> cases b' <;> simp_all

/-- `A`- and `B`-images are disjoint for an unsatisfiable CNF. -/
lemma encA_ne_encB {n m : ℕ} {F : CNF (Fin n)} (hF : StandingCNF F) (x : AliceIn n m)
    (y : BobIn n m) : encA F x ≠ encB F y := by
  intro h
  obtain ⟨C, hC, hfal⟩ : ∃ C ∈ F, ¬ ClauseSat (gadget x y) C := by
    have := hF.1 (gadget x y)
    unfold CNFSat at this
    push Not at this
    exact this
  let c : Coord m F := ⟨⟨C, hC⟩, fun j => x j.1⟩
  have h1 := congrFun h c
  have hA : encA F x c = true := by simp [encA, canonRect, c]
  have hB : encB F y c = false := by
    simp only [encB, canonRect, Finset.mem_filter, Finset.mem_univ, true_and, c,
      Bool.not_eq_false', decide_eq_true_eq]
    rintro ⟨l, hl, hs⟩
    apply hfal
    refine ⟨l, hl, ?_⟩
    unfold LitSat gadgetOnClause at hs
    unfold LitSat gadget
    rw [dif_pos (mem_vars hl)] at hs
    exact hs
  rw [hA, hB] at h1
  exact Bool.noConfusion h1

lemma rect_input {n m : ℕ} {F : CNF (Fin n)} (c : Coord m F) :
    rectOf (inputFn c) = canonRect c := by
  simp only [rectOf, inputFn, encA, encB, canonRect]
  ext x
  · simp
  · simp

/-- A positive input coordinate is non-constant on `Z_{m,n}`. -/
lemma input_nonconst {n m : ℕ} (hm : 1 ≤ m) {F : CNF (Fin n)} (hF : StandingCNF F)
    (c : Coord m F) :
    inputFn c ≠ (fun _ => false) ∧ inputFn c ≠ (fun _ => true) := by
  obtain ⟨⟨C, hCF⟩, α⟩ := c
  have hC : ¬ IsTautology C := hF.2.2 C hCF
  let x0 : AliceIn n m := fun j => if h : j ∈ clauseVars C then α ⟨j, h⟩ else ⟨0, hm⟩
  let y0 : BobIn n m := fun i a =>
    if h : i ∈ clauseVars C then !(Classical.choose (vars_sign h)) else false
  constructor
  · intro h
    have := congrFun h ⟨encA F x0, Or.inl ⟨x0, rfl⟩⟩
    simp only [inputFn, encA, canonRect, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_false_iff_not] at this
    apply this
    intro i
    simp [x0, dif_pos i.2]
  · intro h
    have := congrFun h ⟨encB F y0, Or.inr ⟨y0, rfl⟩⟩
    simp only [inputFn, encB, canonRect, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true', decide_eq_false_iff_not, not_not] at this
    obtain ⟨⟨j, s⟩, hl, hs⟩ := this
    have hj := mem_vars hl
    unfold LitSat gadgetOnClause at hs
    simp only [dif_pos hj, y0] at hs
    have := sign_unique hC (Classical.choose_spec (vars_sign hj)) hl
    rw [this] at hs
    cases s <;> simp at hs


section circ
variable {n m : ℕ} {F : CNF (Fin n)}

noncomputable def litV : Coord m F → Bool → (liftDomain m F → Bool) :=
  fun c b => if b then inputFn c else fun z => !inputFn c z

noncomputable def constV : Bool → (liftDomain m F → Bool) := fun b _ => b

lemma L_spec (σ : RectScheme n m) (w : ℝ) (B : Circuit (Coord m F)) :
    (approxGateValues σ w B).length = B.gates.length ∧
    ∀ k (h1 : k < (approxGateValues σ w B).length) (h2 : k < B.gates.length),
      (approxGateValues σ w B)[k] =
        (if (B.gates[k]).1 then approxOp σ w true else approxOp σ w false)
          ((B.gates[k]).2.1.value litV constV ((approxGateValues σ w B).take k))
          ((B.gates[k]).2.2.value litV constV ((approxGateValues σ w B).take k)) :=
  foldl_spec (fun acc (g : Bool × Operand (Coord m F) × Operand (Coord m F)) =>
    (if g.1 then approxOp σ w true else approxOp σ w false)
      (g.2.1.value litV constV acc) (g.2.2.value litV constV acc)) B.gates

lemma value_take {V : Type} (litV' : Coord m F → Bool → V) (constV' : Bool → V) (L : List V)
    (o : Operand (Coord m F)) (k : ℕ) (ho : o.RefsBelow k) :
    o.value litV' constV' (L.take k) = o.value litV' constV' L := by
  cases o with
  | lit i b => rfl
  | const b => rfl
  | gate j =>
    simp only [Operand.RefsBelow] at ho
    simp only [Operand.value, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos ho]

lemma approxOp_eval (σ : RectScheme n m) (w : ℝ) (b : Bool) (g h : liftDomain m F → Bool)
    (hg : g ≠ (fun _ => false) ∧ g ≠ (fun _ => true))
    (hh : h ≠ (fun _ => false) ∧ h ≠ (fun _ => true)) (z : liftDomain m F) :
    approxOp σ w b g h z =
      (if ∃ x ∈ (σ w (rectOf (fun z => (if b then (· && ·) else (· || ·)) (g z) (h z))).1
            (rectOf (fun z => (if b then (· && ·) else (· || ·)) (g z) (h z))).2).Xerr,
            encA F x = z.1 then false
       else if ∃ y ∈ (σ w (rectOf (fun z => (if b then (· && ·) else (· || ·)) (g z) (h z))).1
            (rectOf (fun z => (if b then (· && ·) else (· || ·)) (g z) (h z))).2).Yerr,
            encB F y = z.1 then true
       else (if b then (· && ·) else (· || ·)) (g z) (h z)) := by
  unfold approxOp
  have hn : ¬ (g = (fun _ => false) ∨ g = (fun _ => true) ∨ h = (fun _ => false) ∨
      h = (fun _ => true)) := by
    rintro (h1 | h1 | h1 | h1)
    · exact hg.1 h1
    · exact hg.2 h1
    · exact hh.1 h1
    · exact hh.2 h1
  simp only [if_neg hn]


lemma L_getD (σ : RectScheme n m) (w : ℝ) (B : Circuit (Coord m F)) (j : ℕ)
    (hj : j < B.gates.length) :
    (approxGateValues σ w B).getD j (constV false) =
      (approxGateValues σ w B)[j]'(by rw [(L_spec σ w B).1]; exact hj) := by
  rw [List.getD_eq_getElem]

/-- Operands of gates are non-constant functions. -/
lemma oper_nonconst (hm : 1 ≤ m) (hF : StandingCNF F) (σ : RectScheme n m) (w : ℝ)
    (B : Circuit (Coord m F)) (hnc : NoConstantGates σ w B) (o : Operand (Coord m F))
    (hlit : ∀ c, o ≠ .lit c false) (hconst : ∀ b, o ≠ .const b)
    (hgate : ∀ j, o = .gate j → j < B.gates.length) :
    approxOperandValue σ w B o ≠ (fun _ => false) ∧
      approxOperandValue σ w B o ≠ (fun _ => true) := by
  cases o with
  | lit c b =>
    cases b
    · exact absurd rfl (hlit c)
    · exact input_nonconst hm hF c
  | const b => exact absurd rfl (hconst b)
  | gate j =>
    have hj := hgate j rfl
    show (approxGateValues σ w B).getD j (constV false) ≠ _ ∧
      (approxGateValues σ w B).getD j (constV false) ≠ _
    rw [L_getD σ w B j hj]
    exact hnc _ (List.getElem_mem _)


lemma child_cover (hm : 1 ≤ m) (hF : StandingCNF F) (K : ℝ) (σ : RectScheme n m)
    (hσ : IsRectangleScheme n m K σ) (w : ℝ) (hw0 : 0 < w) (hwn : w ≤ n)
    (B : Circuit (Coord m F)) (hWF : B.WellFormed) (hmono : B.IsMonotone)
    (hcf : B.ConstantFree) (hnc : NoConstantGates σ w B) (o : Operand (Coord m F))
    (hlit : ∀ c, o ≠ .lit c false) (hconst : ∀ b, o ≠ .const b)
    (hgate : ∀ j, o = .gate j → j < B.gates.length) (x : AliceIn n m) (y : BobIn n m)
    (hx : approxOperandValue σ w B o ⟨encA F x, Or.inl ⟨x, rfl⟩⟩ = true)
    (hy : approxOperandValue σ w B o ⟨encB F y, Or.inr ⟨y, rfl⟩⟩ = false) :
    ∃ q ∈ nodeStructuredPieces σ w B o, x ∈ q.2.1 ∧ y ∈ q.2.2 := by
  cases o with
  | const b => exact absurd rfl (hconst b)
  | lit c b =>
    cases b
    · exact absurd rfl (hlit c)
    refine ⟨_, Finset.mem_singleton_self _, ?_, ?_⟩
    · change (if true then inputFn c else fun z => !inputFn c z) _ = true at hx
      simpa [inputFn, encA] using hx
    · change (if true then inputFn c else fun z => !inputFn c z) _ = false at hy
      simpa [inputFn, encB] using hy
  | gate j =>
    have hj := hgate j rfl
    have hL := (L_spec σ w B).2 j (by rw [(L_spec σ w B).1]; exact hj) hj
    set gj := B.gates[j] with hgj
    have hgjmem : gj ∈ B.gates := List.getElem_mem _
    have hrefs := hWF.1 j hj
    have hv1 := value_take litV constV (approxGateValues σ w B) gj.2.1 j hrefs.1
    have hv2 := value_take litV constV (approxGateValues σ w B) gj.2.2 j hrefs.2
    rw [hv1, hv2] at hL
    -- the operands of gate `j` are non-constant
    have hgate' : ∀ (o' : Operand (Coord m F)), o'.RefsBelow j →
        ∀ j', o' = .gate j' → j' < B.gates.length := by
      intro o' ho' j' he; subst he; simp only [Operand.RefsBelow] at ho'; omega
    have hu1 := oper_nonconst hm hF σ w B hnc gj.2.1 (fun c => (hmono.1 gj hgjmem).1 c)
      (fun b => (hcf.1 gj hgjmem).1 b) (hgate' _ hrefs.1)
    have hu2 := oper_nonconst hm hF σ w B hnc gj.2.2 (fun c => (hmono.1 gj hgjmem).2 c)
      (fun b => (hcf.1 gj hgjmem).2 b) (hgate' _ hrefs.2)
    have hval : approxOperandValue σ w B (.gate j) =
        approxOp σ w gj.1 (approxOperandValue σ w B gj.2.1) (approxOperandValue σ w B gj.2.2) := by
      show (approxGateValues σ w B).getD j (constV false) = _
      rw [L_getD σ w B j hj, hL]
      cases gj.1 <;> rfl
    have hstar : gateStar σ w B j = rectOf (fun z => (if gj.1 then (· && ·) else (· || ·))
        (approxOperandValue σ w B gj.2.1 z) (approxOperandValue σ w B gj.2.2 z)) := by
      unfold gateStar
      rw [List.getElem?_eq_getElem hj]
    rw [hval, approxOp_eval σ w _ _ _ hu1 hu2] at hx hy
    simp only [nodeStructuredPieces, hstar]
    set ex := (fun z => (if gj.1 then (· && ·) else (· || ·))
        (approxOperandValue σ w B gj.2.1 z) (approxOperandValue σ w B gj.2.2 z)) with hex
    set e := σ w (rectOf ex).1 (rectOf ex).2 with he
    have hxe : x ∉ e.Xerr := by
      intro hxe
      rw [if_pos ⟨x, hxe, rfl⟩] at hx
      exact Bool.noConfusion hx
    have hnA : ¬ ∃ x' ∈ e.Xerr, encA F x' = encB F y := by
      rintro ⟨x', -, h⟩; exact encA_ne_encB hF x' y h
    have hnB : ¬ ∃ y' ∈ e.Yerr, encB F y' = encA F x := by
      rintro ⟨y', -, h⟩; exact encA_ne_encB hF x y' h.symm
    have hye : y ∉ e.Yerr := by
      intro hye
      rw [if_neg hnA, if_pos ⟨y, hye, rfl⟩] at hy
      exact Bool.noConfusion hy
    have hxA : ¬ ∃ x' ∈ e.Xerr, encA F x' = encA F x := by
      rintro ⟨x', hx', h⟩
      rw [if_pos ⟨x', hx', h⟩] at hx
      exact Bool.noConfusion hx
    have hyB : ¬ ∃ y' ∈ e.Yerr, encB F y' = encB F y := by
      rintro ⟨y', hy', h⟩
      rw [if_neg hnA, if_pos ⟨y', hy', h⟩] at hy
      exact Bool.noConfusion hy
    rw [if_neg hxA, if_neg hnB] at hx
    rw [if_neg hnA, if_neg hyB] at hy
    have hxS : x ∈ (rectOf ex).1 := by
      simp only [rectOf, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
    have hyT : y ∈ (rectOf ex).2 := by
      simp only [rectOf, Finset.mem_filter, Finset.mem_univ, true_and]; exact hy
    obtain ⟨-, -, -, -, -, hcov, -, -, -, herr, -⟩ := hσ w hw0 hwn (rectOf ex).1 (rectOf ex).2
    rcases hcov x hxS y hyT with ⟨q, hq, hxq, hyq⟩ | ⟨q, hq, hxq, hyq⟩
    · exact ⟨q, hq, hxq, hyq⟩
    · rcases herr q hq x hxq y hyq with h | h
      · exact absurd h hxe
      · exact absurd h hye

end circ

end LL415

open Classical LL415 in
theorem solution {n m : ℕ} (hm : 1 ≤ m) (K : ℝ) (σ : RectScheme n m)
    (hσ : IsRectangleScheme n m K σ) (F : CNF (Fin n)) (hF : StandingCNF F)
    (w : ℝ) (hw0 : 0 < w) (hwn : w ≤ n) (γ : ℝ) (hγ : 0 < γ)
    (B : Circuit (Coord m F)) (hWF : B.WellFormed) (hmono : B.IsMonotone)
    (hcf : B.ConstantFree) (hnc : NoConstantGates σ w B)
    (hdense : RectDense γ (rectOf (approxOutput σ w B))) :
    (∀ (c : Coord m F) (b : Bool),
      ((∃ g ∈ B.gates, g.2.1 = .lit c b ∨ g.2.2 = .lit c b) ∨ B.output = .lit c b) →
        rectOf (inputFn c) = canonRect c) ∧
    (∀ (k : ℕ) (hk : k < B.gates.length),
      ∀ p ∈ (σ w (gateStar σ w B k).1 (gateStar σ w B k).2).structured,
        ∀ x ∈ p.2.1, ∀ y ∈ p.2.2,
          ∃ q, (q ∈ nodeStructuredPieces σ w B (B.gates[k]).2.1 ∨
              q ∈ nodeStructuredPieces σ w B (B.gates[k]).2.2) ∧
            x ∈ q.2.1 ∧ y ∈ q.2.2) := by
  refine ⟨fun c _ _ => rect_input c, ?_⟩
  intro k hk p hp x hx y hy
  set gk := B.gates[k] with hgk
  have hgkmem : gk ∈ B.gates := List.getElem_mem _
  have hrefs := hWF.1 k hk
  have hstar : gateStar σ w B k = rectOf (fun z => (if gk.1 then (· && ·) else (· || ·))
      (approxOperandValue σ w B gk.2.1 z) (approxOperandValue σ w B gk.2.2 z)) := by
    unfold gateStar
    rw [List.getElem?_eq_getElem hk]
  obtain ⟨hsub, -⟩ := hσ w hw0 hwn (gateStar σ w B k).1 (gateStar σ w B k).2
  obtain ⟨-, -, hpS, hpT⟩ := hsub p hp
  have hxS := hpS hx
  have hyT := hpT hy
  rw [hstar] at hxS hyT
  simp only [rectOf, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hyT
  have hgate' : ∀ (o' : Operand (Coord m F)), o'.RefsBelow k →
      ∀ j', o' = .gate j' → j' < B.gates.length := by
    intro o' ho' j' he; subst he; simp only [Operand.RefsBelow] at ho'; omega
  have c1 := child_cover hm hF K σ hσ w hw0 hwn B hWF hmono hcf hnc gk.2.1
    (fun c => (hmono.1 gk hgkmem).1 c) (fun b => (hcf.1 gk hgkmem).1 b) (hgate' _ hrefs.1) x y
  have c2 := child_cover hm hF K σ hσ w hw0 hwn B hWF hmono hcf hnc gk.2.2
    (fun c => (hmono.1 gk hgkmem).2 c) (fun b => (hcf.1 gk hgkmem).2 b) (hgate' _ hrefs.2) x y
  set a1 := approxOperandValue σ w B gk.2.1 ⟨encA F x, Or.inl ⟨x, rfl⟩⟩
  set a2 := approxOperandValue σ w B gk.2.2 ⟨encA F x, Or.inl ⟨x, rfl⟩⟩
  set b1 := approxOperandValue σ w B gk.2.1 ⟨encB F y, Or.inr ⟨y, rfl⟩⟩
  set b2 := approxOperandValue σ w B gk.2.2 ⟨encB F y, Or.inr ⟨y, rfl⟩⟩
  have key : (a1 = true ∧ b1 = false) ∨ (a2 = true ∧ b2 = false) := by
    clear_value a1 a2 b1 b2
    clear c1 c2
    cases hb : gk.1 <;> rw [hb] at hxS hyT <;> revert hxS hyT <;>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨q, hq, hxq, hyq⟩ := c1 h1 h2
    exact ⟨q, Or.inl hq, hxq, hyq⟩
  · obtain ⟨q, hq, hxq, hyq⟩ := c2 h1 h2
    exact ⟨q, Or.inr hq, hxq, hyq⟩
