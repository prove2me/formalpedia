-- Prove2me | solution 1 for RSCapacity.ListDecoding.capacity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:55:28.411906+00:00
-- url     : https://prove2.me/submissions/26468645-5ad3-4af4-9e43-f4e9da940dd9

import Definitions.hex_56.hex_7c.Def_RSCCap_Defs
import Definitions.hex_cf.hex_22.Def_RSLDCap4
import Definitions.hex_4d.hex_0f.Def_RSCapacity_ListDecoding_Evaluation
import Theorems.hex_38.hex_5b.Thm_RSC_poly_dec
import Theorems.hex_89.hex_ba.Thm_RSC_simulate

section
namespace RSC

open Polynomial RSListDecoding

structure Rep (T : TF) (K : Type) [Field K] (e : ℕ → K) : Prop where
  inj : ∀ a b, a < tq T → b < tq T → e a = e b → a = b
  surj : ∀ x : K, ∃ a, a < tq T ∧ e a = x
  z_lt : tz T < tq T
  z_eq : e (tz T) = 0
  o_lt : to1 T < tq T
  o_eq : e (to1 T) = 1
  add_lt : ∀ a b, a < tq T → b < tq T → fadd T a b < tq T
  add_eq : ∀ a b, a < tq T → b < tq T → e (fadd T a b) = e a + e b
  mul_lt : ∀ a b, a < tq T → b < tq T → fmul T a b < tq T
  mul_eq : ∀ a b, a < tq T → b < tq T → e (fmul T a b) = e a * e b
  neg_lt : ∀ a, a < tq T → fneg T a < tq T
  neg_eq : ∀ a, a < tq T → e (fneg T a) = - e a
  inv_lt : ∀ a, a < tq T → finv T a < tq T
  inv_eq : ∀ a, a < tq T → e (finv T a) = (e a)⁻¹

noncomputable def polyL {K : Type} [Field K] (e : ℕ → K) (c : List ℕ) : K[X] :=
  ∑ i : Fin c.length, Polynomial.monomial (i : ℕ) (e (c.get i))

noncomputable def expF (d : ℕ) (u : List ℕ) : Option (Fin (d + 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => match v with
    | none => u[0]?.getD 0
    | some j => u[j.val + 1]?.getD 0)

noncomputable def keyFinsupp (d : ℕ) (l : List ℕ) : Option (Option (Fin d)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => match v with
    | none => l[0]?.getD 0
    | some none => l[1]?.getD 0
    | some (some j) => l[j.val + 2]?.getD 0)

abbrev DPoly (K : Type) [Field K] (d : ℕ) := MvPolynomial (Option (Fin (d + 1))) K

noncomputable def termsPoly {K : Type} [Field K] (e : ℕ → K) (d : ℕ) (G : List (List ℕ × ℕ)) :
    DPoly K d :=
  (G.map (fun t => MvPolynomial.monomial (expF d t.1) (e t.2))).sum

noncomputable def dspec {K : Type} [Field K] {d : ℕ} (Q : DPoly K d) (f : K[X]) : K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun v => match v with
      | none => Polynomial.X
      | some j => Polynomial.hasseDeriv (j : ℕ) f) Q

noncomputable def interpSpace (K : Type) [Field K] (d m A K' B W C : ℕ) : Submodule K (DPoly K d) :=
  MvPolynomial.restrictSupport K (↑(globalEligibleExponents d m A K' B W C) : Set (Option (Fin (d + 1)) →₀ ℕ))

noncomputable def agreeK {K : Type} [Field K] {n : ℕ} (α y : Fin n → K) (f : K[X]) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => f.eval (α i) = y i).card

section Presentation

variable {F : Type} [Field F] [Fintype F]

open RSCapacity.ListDecoding

noncomputable def labelE (P : FieldPresentation F) (a : ℕ) : F :=
  if h : a < Fintype.card F then P.label.symm ⟨a, h⟩ else 0

noncomputable def presElems (P : FieldPresentation F) : List F :=
  List.ofFn fun i : Fin (Fintype.card F) => P.label.symm i

noncomputable def presTF (P : FieldPresentation F) : TF :=
  (Fintype.card F, (P.label 0).val, (P.label 1).val,
    (presElems P).flatMap (fun a => (presElems P).map (fun b => (P.label (a + b)).val)),
    (presElems P).flatMap (fun a => (presElems P).map (fun b => (P.label (a * b)).val)),
    (presElems P).map (fun a => (P.label (-a)).val),
    (presElems P).map (fun a => (P.label a⁻¹).val))

def labs (P : FieldPresentation F) {n : ℕ} (v : Fin n → F) : Fin n → ℕ :=
  fun i => (P.label (v i)).val

end Presentation

end RSC
end

section
namespace RSC

open Polynomial RSCapacity.ListDecoding

theorem io_fold_rep (a r : ℕ) (acc : List ℕ) :
    (List.replicate a true).foldl udStep (r, acc) = (r + a, acc) := by
  induction a generalizing r with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [udStep, if_true]
    rw [ih]; congr 1; omega

theorem io_fold_encU (a r : ℕ) (acc : List ℕ) (w : List Bool) :
    (encU a ++ w).foldl udStep (r, acc) = w.foldl udStep (0, acc ++ [r + a]) := by
  simp only [encU, List.append_assoc, List.foldl_append, io_fold_rep, List.singleton_append,
    List.foldl_cons]
  rfl

theorem io_fold_flat (L : List ℕ) (acc : List ℕ) (w : List Bool) :
    (L.flatMap encU ++ w).foldl udStep (0, acc) = w.foldl udStep (0, acc ++ L) := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.append_assoc, io_fold_encU, ih]
    simp

theorem io_udec_flat (L : List ℕ) : udec (L.flatMap encU) = L := by
  unfold udec
  have := io_fold_flat L [] []
  simp only [List.append_nil, List.nil_append, List.foldl_nil] at this
  rw [this]

theorem io_len_flat (L : List ℕ) (B : ℕ) (h : ∀ x ∈ L, x < B) :
    (L.flatMap encU).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, encU, List.length_replicate,
      List.length_cons, List.length_nil]
    rw [Nat.succ_mul]; omega

theorem io_len_flat_eq (L : List ℕ) : (L.flatMap encU).length = (L.map (· + 1)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append, encU, List.length_replicate,
      List.length_singleton, List.map_cons, List.sum_cons, ih]

theorem io_flat_idx {β γ : Type} (l1 : List β) (l2 : List β) (g : β → β → γ) (i j m : ℕ)
    (hm : l2.length = m) (hi : i < l1.length) (hj : j < l2.length) :
    (l1.flatMap (fun a => l2.map (g a)))[i * m + j]? = some (g l1[i] l2[j]) := by
  subst hm
  induction l1 generalizing i with
  | nil => simp at hi
  | cons a l1 ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by simpa using hj)]
      simp [List.getElem?_eq_getElem hj]
    | succ i =>
      rw [List.getElem?_append_right (by simp [Nat.succ_mul]; omega)]
      have : (i + 1) * l2.length + j - (l2.map (g a)).length = i * l2.length + j := by
        simp [Nat.succ_mul]; omega
      rw [this, ih i (by simpa using hi)]
      simp

theorem io_flat_len {β γ : Type} (l1 l2 : List β) (g : β → β → γ) :
    (l1.flatMap (fun a => l2.map (g a))).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp
  | cons a l1 ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega

theorem io_polyL_coeff {K : Type} [Field K] (e : ℕ → K) (l : List ℕ) (j : ℕ) :
    (polyL e l).coeff j = if h : j < l.length then e (l[j]) else 0 := by
  unfold polyL
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro hh; apply hb; ext; exact hh
    · simp
  · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; intro hh; exact h (hh ▸ b.isLt)

theorem polyL_degree {K : Type} [Field K] (e : ℕ → K) (c : List ℕ) :
    (polyL e c).degree < (c.length : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  have hm' : c.length ≤ m := by exact_mod_cast hm
  rw [io_polyL_coeff, dif_neg (by omega)]

section Presentation

variable {F : Type} [Field F] [Fintype F]

theorem io_labelE_label (P : FieldPresentation F) (x : F) : labelE P (P.label x).val = x := by
  unfold labelE
  rw [dif_pos (P.label x).isLt]
  simp

theorem io_label_labelE (P : FieldPresentation F) (a : ℕ) (h : a < Fintype.card F) :
    (P.label (labelE P a)).val = a := by
  unfold labelE
  rw [dif_pos h]
  simp

theorem io_presElems_len (P : FieldPresentation F) : (presElems P).length = Fintype.card F := by
  simp [presElems]

theorem io_presElems_get (P : FieldPresentation F) (i : ℕ) (h : i < (presElems P).length) :
    (presElems P)[i] = labelE P i := by
  have h' : i < Fintype.card F := by simpa [presElems] using h
  simp [presElems, labelE, h']

theorem labs_lt (P : FieldPresentation F) {n : ℕ} (v : Fin n → F) (i : Fin n) :
    labs P v i < Fintype.card F ∧ labelE P (labs P v i) = v i := by
  exact ⟨(P.label (v i)).isLt, io_labelE_label P (v i)⟩

theorem io_tab_idx (P : FieldPresentation F) (g : F → F → F) (a b : ℕ)
    (ha : a < Fintype.card F) (hb : b < Fintype.card F) :
    ((presElems P).flatMap (fun x => (presElems P).map (fun y => (P.label (g x y)).val)))[a *
      Fintype.card F + b]?.getD 0 = (P.label (g (labelE P a) (labelE P b))).val := by
  have hl := io_presElems_len P
  have := io_flat_idx (presElems P) (presElems P) (fun x y => (P.label (g x y)).val) a b
    (Fintype.card F) hl (by omega) (by omega)
  rw [this]
  simp only [Option.getD_some]
  rw [io_presElems_get, io_presElems_get]

theorem io_un_idx (P : FieldPresentation F) (g : F → F) (a : ℕ) (ha : a < Fintype.card F) :
    ((presElems P).map (fun x => (P.label (g x)).val))[a]?.getD 0 = (P.label (g (labelE P a))).val := by
  have hl := io_presElems_len P
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [io_presElems_get]

theorem presTF_rep (P : FieldPresentation F) : Rep (presTF P) F (labelE P) := by
  have htq : tq (presTF P) = Fintype.card F := rfl
  refine
    { inj := ?_, surj := ?_, z_lt := ?_, z_eq := ?_, o_lt := ?_, o_eq := ?_,
      add_lt := ?_, add_eq := ?_, mul_lt := ?_, mul_eq := ?_, neg_lt := ?_, neg_eq := ?_,
      inv_lt := ?_, inv_eq := ?_ }
  · intro a b ha hb hab
    rw [htq] at ha hb
    rw [← io_label_labelE P a ha, ← io_label_labelE P b hb, hab]
  · intro x
    exact ⟨(P.label x).val, (P.label x).isLt, io_labelE_label P x⟩
  · exact (P.label 0).isLt
  · exact io_labelE_label P 0
  · exact (P.label 1).isLt
  · exact io_labelE_label P 1
  · intro a b ha hb
    show ((presElems P).flatMap _)[a * Fintype.card F + b]?.getD 0 < _
    rw [io_tab_idx P (· + ·) a b ha hb]; exact (P.label _).isLt
  · intro a b ha hb
    show labelE P (((presElems P).flatMap _)[a * Fintype.card F + b]?.getD 0) = _
    rw [io_tab_idx P (· + ·) a b ha hb, io_labelE_label]
  · intro a b ha hb
    show ((presElems P).flatMap _)[a * Fintype.card F + b]?.getD 0 < _
    rw [io_tab_idx P (· * ·) a b ha hb]; exact (P.label _).isLt
  · intro a b ha hb
    show labelE P (((presElems P).flatMap _)[a * Fintype.card F + b]?.getD 0) = _
    rw [io_tab_idx P (· * ·) a b ha hb, io_labelE_label]
  · intro a ha
    show ((presElems P).map _)[a]?.getD 0 < _
    rw [io_un_idx P (fun x => -x) a ha]; exact (P.label _).isLt
  · intro a ha
    show labelE P (((presElems P).map _)[a]?.getD 0) = _
    rw [io_un_idx P (fun x => -x) a ha, io_labelE_label]
  · intro a ha
    show ((presElems P).map _)[a]?.getD 0 < _
    rw [io_un_idx P (fun x => x⁻¹) a ha]; exact (P.label _).isLt
  · intro a ha
    show labelE P (((presElems P).map _)[a]?.getD 0) = _
    rw [io_un_idx P (fun x => x⁻¹) a ha, io_labelE_label]

noncomputable def io_nums (P : FieldPresentation F) (k n A : ℕ) (α y : Fin n → F) : List ℕ :=
  [Fintype.card F, (P.label 0).val, (P.label 1).val] ++
    ((presTF P).2.2.2.1 ++ ((presTF P).2.2.2.2.1 ++ ((presTF P).2.2.2.2.2.1 ++
      ((presTF P).2.2.2.2.2.2 ++ ([k, n, A] ++ (List.ofFn (labs P α) ++ List.ofFn (labs P y)))))))

theorem io_tab2 (P : FieldPresentation F) (g : F → F → F) :
    (presElems P).flatMap (fun a => (presElems P).flatMap fun b => P.encodeElement (g a b)) =
      ((presElems P).flatMap (fun a => (presElems P).map (fun b => (P.label (g a b)).val))).flatMap encU := by
  rw [List.flatMap_assoc]
  congr 1
  funext a
  rw [List.flatMap_map]
  rfl

theorem io_tab1 (P : FieldPresentation F) (g : F → F) :
    (presElems P).flatMap (fun a => P.encodeElement (g a)) =
      ((presElems P).map (fun a => (P.label (g a)).val)).flatMap encU := by
  rw [List.flatMap_map]
  rfl

theorem io_vec (P : FieldPresentation F) {n : ℕ} (v : Fin n → F) :
    (List.ofFn fun i : Fin n => P.encodeElement (v i)).flatten = (List.ofFn (labs P v)).flatMap encU := by
  rw [List.flatMap, List.map_ofFn]
  rfl

theorem io_app {a b c d : List Bool} (h1 : a = b) (h2 : c = d) : a ++ c = b ++ d := by
  rw [h1, h2]

theorem io_input_eq (P : FieldPresentation F) (k n A : ℕ) (α y : Fin n → F) :
    decoderInput P k n A α y = (io_nums P k n A α y).flatMap encU := by
  unfold decoderInput FieldPresentation.encode io_nums
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  exact io_app rfl (io_app rfl (io_app rfl (io_app (io_tab2 P (fun a b => a + b))
    (io_app (io_tab2 P (fun a b => a * b)) (io_app (io_tab1 P (fun a => -a))
    (io_app (io_tab1 P (fun a => a⁻¹)) (io_app rfl (io_app rfl (io_app rfl
    (io_app (io_vec P α) (io_vec P y)))))))))))

theorem io_drop_app (L1 L2 : List ℕ) (a : ℕ) (h : L1.length = a) : (L1 ++ L2).drop a = L2 := by
  subst h; simp

theorem io_take_app (L1 L2 : List ℕ) (a : ℕ) (h : L1.length = a) : (L1 ++ L2).take a = L1 := by
  subst h; simp

theorem io_aT_len (P : FieldPresentation F) :
    (presTF P).2.2.2.1.length = Fintype.card F * Fintype.card F := by
  show ((presElems P).flatMap _).length = _
  rw [io_flat_len, io_presElems_len]

theorem io_mT_len (P : FieldPresentation F) :
    (presTF P).2.2.2.2.1.length = Fintype.card F * Fintype.card F := by
  show ((presElems P).flatMap _).length = _
  rw [io_flat_len, io_presElems_len]

theorem io_nT_len (P : FieldPresentation F) : (presTF P).2.2.2.2.2.1.length = Fintype.card F := by
  show ((presElems P).map _).length = _
  rw [List.length_map, io_presElems_len]

theorem io_iT_len (P : FieldPresentation F) : (presTF P).2.2.2.2.2.2.length = Fintype.card F := by
  show ((presElems P).map _).length = _
  rw [List.length_map, io_presElems_len]

theorem parse_input (P : FieldPresentation F) (k n A : ℕ) (α y : Fin n → F) :
    ptab (udec (decoderInput P k n A α y)) = presTF P ∧
    pq (udec (decoderInput P k n A α y)) = Fintype.card F ∧
    pk (udec (decoderInput P k n A α y)) = k ∧
    pn (udec (decoderInput P k n A α y)) = n ∧
    pA (udec (decoderInput P k n A α y)) = A ∧
    pα (udec (decoderInput P k n A α y)) = List.ofFn (labs P α) ∧
    py (udec (decoderInput P k n A α y)) = List.ofFn (labs P y) := by
  rw [io_input_eq, io_udec_flat]
  set q := Fintype.card F with hq
  have hpq : pq (io_nums P k n A α y) = q := rfl
  have ha := io_aT_len P
  have hm := io_mT_len P
  have hn := io_nT_len P
  have hi := io_iT_len P
  rw [← hq] at ha hm hn hi
  set aT := (presTF P).2.2.2.1
  set mT := (presTF P).2.2.2.2.1
  set nT := (presTF P).2.2.2.2.2.1
  set iT := (presTF P).2.2.2.2.2.2
  set R := [k, n, A] ++ (List.ofFn (labs P α) ++ List.ofFn (labs P y)) with hR
  have hN : io_nums P k n A α y = [q, (P.label 0).val, (P.label 1).val] ++
      (aT ++ (mT ++ (nT ++ (iT ++ R)))) := rfl
  have hd3 : (io_nums P k n A α y).drop 3 = aT ++ (mT ++ (nT ++ (iT ++ R))) := by
    rw [hN]; exact io_drop_app _ _ 3 rfl
  have hdA : (io_nums P k n A α y).drop (3 + q * q) = mT ++ (nT ++ (iT ++ R)) := by
    rw [← List.drop_drop, hd3]; exact io_drop_app _ _ _ ha
  have hdM : (io_nums P k n A α y).drop (3 + 2 * (q * q)) = nT ++ (iT ++ R) := by
    rw [show 3 + 2 * (q * q) = (3 + q * q) + q * q by ring, ← List.drop_drop, hdA]
    exact io_drop_app _ _ _ hm
  have hdN : (io_nums P k n A α y).drop (3 + 2 * (q * q) + q) = iT ++ R := by
    rw [← List.drop_drop, hdM]; exact io_drop_app _ _ _ hn
  have hdI : (io_nums P k n A α y).drop (3 + 2 * (q * q) + 2 * q) = R := by
    rw [show 3 + 2 * (q * q) + 2 * q = (3 + 2 * (q * q) + q) + q by ring, ← List.drop_drop, hdN]
    exact io_drop_app _ _ _ hi
  have hoff : poff (io_nums P k n A α y) = 3 + 2 * (q * q) + 2 * q := by
    unfold poff; rw [hpq]
  have hget : ∀ j : ℕ, (io_nums P k n A α y)[3 + 2 * (q * q) + 2 * q + j]? = R[j]? := by
    intro j
    rw [← List.getElem?_drop, hdI]
  have hkk : pk (io_nums P k n A α y) = k := by
    unfold pk; rw [hoff, show 3 + 2 * (q * q) + 2 * q = 3 + 2 * (q * q) + 2 * q + 0 by rfl, hget]
    simp [hR]
  have hnn : pn (io_nums P k n A α y) = n := by
    unfold pn; rw [hoff, hget]; simp [hR]
  have hAA : pA (io_nums P k n A α y) = A := by
    unfold pA; rw [hoff, hget]; simp [hR]
  refine ⟨?_, hpq, hkk, hnn, hAA, ?_, ?_⟩
  · unfold ptab
    rw [hpq, hd3, hdA, hdM, hdN]
    rw [io_take_app _ _ _ ha, io_take_app _ _ _ hm, io_take_app _ _ _ hn, io_take_app _ _ _ hi]
    rfl
  · unfold pα; rw [hoff, hnn, ← List.drop_drop, hdI]
    simp [hR]
  · unfold py; rw [hoff, hnn, show 3 + 2 * (q * q) + 2 * q + 3 + n = (3 + 2 * (q * q) + 2 * q) + (3 + n) by ring,
      ← List.drop_drop, hdI]
    rw [hR, show 3 + n = n + 1 + 1 + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons]
    rw [io_drop_app _ _ _ (List.length_ofFn)]
    exact List.take_of_length_le (by simp)

theorem input_length (P : FieldPresentation F) (k n A : ℕ) (α y : Fin n → F) :
    (decoderInput P k n A α y).length ≤
      4 * (Fintype.card F + 1) ^ 3 + k + n + A + 3 + 2 * n * (Fintype.card F + 1) := by
  rw [io_input_eq]
  set q := Fintype.card F with hq
  unfold io_nums
  simp only [List.flatMap_append, List.length_append]
  have hlab : ∀ x : F, (P.label x).val < q := fun x => (P.label x).isLt
  have h0 : ([q, (P.label 0).val, (P.label 1).val].flatMap encU).length ≤ 3 * (q + 1) :=
    (io_len_flat _ (q + 1) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · omega
      · exact Nat.lt_succ_of_lt (hlab _)
      · exact Nat.lt_succ_of_lt (hlab _))).trans
      (by simp)
  have tabb : ∀ L : List ℕ, (∀ x ∈ L, x < q) → (L.flatMap encU).length ≤ L.length * q :=
    fun L h => io_len_flat L q h
  have hmemA : ∀ x ∈ (presTF P).2.2.2.1, x < q := by
    intro x hx
    simp only [presTF, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, _, _, rfl⟩ := hx; exact hlab _
  have hmemM : ∀ x ∈ (presTF P).2.2.2.2.1, x < q := by
    intro x hx
    simp only [presTF, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, _, _, rfl⟩ := hx; exact hlab _
  have hmemN : ∀ x ∈ (presTF P).2.2.2.2.2.1, x < q := by
    intro x hx
    simp only [presTF, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx; exact hlab _
  have hmemI : ∀ x ∈ (presTF P).2.2.2.2.2.2, x < q := by
    intro x hx
    simp only [presTF, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx; exact hlab _
  have hA := tabb _ hmemA
  have hM := tabb _ hmemM
  have hN := tabb _ hmemN
  have hI := tabb _ hmemI
  rw [io_aT_len] at hA; rw [io_mT_len] at hM; rw [io_nT_len] at hN; rw [io_iT_len] at hI
  have hα : ((List.ofFn (labs P α)).flatMap encU).length ≤ n * q := by
    have := tabb (List.ofFn (labs P α)) (by
      intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact hlab _)
    simpa using this
  have hy : ((List.ofFn (labs P y)).flatMap encU).length ≤ n * q := by
    have := tabb (List.ofFn (labs P y)) (by
      intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact hlab _)
    simpa using this
  have hkna : ([k, n, A].flatMap encU).length = k + n + A + 3 := by
    simp [encU]; omega
  rw [hkna]
  rw [← hq] at hA hM hN hI
  generalize ([q, (P.label 0).val, (P.label 1).val].flatMap encU).length = x0 at h0 ⊢
  generalize ((presTF P).2.2.2.1.flatMap encU).length = x1 at hA ⊢
  generalize ((presTF P).2.2.2.2.1.flatMap encU).length = x2 at hM ⊢
  generalize ((presTF P).2.2.2.2.2.1.flatMap encU).length = x3 at hN ⊢
  generalize ((presTF P).2.2.2.2.2.2.flatMap encU).length = x4 at hI ⊢
  generalize ((List.ofFn (labs P α)).flatMap encU).length = x5 at hα ⊢
  generalize ((List.ofFn (labs P y)).flatMap encU).length = x6 at hy ⊢
  have h3 : 3 * (q + 1) + q * q * q + q * q * q + q * q + q * q ≤ 4 * (q + 1) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le q]
  have h4 : n * q + n * q ≤ 2 * n * (q + 1) := by nlinarith
  generalize q * q * q = c3 at hA hM h3
  generalize q * q = c2 at hN hI h3 hA hM
  generalize 4 * (q + 1) ^ 3 = r at h3 ⊢
  generalize n * q = nq at hα hy h4
  generalize 2 * n * (q + 1) = nq2 at h4 ⊢
  omega

theorem io_out_one (P : FieldPresentation F) (l : List ℕ) (hlt : ∀ a ∈ l, a < Fintype.card F) :
    (List.ofFn fun i : Fin l.length => P.encodeElement ((polyL (labelE P) l).coeff i.val)).flatten =
      l.flatMap encU := by
  rw [show l.flatMap encU = ((List.ofFn fun i : Fin l.length => l[i]).map encU).flatten by
    rw [show (List.ofFn fun i : Fin l.length => l[i]) = l from
      List.ext_getElem (by simp) (by intro j h1 h2; simp)]; rfl]
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [io_polyL_coeff, dif_pos i.isLt]
  unfold FieldPresentation.encodeElement
  rw [io_label_labelE P _ (hlt _ (List.getElem_mem _))]
  rfl

theorem output_eq (P : FieldPresentation F) (k : ℕ) (L : List (List ℕ))
    (hL : ∀ c ∈ L, c.length = k ∧ ∀ a ∈ c, a < Fintype.card F) :
    encOutU L = encodeList (fun f : Polynomial F =>
      (List.ofFn fun i : Fin k => P.encodeElement (f.coeff i.val)).flatten) (L.map (polyL (labelE P))) := by
  unfold encOutU encodeList
  rw [List.length_map, List.flatMap_map]
  apply io_app rfl
  apply List.flatMap_congr
  intro l hl
  obtain ⟨hk, hlt⟩ := hL l hl
  subst hk
  exact (io_out_one P l hlt).symm

end Presentation

end RSC
end

section
namespace RSC

open RSListDecoding

theorem ls_range_filter_lt (N s : ℕ) :
    (List.range N).filter (fun i => decide (i < s)) = List.range (min N s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hN : N < s
    · rw [show min (N + 1) s = min N s + 1 by omega, List.range_succ, show min N s = N by omega]
      simp [hN]
    · rw [show min (N + 1) s = min N s by omega]
      simp [hN]

theorem rng_eq {pad : List Unit} {s : ℕ} (h : s ≤ pad.length) : rng pad s = List.range s := by
  unfold rng
  rw [ls_range_filter_lt, show min pad.length s = s by omega]

theorem ls_foldl_mul (b : ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun acc _ => acc * b) a = a * b ^ l.length := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.length_cons, pow_succ']; ring

theorem npow_eq {pad : List Unit} {t : ℕ} (b : ℕ) (h : t ≤ pad.length) : npow pad b t = b ^ t := by
  unfold npow
  rw [rng_eq h, ls_foldl_mul, List.length_range, one_mul]

def ls_D (b t i : ℕ) : List ℕ := (List.range t).map (fun j => i / b ^ j % b)

def ls_val (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + b * ls_val b l

theorem ls_D_succ (b t i : ℕ) : ls_D b (t + 1) i = i % b :: ls_D b t (i / b) := by
  unfold ls_D
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]

theorem ls_val_D (b t i : ℕ) (hi : i < b ^ t) : ls_val b (ls_D b t i) = i := by
  induction t generalizing i with
  | zero => simp at hi; subst hi; rfl
  | succ t ih =>
    rw [ls_D_succ, ls_val]
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at hi
      · exact h
    have : i / b < b ^ t := by
      rw [Nat.div_lt_iff_lt_mul hb]; rw [pow_succ] at hi; exact hi
    rw [ih _ this]
    exact Nat.mod_add_div i b

theorem ls_D_val (b : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < b) :
    ls_D b l.length (ls_val b l) = l ∧ ls_val b l < b ^ l.length := by
  induction l with
  | nil => simp [ls_D, ls_val]
  | cons a l ih =>
    have ha : a < b := hl a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun x hx => hl x (by simp [hx]))
    have hb : 0 < b := by omega
    have hmod : (a + b * ls_val b l) % b = a := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt ha
    have hdiv : (a + b * ls_val b l) / b = ls_val b l := by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt ha, zero_add]
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, ls_D_succ, ls_val, hmod, hdiv, h1]
    · rw [ls_val, List.length_cons, pow_succ]
      calc a + b * ls_val b l < b + b * ls_val b l := by omega
        _ = b * (ls_val b l + 1) := by ring
        _ ≤ b * b ^ l.length := Nat.mul_le_mul_left _ (by omega)
        _ = b ^ l.length * b := by ring

theorem ls_D_length (b t i : ℕ) : (ls_D b t i).length = t := by simp [ls_D]

theorem ls_D_lt (b t i : ℕ) (hb : 0 < b) : ∀ a ∈ ls_D b t i, a < b := by
  intro a ha
  simp only [ls_D, List.mem_map] at ha
  obtain ⟨j, _, rfl⟩ := ha
  exact Nat.mod_lt _ hb

theorem ls_bvecs_eq {pad : List Unit} {b t : ℕ} (ht : t ≤ pad.length) (hb : b ^ t ≤ pad.length) :
    bvecs pad b t = (List.range (b ^ t)).map (ls_D b t) := by
  unfold bvecs
  rw [npow_eq b ht, rng_eq hb]
  apply List.map_congr_left
  intro i _
  unfold digs ls_D
  rw [rng_eq ht]
  apply List.map_congr_left
  intro j hj
  rw [npow_eq b (by have := List.mem_range.mp hj; omega)]

theorem bvecs_spec {pad : List Unit} {b t : ℕ} (ht : t ≤ pad.length) (hb : b ^ t ≤ pad.length) :
    (bvecs pad b t).Nodup ∧ ∀ l, l ∈ bvecs pad b t ↔ l.length = t ∧ ∀ a ∈ l, a < b := by
  rw [ls_bvecs_eq ht hb]
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    rw [← ls_val_D b t x (List.mem_range.mp hx), ← ls_val_D b t y (List.mem_range.mp hy), hxy]
  · intro l
    rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨ls_D_length _ _ _, ?_⟩
      rcases t with _ | t
      · simp [ls_D]
      · apply ls_D_lt
        rcases Nat.eq_zero_or_pos b with h | h
        · subst h; simp at hi
        · exact h
    · rintro ⟨hl, hlb⟩
      obtain ⟨h1, h2⟩ := ls_D_val b l hlb
      refine ⟨ls_val b l, List.mem_range.mpr (hl ▸ h2), ?_⟩
      rw [← hl]; exact h1

theorem ls_foldl_add (l : List ℕ) : l.foldl (· + ·) 0 = l.sum := by
  rw [List.foldl_eq_foldr, List.sum_eq_foldr]

theorem ls_lsum (l : List ℕ) : lsum l = l.sum := ls_foldl_add l

theorem ls_wsum_eq (l : List ℕ) (w : ℕ → ℕ) :
    wsum l w = ∑ i : Fin l.length, l[i] * w i := by
  unfold wsum
  rw [ls_lsum]
  have : l.zip (List.range l.length) = List.ofFn (fun i : Fin l.length => (l[i], (i : ℕ))) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [this, List.map_ofFn, List.sum_ofFn]
  rfl

theorem ls_wsum_eq' (l : List ℕ) (w : ℕ → ℕ) :
    wsum l w = ∑ i ∈ Finset.range l.length, l[i]?.getD 0 * w i := by
  rw [ls_wsum_eq, ← Fin.sum_univ_eq_sum_range (fun i => l[i]?.getD 0 * w i)]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem ls_expF_none (d x : ℕ) (ys : List ℕ) : expF d (x :: ys) none = x := rfl
theorem ls_expF_some (d x : ℕ) (ys : List ℕ) (j : Fin (d + 1)) :
    expF d (x :: ys) (some j) = ys[j.val]?.getD 0 := rfl

theorem ls_weight_expF (d x : ℕ) (ys : List ℕ) (hys : ys.length = d + 1) (w : ℕ → ℕ) :
    Finsupp.weight (fun j : Fin (d + 1) => w j) (expF d (x :: ys)).some = wsum ys w := by
  rw [ls_wsum_eq', Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro i; simp), hys,
    ← Fin.sum_univ_eq_sum_range (fun i => ys[i]?.getD 0 * w i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finsupp.some_apply, ls_expF_some, smul_eq_mul]

theorem ls_firstJet_expF (d x : ℕ) (ys : List ℕ) (hys : ys.length = d + 1) :
    firstJetExponent (expF d (x :: ys)) = ys[1]?.getD 0 := by
  rw [firstJetExponent, ls_weight_expF d x ys hys (fun j => if j = 1 then 1 else 0), ls_wsum_eq]
  by_cases h : 1 < ys.length
  · rw [Finset.sum_eq_single ⟨1, h⟩]
    · simp [List.getElem?_eq_getElem h]
    · intro b _ hb
      have : (b : ℕ) ≠ 1 := fun h' => hb (Fin.ext h')
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · rw [List.getElem?_eq_none (by omega)]; rfl
    · intro b _
      have : (b : ℕ) ≠ 1 := by omega
      simp [this]

theorem ls_eligible_iff (d m A K B W C x : ℕ) (ys : List ℕ) (hys : ys.length = d + 1) :
    eligible m A K B W C (x :: ys) = true ↔
      GlobalEligibleExponent d m A K B W C (expF d (x :: ys)) := by
  unfold eligible GlobalEligibleExponent totalJetDegree fullHigherJetWeight fullHigherJetDegree
  rw [Finsupp.degree_eq_weight_one, ls_firstJet_expF _ _ _ hys,
    ls_weight_expF _ _ _ hys (fun _ => 1), ls_weight_expF _ _ _ hys (fun j => j - 1),
    ls_weight_expF _ _ _ hys (fun j => if 2 ≤ j then 1 else 0)]
  simp only [List.tail_cons, List.head?_cons, Option.getD_some, Bool.and_eq_true,
    ls_expF_none]
  simp only [and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4,
      of_decide_eq_true h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4,
      decide_eq_true h5⟩

theorem ls_mem_mons (pad : List Unit) (d k A W C : ℕ)
    (h1 : mOf d * A ≤ pad.length) (h2 : d + 2 ≤ pad.length)
    (h3 : npow pad (Bof d k A + 1) (d + 1) ≤ pad.length) (u : List ℕ) :
    u ∈ mons pad d k A W C ↔ ∃ x ys, u = x :: ys ∧ x < mOf d * A ∧ ys.length = d + 1 ∧
      (∀ a ∈ ys, a ≤ Bof d k A) ∧ eligible (mOf d) A k (Bof d k A) W C (x :: ys) = true := by
  have ht : d + 1 ≤ pad.length := by omega
  rw [npow_eq _ ht] at h3
  have hb := (bvecs_spec ht h3).2
  unfold mons
  rw [rng_eq h1, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨⟨x, hx, hu⟩, hel⟩
    rw [List.mem_map] at hu
    obtain ⟨ys, hys, rfl⟩ := hu
    rw [hb] at hys
    refine ⟨x, ys, rfl, List.mem_range.mp hx, hys.1, fun a ha => ?_, hel⟩
    have := hys.2 a ha; omega
  · rintro ⟨x, ys, rfl, hx, hl, hB, hel⟩
    refine ⟨⟨x, List.mem_range.mpr hx, List.mem_map.mpr ⟨ys, ?_, rfl⟩⟩, hel⟩
    rw [hb]
    exact ⟨hl, fun a ha => by have := hB a ha; omega⟩

theorem ls_expF_inj (d : ℕ) (u v : List ℕ) (hu : u.length = d + 2) (hv : v.length = d + 2)
    (h : expF d u = expF d v) : u = v := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  rcases i with _ | i
  · have := congrArg (fun f => f none) h
    simp only [expF, Finsupp.coe_equivFunOnFinite_symm] at this
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    simpa using this
  · have := congrArg (fun f => f (some ⟨i, by omega⟩)) h
    simp only [expF, Finsupp.coe_equivFunOnFinite_symm] at this
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    simpa using this

theorem mons_spec (pad : List Unit) (d k A W C : ℕ)
    (h1 : mOf d * A ≤ pad.length) (h2 : d + 2 ≤ pad.length)
    (h3 : npow pad (Bof d k A + 1) (d + 1) ≤ pad.length) :
    (mons pad d k A W C).Nodup ∧
    (∀ u ∈ mons pad d k A W C, u.length = d + 2 ∧ u[0]?.getD 0 < mOf d * A ∧
      ∀ i : ℕ, u[i + 1]?.getD 0 ≤ Bof d k A) ∧
    (∀ u ∈ mons pad d k A W C, expF d u ∈ globalEligibleExponents d (mOf d) A k (Bof d k A) W C) ∧
    (∀ s ∈ globalEligibleExponents d (mOf d) A k (Bof d k A) W C, ∃ u ∈ mons pad d k A W C, expF d u = s) ∧
    (mons pad d k A W C).length = (globalEligibleExponents d (mOf d) A k (Bof d k A) W C).card := by
  have hmem := ls_mem_mons pad d k A W C h1 h2 h3
  have hnd : (mons pad d k A W C).Nodup := by
    have ht : d + 1 ≤ pad.length := by omega
    have h3' := h3
    rw [npow_eq _ ht] at h3'
    unfold mons
    rw [rng_eq h1]
    apply List.Nodup.filter
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => (bvecs_spec ht h3').1.map (fun v w h => by simpa using h), ?_⟩
    refine List.nodup_range.imp ?_
    intro a b hab
    simp only [List.disjoint_iff_ne, List.mem_map]
    rintro _ ⟨v, _, rfl⟩ _ ⟨w, _, rfl⟩ h
    exact hab (List.cons.inj h).1
  have hshape : ∀ u ∈ mons pad d k A W C, u.length = d + 2 ∧ u[0]?.getD 0 < mOf d * A ∧
      ∀ i : ℕ, u[i + 1]?.getD 0 ≤ Bof d k A := by
    intro u hu
    obtain ⟨x, ys, rfl, hx, hl, hB, -⟩ := (hmem u).mp hu
    refine ⟨by simp [hl], by simpa using hx, fun i => ?_⟩
    simp only [List.getElem?_cons_succ]
    rcases h : ys[i]? with _ | a
    · simp
    · simpa using hB a (List.mem_of_getElem? h)
  have hin : ∀ u ∈ mons pad d k A W C,
      expF d u ∈ globalEligibleExponents d (mOf d) A k (Bof d k A) W C := by
    intro u hu
    obtain ⟨x, ys, rfl, hx, hl, hB, hel⟩ := (hmem u).mp hu
    rw [mem_globalEligibleExponents]
    exact (ls_eligible_iff d _ _ _ _ _ _ _ _ hl).mp hel
  have hsurj : ∀ s ∈ globalEligibleExponents d (mOf d) A k (Bof d k A) W C,
      ∃ u ∈ mons pad d k A W C, expF d u = s := by
    intro s hs
    rw [mem_globalEligibleExponents] at hs
    set ys := List.ofFn (fun j : Fin (d + 1) => s (some j)) with hysdef
    have hyl : ys.length = d + 1 := by simp [ys]
    have hexp : expF d (s none :: ys) = s := by
      ext v
      rcases v with _ | j
      · rfl
      · rw [ls_expF_some, hysdef, List.getElem?_ofFn]; simp [Nat.lt_succ_iff.mp j.isLt]
    refine ⟨s none :: ys, ?_, hexp⟩
    rw [hmem]
    refine ⟨s none, ys, rfl, ?_, hyl, ?_, ?_⟩
    · have := hs.2.2.1; omega
    · intro a ha
      have h2 := hs.2.1
      unfold totalJetDegree at h2
      rw [Finsupp.degree_eq_weight_one, ← hexp, ls_weight_expF _ _ _ hyl (fun _ => 1), ls_wsum_eq] at h2
      rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have := Finset.single_le_sum (f := fun j : Fin ys.length => ys[j] * 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i, hi⟩)
      simp only [mul_one] at this h2
      exact le_trans this h2
    · rw [ls_eligible_iff d _ _ _ _ _ _ _ _ hyl, hexp]; exact hs
  refine ⟨hnd, hshape, hin, hsurj, ?_⟩
  have hnd2 : ((mons pad d k A W C).map (expF d)).Nodup := by
    apply List.Nodup.map_on _ hnd
    intro x hx y hy hxy
    exact ls_expF_inj d x y (hshape x hx).1 (hshape y hy).1 hxy
  have hfs : ((mons pad d k A W C).map (expF d)).toFinset =
      globalEligibleExponents d (mOf d) A k (Bof d k A) W C := by
    ext s
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hin u hu
    · intro hs; exact hsurj s hs
  rw [← hfs, List.toFinset_card_of_nodup hnd2, List.length_map]

theorem ls_keyFinsupp_none (d : ℕ) (l : List ℕ) : keyFinsupp d l none = l[0]?.getD 0 := rfl
theorem ls_keyFinsupp_E (d : ℕ) (l : List ℕ) : keyFinsupp d l (some none) = l[1]?.getD 0 := rfl
theorem ls_keyFinsupp_Y (d : ℕ) (l : List ℕ) (j : Fin d) :
    keyFinsupp d l (some (some j)) = l[j.val + 2]?.getD 0 := rfl

theorem ls_contactOrder_eq (d : ℕ) (e : LocalVariable d →₀ ℕ) :
    contactOrder d e = e none + d * e (some none) := by
  rw [contactOrder, Finsupp.sum_fintype _ _ (by intro v; simp)]
  simp [Fintype.sum_option, contactWeight]

theorem ls_anis_eq (d : ℕ) (e : LocalVariable d →₀ ℕ) :
    localAnisotropicWeight e = ∑ j : Fin d, (j : ℕ) * e (some (some j)) := by
  rw [localAnisotropicWeight, Finsupp.sum_fintype _ _ (by intro v; rcases v with (_ | (_ | j)) <;> simp)]
  simp [Fintype.sum_option]

def ls_encode {d : ℕ} (e : LocalVariable d →₀ ℕ) : List ℕ :=
  [e none, e (some none)] ++ List.ofFn (fun j : Fin d => e (some (some j)))

theorem ls_encode_length {d : ℕ} (e : LocalVariable d →₀ ℕ) : (ls_encode e).length = d + 2 := by
  simp [ls_encode]

theorem ls_keyFinsupp_encode {d : ℕ} (e : LocalVariable d →₀ ℕ) : keyFinsupp d (ls_encode e) = e := by
  ext v
  rcases v with (_ | (_ | j))
  · simp [ls_keyFinsupp_none, ls_encode]
  · simp [ls_keyFinsupp_E, ls_encode]
  · rw [ls_keyFinsupp_Y]
    simp [ls_encode]

theorem ls_encode_keyFinsupp {d : ℕ} (l : List ℕ) (hl : l.length = d + 2) :
    ls_encode (keyFinsupp d l) = l := by
  apply List.ext_getElem (by rw [ls_encode_length, hl])
  intro i h1 h2
  rcases i with _ | _ | i
  · simp [ls_encode, ls_keyFinsupp_none, List.getElem?_eq_getElem h2]
  · simp [ls_encode, ls_keyFinsupp_E, List.getElem?_eq_getElem h2]
  · have hi : i < d := by omega
    simp only [ls_encode, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_ofFn]
    rw [ls_keyFinsupp_Y, List.getElem?_eq_getElem h2]
    rfl

theorem ls_zip_ofFn_range {d : ℕ} (f : Fin d → ℕ) :
    (List.ofFn f).zip (List.range d) = List.ofFn (fun j : Fin d => (f j, (j : ℕ))) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem ls_wsum_encode {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    lsum ((((ls_encode e).drop 2).zip (List.range d)).map (fun p => p.1 * p.2)) =
      localAnisotropicWeight e := by
  rw [ls_lsum, ls_anis_eq]
  simp only [ls_encode, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  rw [ls_zip_ofFn_range, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl; intro j _; simp [Function.comp, mul_comm]

theorem ls_encode_2 {d : ℕ} (hd : 0 < d) (e : LocalVariable d →₀ ℕ) :
    (ls_encode e)[2]?.getD 0 = e (some (some ⟨0, hd⟩)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  simp [ls_encode, List.ofFn_succ]

theorem ls_encode_mem_keysOf_iff {pad : List Unit} {d m W : ℕ} (hd : 0 < d)
    (h2 : d + 2 ≤ pad.length) (h3 : npow pad (W + 2 * m + 1) (d + 2) ≤ pad.length)
    (e : LocalVariable d →₀ ℕ) :
    ls_encode e ∈ keysOf pad d m W ↔ ContactEnvelopeExponent (d := d) m W e := by
  rw [npow_eq _ h2] at h3
  have hb := (bvecs_spec h2 h3).2
  unfold keysOf
  rw [List.mem_filter, hb, ls_wsum_encode, ls_encode_2 hd]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  unfold ContactEnvelopeExponent
  rw [ls_contactOrder_eq, localFirstJetExponent_eq hd]
  have e0 : (ls_encode e)[0]?.getD 0 = e none := by simp [ls_encode]
  have e1 : (ls_encode e)[1]?.getD 0 = e (some none) := by simp [ls_encode]
  rw [e0, e1]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, h3⟩
    exact ⟨h1, by simpa [localY] using h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    simp only [localY] at h2
    refine ⟨⟨ls_encode_length e, ?_⟩, ⟨h1, h2⟩, h3⟩
    intro a ha
    have hanis := h3
    rw [ls_anis_eq] at h3
    simp only [ls_encode, List.cons_append, List.nil_append, List.mem_cons, List.mem_ofFn] at ha
    rcases ha with rfl | rfl | ⟨j, rfl⟩
    · omega
    · have : e (some none) ≤ d * e (some none) := Nat.le_mul_of_pos_left _ hd
      omega
    · by_cases hj : (j : ℕ) = 0
      · have : j = ⟨0, hd⟩ := Fin.ext hj
        subst this; omega
      · have hle : (j : ℕ) * e (some (some j)) ≤ ∑ i : Fin d, (i : ℕ) * e (some (some i)) :=
          Finset.single_le_sum (f := fun i : Fin d => (i : ℕ) * e (some (some i)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have : e (some (some j)) ≤ (j : ℕ) * e (some (some j)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega

theorem ls_keysOf_length {pad : List Unit} {d m W : ℕ}
    (h2 : d + 2 ≤ pad.length) (h3 : npow pad (W + 2 * m + 1) (d + 2) ≤ pad.length)
    (l : List ℕ) (hl : l ∈ keysOf pad d m W) : l.length = d + 2 := by
  rw [npow_eq _ h2] at h3
  unfold keysOf at hl
  rw [List.mem_filter, (bvecs_spec h2 h3).2] at hl
  exact hl.1.1

theorem keysOf_spec (pad : List Unit) (d m W : ℕ) (hd : 0 < d) (h2 : d + 2 ≤ pad.length)
    (h3 : npow pad (W + 2 * m + 1) (d + 2) ≤ pad.length) :
    (keysOf pad d m W).Nodup ∧
    (∀ l ∈ keysOf pad d m W, l.length = d + 2 ∧
      ContactEnvelopeExponent (d := d) m W (keyFinsupp d l)) ∧
    (∀ s : LocalVariable d →₀ ℕ, ContactEnvelopeExponent (d := d) m W s →
      ∃ l ∈ keysOf pad d m W, keyFinsupp d l = s) ∧
    (∀ l₁ ∈ keysOf pad d m W, ∀ l₂ ∈ keysOf pad d m W, keyFinsupp d l₁ = keyFinsupp d l₂ → l₁ = l₂) := by
  have hlen := ls_keysOf_length h2 h3
  have hiff := ls_encode_mem_keysOf_iff hd h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3' := h3
    rw [npow_eq _ h2] at h3'
    exact (bvecs_spec h2 h3').1.filter _
  · intro l hl
    refine ⟨hlen l hl, ?_⟩
    rw [← hiff, ls_encode_keyFinsupp l (hlen l hl)]
    exact hl
  · intro s hs
    exact ⟨ls_encode s, (hiff s).mpr hs, ls_keyFinsupp_encode s⟩
  · intro l₁ h₁ l₂ h₂ h
    rw [← ls_encode_keyFinsupp l₁ (hlen l₁ h₁), ← ls_encode_keyFinsupp l₂ (hlen l₂ h₂), h]

end RSC
end

section
namespace RSC

open Polynomial RSCapacity.ListDecoding

theorem pr_leq_iff (a b : List ℕ) : leq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [leq]
  | cons x a ih =>
    cases b with
    | nil => simp [leq]
    | cons y b =>
      have := ih b
      simp only [leq, List.length_cons, List.zip_cons_cons, List.filter_cons] at this ⊢
      by_cases hxy : x = y
      · subst hxy; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.cons.injEq, true_and, Nat.add_right_cancel_iff]; exact this
      · simp [hxy]

theorem pr_memL_iff (L : List (List ℕ)) (x : List ℕ) : memL L x = true ↔ x ∈ L := by
  simp only [memL, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff,
    pr_leq_iff, not_forall, not_not]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro h; exact ⟨x, h, rfl⟩

theorem pr_dedup_fold (L : List (List ℕ)) : ∀ acc : List (List ℕ),
    (∀ x, x ∈ L.foldl dedupStep acc ↔ x ∈ acc ∨ x ∈ L) ∧
    (acc.Nodup → (L.foldl dedupStep acc).Nodup) := by
  induction L with
  | nil => intro acc; simp
  | cons v L ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (dedupStep acc v)
    simp only [List.foldl_cons]
    unfold dedupStep at h1 h2 ⊢
    by_cases hm : memL acc v = true
    · have hv := (pr_memL_iff _ _).mp hm
      simp only [hm, ↓reduceIte] at h1 h2 ⊢
      refine ⟨fun x => ?_, h2⟩
      rw [h1]; simp only [List.mem_cons]
      constructor
      · rintro (h | h) <;> tauto
      · rintro (h | rfl | h) <;> tauto
    · have hv : v ∉ acc := fun h => hm ((pr_memL_iff _ _).mpr h)
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      refine ⟨fun x => ?_, fun hn => h2 (List.nodup_append.mpr ⟨hn, by simp, ?_⟩)⟩
      · rw [h1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false]; tauto
      · intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hv ha

theorem pr_dedupL (L : List (List ℕ)) : (∀ x, x ∈ dedupL L ↔ x ∈ L) ∧ (dedupL L).Nodup := by
  obtain ⟨h1, h2⟩ := pr_dedup_fold L []
  exact ⟨fun x => by rw [dedupL, h1]; simp, h2 List.nodup_nil⟩

theorem pr_polyL_coeff {K : Type} [Field K] (e : ℕ → K) (l : List ℕ) (j : ℕ) :
    (polyL e l).coeff j = if h : j < l.length then e (l[j]) else 0 := by
  unfold polyL
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro hh; apply hb; ext; exact hh
    · simp
  · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; intro hh; exact h (hh ▸ b.isLt)

theorem pr_polyL_degree {K : Type} [Field K] (e : ℕ → K) (l : List ℕ) :
    (polyL e l).degree < (l.length : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  have hm' : l.length ≤ m := by exact_mod_cast hm
  rw [pr_polyL_coeff, dif_neg (by omega)]

theorem pr_polyL_nil {K : Type} [Field K] (e : ℕ → K) : polyL e [] = 0 := by
  ext j; rw [pr_polyL_coeff]; simp

theorem pr_polyL_cons {K : Type} [Field K] (e : ℕ → K) (a : ℕ) (l : List ℕ) :
    polyL e (a :: l) = Polynomial.C (e a) + Polynomial.X * polyL e l := by
  ext j
  rw [Polynomial.coeff_add, pr_polyL_coeff, Polynomial.coeff_C]
  cases j with
  | zero => simp
  | succ j =>
    rw [Polynomial.coeff_X_mul, pr_polyL_coeff]
    simp

section Rep

variable {F : Type} [Field F]

theorem pr_evalP_cons (T : TF) (a : ℕ) (l : List ℕ) (x : ℕ) :
    evalP T (a :: l) x = fadd T (fmul T (evalP T l x) x) a := by
  simp [evalP, List.foldl_append]

theorem pr_evalP {T : TF} {e : ℕ → F} (hT : Rep T F e) (l : List ℕ) (hl : ∀ a ∈ l, a < tq T)
    (x : ℕ) (hx : x < tq T) :
    evalP T l x < tq T ∧ e (evalP T l x) = (polyL e l).eval (e x) := by
  induction l with
  | nil =>
    refine ⟨hT.z_lt, ?_⟩
    rw [pr_polyL_nil, Polynomial.eval_zero]
    exact hT.z_eq
  | cons a l ih =>
    have ha : a < tq T := hl a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun b hb => hl b (by simp [hb]))
    rw [pr_evalP_cons]
    have hm := hT.mul_lt _ _ h1 hx
    refine ⟨hT.add_lt _ _ hm ha, ?_⟩
    rw [hT.add_eq _ _ hm ha, hT.mul_eq _ _ h1 hx, h2, pr_polyL_cons]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    ring

theorem pr_evalP_iff {T : TF} {e : ℕ → F} (hT : Rep T F e) (l : List ℕ) (hl : ∀ a ∈ l, a < tq T)
    (x z : ℕ) (hx : x < tq T) (hz : z < tq T) :
    evalP T l x = z ↔ (polyL e l).eval (e x) = e z := by
  obtain ⟨h1, h2⟩ := pr_evalP hT l hl x hx
  constructor
  · intro h; rw [← h2, h]
  · intro h; exact hT.inj _ _ h1 hz (h2.trans h)

theorem pr_agree [Fintype F] {T : TF} {e : ℕ → F} (hT : Rep T F e) {n : ℕ} (al yl : Fin n → ℕ)
    (hal : ∀ i, al i < tq T) (hyl : ∀ i, yl i < tq T) (l : List ℕ) (hl : ∀ a ∈ l, a < tq T) :
    agreeCount T l (List.ofFn al) (List.ofFn yl) =
      agreement (fun i => e (al i)) (fun i => e (yl i)) (polyL e l) := by
  classical
  unfold agreeCount agreement evaluation
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.zip_map', List.filter_map, List.length_map]
  rw [Fin.univ_def]
  simp only [Finset.filter, Finset.card_mk, Multiset.filter_coe, Multiset.coe_card]
  congr 1
  exact List.filter_congr (fun i _ => by
    simp only [Function.comp_apply, decide_eq_decide]
    exact pr_evalP_iff hT l hl _ _ (hal i) (hyl i))

theorem pr_inj {T : TF} {e : ℕ → F} (hT : Rep T F e) (l1 l2 : List ℕ) (hlen : l1.length = l2.length)
    (h1 : ∀ a ∈ l1, a < tq T) (h2 : ∀ a ∈ l2, a < tq T) (h : polyL e l1 = polyL e l2) : l1 = l2 := by
  apply List.ext_getElem hlen
  intro j hj1 hj2
  have hc := congrArg (fun p => Polynomial.coeff p j) h
  simp only [pr_polyL_coeff, dif_pos hj1, dif_pos hj2] at hc
  exact hT.inj _ _ (h1 _ (List.getElem_mem _)) (h2 _ (List.getElem_mem _)) hc

end Rep

variable {F : Type} [Field F] [Fintype F]

theorem candBF_spec {T : TF} {e : ℕ → F} (hT : Rep T F e) (pad : List Unit) (k : ℕ)
    (hpad : npow pad (tq T) k + k ≤ pad.length) :
    (∀ c ∈ candBF pad (tq T) k, c.length = k ∧ ∀ a ∈ c, a < tq T) ∧
    ∀ f : F[X], f.degree < k → ∃ c ∈ candBF pad (tq T) k, polyL e c = f := by
  have hk : k ≤ pad.length := by omega
  have hp := npow_eq (pad := pad) (tq T) hk
  have hb : tq T ^ k ≤ pad.length := by omega
  obtain ⟨_, hmem⟩ := bvecs_spec (pad := pad) hk hb
  unfold candBF
  refine ⟨fun l hl => (hmem l).mp hl, ?_⟩
  intro f hf
  refine ⟨List.ofFn (fun i : Fin k => Classical.choose (hT.surj (f.coeff i))), ?_, ?_⟩
  · rw [hmem]
    refine ⟨List.length_ofFn, ?_⟩
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact (Classical.choose_spec (hT.surj (f.coeff i))).1
  · ext j
    rw [pr_polyL_coeff]
    split_ifs with hj
    · simp only [List.getElem_ofFn]
      exact (Classical.choose_spec (hT.surj (f.coeff j))).2
    · rw [List.length_ofFn] at hj
      symm
      apply Polynomial.coeff_eq_zero_of_degree_lt
      exact lt_of_lt_of_le hf (by exact_mod_cast (not_lt.mp hj))

theorem prune_exact {T : TF} {e : ℕ → F} (hT : Rep T F e) {n : ℕ} (al yl : Fin n → ℕ)
    (hal : ∀ i, al i < tq T) (hyl : ∀ i, yl i < tq T) (k A : ℕ)
    (cands : List (List ℕ)) (hc : ∀ c ∈ cands, c.length = k ∧ ∀ a ∈ c, a < tq T)
    (hcomp : ∀ f : F[X], f.degree < k → A ≤ agreement (fun i => e (al i)) (fun i => e (yl i)) f →
      ∃ c ∈ cands, polyL e c = f) :
    (∀ c ∈ prune T A (List.ofFn al) (List.ofFn yl) cands, c.length = k ∧ ∀ a ∈ c, a < tq T) ∧
    ((prune T A (List.ofFn al) (List.ofFn yl) cands).map (polyL e)).Nodup ∧
    ∀ f : F[X], f ∈ (prune T A (List.ofFn al) (List.ofFn yl) cands).map (polyL e) ↔
      decodingTarget k A (fun i => e (al i)) (fun i => e (yl i)) f := by
  obtain ⟨hmem, hnd⟩ := pr_dedupL (cands.filter (keep T A (List.ofFn al) (List.ofFn yl)))
  have hP : ∀ l, l ∈ prune T A (List.ofFn al) (List.ofFn yl) cands ↔
      l ∈ cands ∧ A ≤ agreement (fun i => e (al i)) (fun i => e (yl i)) (polyL e l) := by
    intro l
    unfold prune
    rw [hmem, List.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      unfold keep at h2
      rw [decide_eq_true_eq, pr_agree hT al yl hal hyl l (hc l h1).2] at h2
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      unfold keep
      rw [decide_eq_true_eq, pr_agree hT al yl hal hyl l (hc l h1).2]
      exact h2
  have hent : ∀ c ∈ prune T A (List.ofFn al) (List.ofFn yl) cands,
      c.length = k ∧ ∀ a ∈ c, a < tq T := fun l hl => hc l ((hP l).mp hl).1
  refine ⟨hent, ?_, ?_⟩
  · apply List.Nodup.map_on _ hnd
    intro x hx z hz h
    exact pr_inj hT x z (by rw [(hent x hx).1, (hent z hz).1]) (hent x hx).2 (hent z hz).2 h
  · intro f
    rw [List.mem_map]
    constructor
    · rintro ⟨l, hl, rfl⟩
      have h1 := (hP l).mp hl
      refine ⟨?_, h1.2⟩
      have hd := pr_polyL_degree e l
      rw [(hc l h1.1).1] at hd
      exact hd
    · rintro ⟨hdeg, hag⟩
      obtain ⟨l, hl, rfl⟩ := hcomp f hdeg hag
      exact ⟨l, (hP l).mpr ⟨hl, hag⟩, rfl⟩

end RSC
end

section
noncomputable section

open scoped BigOperators Pointwise

namespace RSC

open RSListDecoding MvPolynomial

section SupportWeights

variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
variable {σ τ : Type*}

omit [PartialOrder M] [IsOrderedAddMonoid M] in
theorem en_support_weight_C_eq_zero (w : τ → M) (a : R)
    {e : τ →₀ ℕ} (he : e ∈ (C a : MvPolynomial τ R).support) :
    Finsupp.weight w e = 0 := by
  classical
  have he' : e ∈ ({0} : Finset (τ →₀ ℕ)) :=
    MvPolynomial.support_monomial_subset he
  have : e = 0 := Finset.mem_singleton.mp he'
  subst e
  exact map_zero (Finsupp.weight w)

omit [PartialOrder M] [IsOrderedAddMonoid M] in
theorem en_support_weight_X_eq (w : τ → M) (i : τ)
    {e : τ →₀ ℕ} (he : e ∈ (X i : MvPolynomial τ R).support) :
    Finsupp.weight w e = w i := by
  classical
  have he' : e ∈ ({Finsupp.single i 1} : Finset (τ →₀ ℕ)) :=
    MvPolynomial.support_monomial_subset he
  have : e = Finsupp.single i 1 := Finset.mem_singleton.mp he'
  subst e
  rw [Finsupp.weight_single]
  exact one_nsmul (w i)

omit [IsOrderedAddMonoid M] in
theorem en_support_weight_add_le (w : τ → M)
    {P Q : MvPolynomial τ R} {a : M}
    (hP : ∀ e ∈ P.support, Finsupp.weight w e ≤ a)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight w e ≤ a)
    {e : τ →₀ ℕ} (he : e ∈ (P + Q).support) :
    Finsupp.weight w e ≤ a := by
  classical
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with heP | heQ
  · exact hP e heP
  · exact hQ e heQ

omit [IsOrderedAddMonoid M] in
theorem en_support_weight_sum_le (w : τ → M)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → MvPolynomial τ R) {a : M}
    (hP : ∀ i ∈ s, ∀ e ∈ (P i).support, Finsupp.weight w e ≤ a)
    {e : τ →₀ ℕ} (he : e ∈ (s.sum P).support) :
    Finsupp.weight w e ≤ a := by
  classical
  have he' := MvPolynomial.support_sum he
  rcases Finset.mem_biUnion.mp he' with ⟨i, hi, hei⟩
  exact hP i hi e hei

theorem en_support_weight_mul_le (w : τ → M)
    {P Q : MvPolynomial τ R} {a b : M}
    (hP : ∀ e ∈ P.support, Finsupp.weight w e ≤ a)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight w e ≤ b)
    {e : τ →₀ ℕ} (he : e ∈ (P * Q).support) :
    Finsupp.weight w e ≤ a + b := by
  classical
  have he' : e ∈ P.support + Q.support := MvPolynomial.support_mul P Q he
  rcases Finset.mem_add.mp he' with ⟨eP, heP, eQ, heQ, rfl⟩
  simpa using add_le_add (hP eP heP) (hQ eQ heQ)

theorem en_support_weight_pow_le (w : τ → M)
    {P : MvPolynomial τ R} {a : M}
    (hP : ∀ e ∈ P.support, Finsupp.weight w e ≤ a) (n : ℕ)
    {e : τ →₀ ℕ} (he : e ∈ (P ^ n).support) :
    Finsupp.weight w e ≤ n • a := by
  induction n generalizing e with
  | zero =>
      simpa using le_of_eq (en_support_weight_C_eq_zero w (1 : R) he)
  | succ n ih =>
      rw [pow_succ] at he
      simpa [succ_nsmul] using en_support_weight_mul_le w
        (fun e he => ih he) hP he

theorem en_support_weight_prod_le (w : τ → M)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → MvPolynomial τ R) (a : ι → M)
    (hP : ∀ i ∈ s, ∀ e ∈ (P i).support, Finsupp.weight w e ≤ a i)
    {e : τ →₀ ℕ} (he : e ∈ (s.prod P).support) :
    Finsupp.weight w e ≤ s.sum a := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
      simpa using le_of_eq (en_support_weight_C_eq_zero w (1 : R) he)
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at he
      rw [Finset.sum_insert hi]
      exact en_support_weight_mul_le w
        (hP i (Finset.mem_insert_self i s))
        (fun e he => ih
          (fun j hj => hP j (Finset.mem_insert_of_mem hj)) he) he

theorem en_support_weight_bind₁_le (wSource : σ → M) (wTarget : τ → M)
    (f : σ → MvPolynomial τ R)
    (hf : ∀ i, ∀ e ∈ (f i).support,
      Finsupp.weight wTarget e ≤ wSource i)
    {P : MvPolynomial σ R} {a : M}
    (hP : ∀ u ∈ P.support, Finsupp.weight wSource u ≤ a)
    {e : τ →₀ ℕ} (he : e ∈ (MvPolynomial.bind₁ f P).support) :
    Finsupp.weight wTarget e ≤ a := by
  classical
  rw [MvPolynomial.as_sum P, map_sum] at he
  have he' := MvPolynomial.support_sum he
  rcases Finset.mem_biUnion.mp he' with ⟨u, hu, heu⟩
  rw [MvPolynomial.bind₁_monomial] at heu
  have hprod : ∀ v ∈ (u.support.prod fun i => f i ^ u i).support,
      Finsupp.weight wTarget v ≤ Finsupp.weight wSource u := by
    intro v hv
    simpa only [Finsupp.weight_apply, Finsupp.sum] using
      (en_support_weight_prod_le wTarget u.support
        (fun i => f i ^ u i) (fun i => u i • wSource i)
        (fun i hi v hv => en_support_weight_pow_le wTarget (hf i) (u i) hv) hv)
  have hmul := en_support_weight_mul_le wTarget
    (a := (0 : M)) (b := Finsupp.weight wSource u)
    (fun v hv => le_of_eq (en_support_weight_C_eq_zero wTarget _ hv))
    hprod heu
  have hmono : Finsupp.weight wTarget e ≤ Finsupp.weight wSource u := by
    simpa using hmul
  exact hmono.trans (hP u hu)

end SupportWeights

def en_uMinusTWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | some none => 1
  | some (some _) => 0

def en_visibleFirstWeight (d : ℕ) : LocalVariable d → ℕ
  | some (some j) => if (j : ℕ) = 0 then 1 else 0
  | _ => 0

def en_visibleAnisotropicWeight (d : ℕ) : LocalVariable d → ℕ
  | some (some j) => (j : ℕ)
  | _ => 0

def en_firstPlusUWeight (d : ℕ) : LocalVariable d → ℕ
  | some none => 1
  | some (some j) => if (j : ℕ) = 0 then 1 else 0
  | none => 0

def en_anisotropicMinusContactWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | some none => -(d : ℤ)
  | some (some j) => (j : ℤ)

def en_anisotropicMinusTWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | some none => 0
  | some (some j) => (j : ℤ)

def en_negContactWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | some none => -(d : ℤ)
  | some (some _) => 0

def en_negTWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | _ => 0

def en_globalFirstWeight (d : ℕ) : JetVariable d → ℕ
  | none => 0
  | some j => if (j : ℕ) = 1 then 1 else 0

def en_globalHigherWeight (d : ℕ) : JetVariable d → ℕ
  | none => 0
  | some j => (j : ℕ) - 1

theorem en_weight_uMinusTWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (en_uMinusTWeight d) e =
      (e (localU d) : ℤ) - e (localT d) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option, Fintype.sum_option]
  simp [en_uMinusTWeight, localU, localT]
  ring

theorem en_weight_visibleFirstWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (en_visibleFirstWeight d) e = localFirstJetExponent e := by
  classical
  rw [Finsupp.weight_apply, localFirstJetExponent,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp)]
  apply Finset.sum_congr rfl
  intro v hv
  rcases v with (_ | (_ | j))
  · simp [en_visibleFirstWeight]
  · simp [en_visibleFirstWeight]
  · simp [en_visibleFirstWeight]

theorem en_weight_visibleAnisotropicWeight {d : ℕ}
    (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (en_visibleAnisotropicWeight d) e =
      localAnisotropicWeight e := by
  classical
  rw [Finsupp.weight_apply, localAnisotropicWeight,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp)]
  apply Finset.sum_congr rfl
  intro v hv
  rcases v with (_ | (_ | j))
  · simp [en_visibleAnisotropicWeight]
  · simp [en_visibleAnisotropicWeight]
  · simp [en_visibleAnisotropicWeight, Nat.mul_comm]

theorem en_weight_firstPlusUWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (en_firstPlusUWeight d) e =
      localFirstJetExponent e + e (localU d) := by
  classical
  rw [Finsupp.weight_apply, localFirstJetExponent,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp)]
  simp_rw [Fintype.sum_option]
  simp only [en_firstPlusUWeight, localU, nsmul_eq_mul, mul_one, mul_zero,
    Nat.cast_id, zero_add]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : (j : ℕ) = 0 <;> simp [h]

theorem en_weight_anisotropicMinusContactWeight {d : ℕ}
    (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (en_anisotropicMinusContactWeight d) e =
      (localAnisotropicWeight e : ℤ) - contactOrder d e := by
  classical
  rw [Finsupp.weight_apply, localAnisotropicWeight, contactOrder,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp_rw [Fintype.sum_option]
  simp [en_anisotropicMinusContactWeight, contactWeight, sub_eq_add_neg,
    Nat.cast_sum, Nat.cast_mul, mul_comm]
  ring

theorem en_weight_anisotropicMinusTWeight {d : ℕ}
    (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (en_anisotropicMinusTWeight d) e =
      (localAnisotropicWeight e : ℤ) - e (localT d) := by
  classical
  rw [Finsupp.weight_apply, localAnisotropicWeight,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp)]
  simp_rw [Fintype.sum_option]
  simp [en_anisotropicMinusTWeight, localT, sub_eq_add_neg, Nat.cast_sum,
    mul_comm]
  ring

theorem en_weight_negContactWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (en_negContactWeight d) e = -(contactOrder d e : ℤ) := by
  classical
  rw [Finsupp.weight_apply, contactOrder,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  simp_rw [Fintype.sum_option]
  simp [en_negContactWeight, contactWeight, Nat.cast_mul, mul_comm]
  ring

theorem en_weight_negTWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (en_negTWeight d) e = -(e (localT d) : ℤ) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option, Fintype.sum_option]
  simp [en_negTWeight, localT]

theorem en_weight_globalFirstWeight {d : ℕ} (u : JetVariable d →₀ ℕ) :
    Finsupp.weight (en_globalFirstWeight d) u = firstJetExponent u := by
  classical
  rw [Finsupp.weight_apply, firstJetExponent, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option]
  simp only [en_globalFirstWeight, nsmul_eq_mul, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : (j : ℕ) = 1 <;> simp [h]

theorem en_weight_globalHigherWeight {d : ℕ} (u : JetVariable d →₀ ℕ) :
    Finsupp.weight (en_globalHigherWeight d) u = fullHigherJetWeight u := by
  classical
  rw [Finsupp.weight_apply, fullHigherJetWeight, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option]
  simp [en_globalHigherWeight, Nat.mul_comm]

def en_translateGenerator {R : Type*} [CommRing R] {d : ℕ}
    (alpha y : R) : JetVariable d → LocalPolynomial R d
  | none => C alpha + X (localT d)
  | some j => Fin.cases
      (C y + X (localT d) * X (localU d))
      (fun i => X (localY i)) j

theorem en_translateVariable_uMinusT_nonpos
    {R : Type*} [CommRing R] {d : ℕ} (alpha y : R)
    (v : JetVariable d) {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (en_translateGenerator alpha y v).support) :
    Finsupp.weight (en_uMinusTWeight d) e ≤ 0 := by
  cases v with
  | none =>
    exact en_support_weight_add_le (en_uMinusTWeight d)
      (fun z hz => (en_support_weight_C_eq_zero _ _ hz).le)
      (fun z hz => by
        rw [en_support_weight_X_eq _ (localT d) hz]
        simp [en_uMinusTWeight, localT]) he
  | some j =>
    cases j using Fin.cases with
    | zero =>
      exact en_support_weight_add_le (en_uMinusTWeight d)
        (fun z hz => (en_support_weight_C_eq_zero _ _ hz).le)
        (fun z hz => by
          have hmul := en_support_weight_mul_le (en_uMinusTWeight d)
            (a := (-1 : ℤ)) (b := (1 : ℤ))
            (fun z hz => (en_support_weight_X_eq _ (localT d) hz).le)
            (fun z hz => (en_support_weight_X_eq _ (localU d) hz).le) hz
          simpa [en_uMinusTWeight, localT, localU] using hmul) he
    | succ i =>
      rw [en_support_weight_X_eq _ (localY i) he]
      simp [en_uMinusTWeight, localY]

theorem en_translateVariable_first_le
    {R : Type*} [CommRing R] {d : ℕ} (alpha y : R)
    (v : JetVariable d) {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (en_translateGenerator alpha y v).support) :
    Finsupp.weight (en_visibleFirstWeight d) e ≤ en_globalFirstWeight d v := by
  cases v with
  | none =>
    exact en_support_weight_add_le (en_visibleFirstWeight d)
      (fun z hz => by simpa [en_globalFirstWeight] using
        (en_support_weight_C_eq_zero (en_visibleFirstWeight d) _ hz).le)
      (fun z hz => by
        rw [en_support_weight_X_eq _ (localT d) hz]
        simp [en_visibleFirstWeight, en_globalFirstWeight, localT]) he
  | some j =>
    cases j using Fin.cases with
    | zero =>
      exact en_support_weight_add_le (en_visibleFirstWeight d)
        (fun z hz => by simpa [en_globalFirstWeight] using
          (en_support_weight_C_eq_zero (en_visibleFirstWeight d) _ hz).le)
        (fun z hz => by
          have hmul := en_support_weight_mul_le (en_visibleFirstWeight d)
            (a := 0) (b := 0)
            (fun z hz => (en_support_weight_X_eq _ (localT d) hz).le)
            (fun z hz => (en_support_weight_X_eq _ (localU d) hz).le) hz
          simpa [en_visibleFirstWeight, en_globalFirstWeight, localT, localU] using hmul) he
    | succ i =>
      rw [en_support_weight_X_eq _ (localY i) he]
      simp [en_visibleFirstWeight, en_globalFirstWeight, localY]

theorem en_translateVariable_higher_le
    {R : Type*} [CommRing R] {d : ℕ} (alpha y : R)
    (v : JetVariable d) {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (en_translateGenerator alpha y v).support) :
    Finsupp.weight (en_visibleAnisotropicWeight d) e ≤ en_globalHigherWeight d v := by
  cases v with
  | none =>
    exact en_support_weight_add_le (en_visibleAnisotropicWeight d)
      (fun z hz => by simpa [en_globalHigherWeight] using
        (en_support_weight_C_eq_zero (en_visibleAnisotropicWeight d) _ hz).le)
      (fun z hz => by
        rw [en_support_weight_X_eq _ (localT d) hz]
        simp [en_visibleAnisotropicWeight, en_globalHigherWeight, localT]) he
  | some j =>
    cases j using Fin.cases with
    | zero =>
      exact en_support_weight_add_le (en_visibleAnisotropicWeight d)
        (fun z hz => by simpa [en_globalHigherWeight] using
          (en_support_weight_C_eq_zero (en_visibleAnisotropicWeight d) _ hz).le)
        (fun z hz => by
          have hmul := en_support_weight_mul_le (en_visibleAnisotropicWeight d)
            (a := 0) (b := 0)
            (fun z hz => (en_support_weight_X_eq _ (localT d) hz).le)
            (fun z hz => (en_support_weight_X_eq _ (localU d) hz).le) hz
          simpa [en_visibleAnisotropicWeight, en_globalHigherWeight, localT, localU] using hmul) he
    | succ i =>
      rw [en_support_weight_X_eq _ (localY i) he]
      simp [en_visibleAnisotropicWeight, en_globalHigherWeight, localY]

theorem en_mem_support_filterMonomials
    {R : Type*} [CommRing R] {d : ℕ}
    (predicate : (LocalVariable d →₀ ℕ) → Prop) [DecidablePred predicate]
    (F : LocalPolynomial R d) {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (filterMonomials (R := R) predicate F).support) :
    predicate e ∧ e ∈ F.support := by
  have hc := he
  rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hc
  by_cases h : predicate e
  · simp only [h, if_true] at hc
    exact ⟨h, MvPolynomial.mem_support_iff.mpr hc⟩
  · simp only [h, if_false, ne_eq, not_true_eq_false] at hc

theorem en_translatedTruncation_mem_localVSpace {K : Type} [Field K]
    {d m A K' B W C : ℕ} {Q : DPoly K d}
    (hQ : Q ∈ interpSpace K d m A K' B W C)
    (alpha y : K) :
    translatedTruncation (d := d) m alpha y Q ∈
      localVSpace (R := K) (d := d) m W := by
  classical
  have hQ' : ∀ u ∈ Q.support, GlobalEligibleExponent d m A K' B W C u := by
    intro u hu
    have := (MvPolynomial.mem_restrictSupport_iff K).mp hQ hu
    simpa using this
  rw [localVSpace, localExponentSpan, MvPolynomial.mem_restrictSupport_iff]
  intro e he
  have heFilter := en_mem_support_filterMonomials
    (R := K) (d := d) (fun z => z (localT d) < m)
    (translateToU alpha y Q) he
  rcases heFilter with ⟨hT, heTranslate⟩
  change e ∈ (MvPolynomial.bind₁ (en_translateGenerator alpha y) Q).support at heTranslate
  have hBalance : Finsupp.weight (en_uMinusTWeight d) e ≤ 0 :=
    en_support_weight_bind₁_le (fun _ : JetVariable d => (0 : ℤ))
      (en_uMinusTWeight d) (en_translateGenerator alpha y)
      (en_translateVariable_uMinusT_nonpos alpha y)
      (fun u hu => by
        rw [Finsupp.weight_apply]
        simp [Finsupp.sum]) heTranslate
  have hFirst : Finsupp.weight (en_visibleFirstWeight d) e ≤ m :=
    en_support_weight_bind₁_le (en_globalFirstWeight d) (en_visibleFirstWeight d)
      (en_translateGenerator alpha y) (en_translateVariable_first_le alpha y)
      (fun u hu => by
        rw [en_weight_globalFirstWeight]
        exact (hQ' u hu).1) heTranslate
  have hHigher : Finsupp.weight (en_visibleAnisotropicWeight d) e ≤ W :=
    en_support_weight_bind₁_le (en_globalHigherWeight d)
      (en_visibleAnisotropicWeight d) (en_translateGenerator alpha y)
      (en_translateVariable_higher_le alpha y)
      (fun u hu => by
        rw [en_weight_globalHigherWeight]
        exact (hQ' u hu).2.2.2.1) heTranslate
  refine ⟨hT, ?_, ?_, ?_⟩
  · rw [en_weight_uMinusTWeight] at hBalance
    exact_mod_cast (sub_nonpos.mp hBalance)
  · rw [en_weight_visibleFirstWeight] at hFirst
    exact hFirst
  · rw [en_weight_visibleAnisotropicWeight] at hHigher
    exact hHigher.trans (Nat.le_add_right W (e (localT d)))

theorem en_contactOrder_eq (d : ℕ) (e : LocalVariable d →₀ ℕ) :
    contactOrder d e = e none + d * e (some none) := by
  rw [contactOrder, Finsupp.sum_fintype _ _ (by intro v; simp)]
  simp [Fintype.sum_option, contactWeight]

theorem en_constraints_iff_keys {K : Type} [Field K] (pad : List Unit) {d : ℕ} (hd : 0 < d)
    {m A K' B W C : ℕ} (h2 : d + 2 ≤ pad.length) (h3 : npow pad (W + 2 * m + 1) (d + 2) ≤ pad.length)
    {Q : DPoly K d} (hQ : Q ∈ interpSpace K d m A K' B W C) (α y : K) :
    SatisfiesLocalConstraints m α y Q ↔
      ∀ l ∈ keysOf pad d m W, MvPolynomial.coeff (keyFinsupp d l) (contactTranslate (d := d) α y Q) = 0 := by
  classical
  obtain ⟨_, hmemK, hexK, _⟩ := keysOf_spec pad d m W hd h2 h3
  rw [SatisfiesLocalConstraints, lowContactCoefficients_eq_zero_iff]
  constructor
  · intro h l hl
    exact h _ (hmemK l hl).2.1
  · intro h e he
    by_contra hne
    have hmem : receivedConstraintMap (R := K) (d := d) m α y Q ∈
        contactEnvelopeSpace (R := K) (d := d) m W := by
      rw [receivedConstraintMap_eq_localConstraintMap_translatedTruncation]
      apply localConstraintMap_mem_contactEnvelopeSpace
      exact en_translatedTruncation_mem_localVSpace hQ α y
    rw [contactEnvelopeSpace, localExponentSpan, MvPolynomial.mem_restrictSupport_iff] at hmem
    have hsupp : e ∈ (receivedConstraintMap (R := K) (d := d) m α y Q).support := by
      rw [MvPolynomial.mem_support_iff]
      change MvPolynomial.coeff e (projectLowContact (R := K) (d := d) m
        (contactTranslate α y Q)) ≠ 0
      rw [projectLowContact, coeff_filterMonomials, if_pos he]
      exact hne
    have henv : ContactEnvelopeExponent (d := d) m W e := hmem hsupp
    obtain ⟨l, hl, hle⟩ := hexK e henv
    have := h l hl
    rw [hle] at this
    exact hne this

end RSC
end
end

section
noncomputable section

open scoped BigOperators

namespace RSC

open RSListDecoding MvPolynomial

def en_rwPoly (d t c : ℕ) : MvPolynomial (Option (Option (Fin d))) ℤ :=
  X none ^ t *
    (X (some none) +
      ∑ j : Fin d, C ((-1 : ℤ) ^ ((j : ℕ) + 2)) * X none ^ (j : ℕ) * X (some (some j))) ^ c

def en_expo (d : ℕ) : ℕ → (Option (Option (Fin d)) →₀ ℕ)
  | 0 => Finsupp.single (some none) 1
  | j + 1 => if h : j < d then Finsupp.single none j + Finsupp.single (some (some ⟨j, h⟩)) 1 else 0

def en_sgn (k : ℕ) : ℤ := (-1) ^ (k - 1)

def en_term (d k : ℕ) : MvPolynomial (Option (Option (Fin d))) ℤ :=
  monomial (en_expo d k) (en_sgn k)

def en_vecs (b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | c + 1 => (List.range b).flatMap (fun k => (en_vecs b c).map (fun s => k :: s))

def en_expoF (d t : ℕ) (s : List ℕ) : Option (Option (Fin d)) →₀ ℕ :=
  Finsupp.single none t + (s.map (en_expo d)).sum

theorem en_foldl_add (l : List ℕ) (a : ℕ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [List.foldl_cons, ih, Nat.add_assoc]

theorem en_lsum_eq (l : List ℕ) : lsum l = l.sum := by
  unfold lsum; rw [en_foldl_add]; simp

theorem en_rwSign_cons (k : ℕ) (s : List ℕ) : rwSign (k :: s) = en_sgn k * rwSign s := by
  unfold rwSign en_sgn
  rw [en_lsum_eq, en_lsum_eq, List.map_cons, List.sum_cons, pow_add]

theorem en_rwSign_nil : rwSign [] = 1 := by
  unfold rwSign; rw [en_lsum_eq]; simp

theorem en_list_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem en_sum_flatMap {M : Type} [AddCommMonoid M] {β : Type} (l : List β) (f : β → List M) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem en_expo_succ (d : ℕ) (j : Fin d) :
    en_expo d ((j : ℕ) + 1) = Finsupp.single none (j : ℕ) + Finsupp.single (some (some j)) 1 := by
  simp [en_expo, j.isLt]

theorem en_term_succ (d : ℕ) (j : Fin d) :
    en_term d ((j : ℕ) + 1) =
      C ((-1 : ℤ) ^ ((j : ℕ) + 2)) * X none ^ (j : ℕ) * X (some (some j)) := by
  rw [en_term, en_expo_succ, en_sgn, X_pow_eq_monomial, X, C_mul_monomial, monomial_mul]
  congr 1
  rw [pow_add]; simp

theorem en_S_eq (d : ℕ) :
    (X (some none) +
      ∑ j : Fin d, C ((-1 : ℤ) ^ ((j : ℕ) + 2)) * X none ^ (j : ℕ) * X (some (some j)) :
        MvPolynomial (Option (Option (Fin d))) ℤ) =
      ∑ k ∈ Finset.range (d + 1), en_term d k := by
  rw [Finset.sum_range_succ', add_comm (∑ k ∈ Finset.range d, en_term d (k + 1))]
  have h0 : en_term d 0 = X (some none) := by simp [en_term, en_expo, en_sgn, X]
  rw [h0, Finset.sum_range (fun k => en_term d (k + 1))]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (en_term_succ d j).symm)

theorem en_poly_expand (d t c : ℕ) :
    en_rwPoly d t c =
      ((en_vecs (d + 1) c).map (fun s => monomial (en_expoF d t s) (rwSign s))).sum := by
  induction c with
  | zero =>
    simp [en_rwPoly, en_vecs, en_expoF, en_rwSign_nil, X_pow_eq_monomial]
  | succ c ih =>
    have h1 : en_rwPoly d t (c + 1) =
        (∑ k ∈ Finset.range (d + 1), en_term d k) * en_rwPoly d t c := by
      unfold en_rwPoly; rw [← en_S_eq, pow_succ]; ring
    rw [h1, ih, Finset.sum_mul, en_vecs, List.map_flatMap, en_sum_flatMap, en_list_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply, en_term, en_expoF, en_rwSign_cons, monomial_mul,
      List.map_cons, List.sum_cons]
    congr 1
    abel_nf

theorem en_coeff_list_sum {σ : Type} {β : Type} (L : List β) (f : β → MvPolynomial σ ℤ)
    (k : σ →₀ ℕ) : coeff k (L.map f).sum = (L.map (fun s => coeff k (f s))).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [coeff_add, ih]

theorem en_coeff_rwPoly (d t c : ℕ) (k : Option (Option (Fin d)) →₀ ℕ) :
    (en_rwPoly d t c).coeff k =
      ((en_vecs (d + 1) c).map (fun s => if en_expoF d t s = k then rwSign s else 0)).sum := by
  rw [en_poly_expand, en_coeff_list_sum]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [coeff_monomial]

theorem en_mem_vecs (b : ℕ) (c : ℕ) (s : List ℕ) :
    s ∈ en_vecs b c ↔ s.length = c ∧ ∀ x ∈ s, x < b := by
  induction c generalizing s with
  | zero =>
    simp only [en_vecs, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | succ c ih =>
    simp only [en_vecs, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨k, hk, s', hs', rfl⟩
      obtain ⟨h1, h2⟩ := (ih s').mp hs'
      refine ⟨by simp [h1], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      cases s with
      | nil => simp at h1
      | cons k s' =>
        refine ⟨k, h2 k (by simp), s', (ih s').mpr ⟨by simpa using h1, ?_⟩, rfl⟩
        intro x hx; exact h2 x (by simp [hx])

theorem en_nodup_vecs (b c : ℕ) : (en_vecs b c).Nodup := by
  induction c with
  | zero => simp [en_vecs]
  | succ c ih =>
    unfold en_vecs
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => ih.map (fun s s' h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro a a' _ _ hne
    rw [Function.onFun, List.disjoint_left]
    intro s hs hs'
    simp only [List.mem_map] at hs hs'
    obtain ⟨x, _, rfl⟩ := hs
    obtain ⟨x', _, hx'⟩ := hs'
    simp only [List.cons.injEq] at hx'
    exact hne hx'.1.symm

theorem en_sum_filter_map {β : Type} (L : List β) (P : β → Bool) (f : β → ℤ) :
    ((L.filter P).map f).sum = (L.map (fun s => if P s = true then f s else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : P a = true
    · simp [h, ih]
    · simp [h, ih]

theorem en_leq_iff (a b : List ℕ) : leq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [leq]
    | cons y b => simp [leq]
  | cons x a ih =>
    cases b with
    | nil => simp [leq]
    | cons y b =>
      have := ih b
      unfold leq at this ⊢
      by_cases hxy : x = y
      · subst hxy
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
          List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.cons.injEq, true_and]
        exact this
      · simp [hxy]

theorem en_keyFinsupp_inj (d : ℕ) (l₁ l₂ : List ℕ) (h1 : l₁.length = d + 2)
    (h2 : l₂.length = d + 2) (h : keyFinsupp d l₁ = keyFinsupp d l₂) : l₁ = l₂ := by
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have key : l₁[i]?.getD 0 = l₂[i]?.getD 0 := by
    match i, hi1 with
    | 0, _ => exact congrArg (fun f => f none) h
    | 1, _ => exact congrArg (fun f => f (some none)) h
    | j + 2, hj => exact congrArg (fun f => f (some (some ⟨j, by omega⟩))) h
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at key
  simpa using key

theorem en_finsupp_list_sum_apply {α : Type} (s : List ℕ) (f : ℕ → (α →₀ ℕ)) (v : α) :
    (s.map f).sum v = (s.map (fun x => f x v)).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih]

theorem en_sum_ite_len (s : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.map (fun x => if p x then 1 else 0)).sum = (s.filter (fun x => decide (p x))).length := by
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases h : p a
    · simp [h, ih, Nat.add_comm]
    · simp [h, ih]

theorem en_expo_none (d x : ℕ) (hx : x < d + 1) : en_expo d x none = x - 1 := by
  cases x with
  | zero => simp [en_expo]
  | succ j => simp [en_expo, dif_pos (show j < d by omega)]

theorem en_expo_E (d x : ℕ) (hx : x < d + 1) :
    en_expo d x (some none) = if x = 0 then 1 else 0 := by
  cases x with
  | zero => simp [en_expo]
  | succ j => simp [en_expo, dif_pos (show j < d by omega)]

theorem en_expo_Y (d x : ℕ) (hx : x < d + 1) (j : Fin d) :
    en_expo d x (some (some j)) = if x = (j : ℕ) + 1 then 1 else 0 := by
  cases x with
  | zero => simp [en_expo]
  | succ i =>
    simp only [en_expo, dif_pos (show i < d by omega), Finsupp.add_apply]
    by_cases h : i = (j : ℕ)
    · subst h; simp
    · have : (⟨i, by omega⟩ : Fin d) ≠ j := fun h' => h (by rw [← h'])
      simp [this, h]

theorem en_keyFinsupp_rwExp (d t : ℕ) (s : List ℕ) (hs : ∀ x ∈ s, x < d + 1) :
    keyFinsupp d (rwExp d t s) = en_expoF d t s := by
  ext v
  rcases v with _ | _ | j
  · change (rwExp d t s)[0]?.getD 0 = _
    simp only [rwExp, en_expoF, Finsupp.add_apply, en_finsupp_list_sum_apply,
      Finsupp.single_eq_same, en_lsum_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.getD_some]
    congr 1
    congr 1
    apply List.map_congr_left
    intro x hx; rw [en_expo_none d x (hs x hx)]
  · change (rwExp d t s)[1]?.getD 0 = _
    simp only [rwExp, en_expoF, Finsupp.add_apply, en_finsupp_list_sum_apply]
    rw [Finsupp.single_eq_of_ne (by simp), zero_add]
    rw [List.map_congr_left (fun x hx => en_expo_E d x (hs x hx)), en_sum_ite_len]
    simp
  · change (rwExp d t s)[(j : ℕ) + 2]?.getD 0 = _
    simp only [en_expoF, Finsupp.add_apply, en_finsupp_list_sum_apply]
    rw [Finsupp.single_eq_of_ne (by simp), zero_add]
    rw [List.map_congr_left (fun x hx => en_expo_Y d x (hs x hx) j), en_sum_ite_len]
    simp [rwExp, j.isLt]

theorem en_rwExp_length (d t : ℕ) (s : List ℕ) : (rwExp d t s).length = d + 2 := by
  simp [rwExp]

theorem en_tabVal (pad : List Unit) (d t c : ℕ) (e' : List ℕ) (he' : e'.length = d + 2)
    (hc : c ≤ pad.length) (hb : (d + 1) ^ c ≤ pad.length) :
    tabVal pad d t c e' = (en_rwPoly d t c).coeff (keyFinsupp d e') := by
  obtain ⟨hnd, hmem⟩ := bvecs_spec hc hb
  have hperm : (bvecs pad (d + 1) c).Perm (en_vecs (d + 1) c) :=
    (List.perm_ext_iff_of_nodup hnd (en_nodup_vecs _ _)).mpr
      (fun s => by rw [hmem, en_mem_vecs])
  unfold tabVal
  rw [en_sum_filter_map, (hperm.map _).sum_eq, en_coeff_rwPoly]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hs' := ((en_mem_vecs _ _ s).mp hs).2
  have hiff : leq (rwExp d t s) e' = true ↔ en_expoF d t s = keyFinsupp d e' := by
    rw [en_leq_iff, ← en_keyFinsupp_rwExp d t s hs']
    constructor
    · rintro rfl; rfl
    · intro h; exact en_keyFinsupp_inj d _ _ (en_rwExp_length d t s) he' h
  by_cases h : en_expoF d t s = keyFinsupp d e'
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

end RSC
end
end

section
namespace RSC

section Arith

variable {K : Type} [Field K] {T : TF} {e : ℕ → K}

theorem en_fsum_aux (hT : Rep T K e) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < tq T) (a : ℕ)
    (ha : a < tq T) :
    xs.foldl (fadd T) a < tq T ∧ e (xs.foldl (fadd T) a) = e a + (xs.map e).sum := by
  induction xs generalizing a with
  | nil => simp [ha]
  | cons x xs ih =>
    have hx : x < tq T := hxs x (by simp)
    obtain ⟨h1, h2⟩ := ih (fun z hz => hxs z (by simp [hz])) (fadd T a x) (hT.add_lt a x ha hx)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, hT.add_eq a x ha hx, List.map_cons, List.sum_cons, add_assoc]

theorem en_fsum (hT : Rep T K e) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < tq T) :
    fsum T xs < tq T ∧ e (fsum T xs) = (xs.map e).sum := by
  obtain ⟨h1, h2⟩ := en_fsum_aux hT xs hxs (tz T) hT.z_lt
  exact ⟨h1, by rw [fsum, h2, hT.z_eq, zero_add]⟩

theorem en_fpow_aux (hT : Rep T K e) (a : ℕ) (ha : a < tq T) (L : List ℕ) (b : ℕ)
    (hb : b < tq T) :
    L.foldl (fun acc _ => fmul T acc a) b < tq T ∧
      e (L.foldl (fun acc _ => fmul T acc a) b) = e b * e a ^ L.length := by
  induction L generalizing b with
  | nil => simp [hb]
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := ih (fmul T b a) (hT.mul_lt b a hb ha)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, hT.mul_eq b a hb ha, List.length_cons, pow_succ]
    ring

theorem en_fpow (hT : Rep T K e) (pad : List Unit) (a n : ℕ) (ha : a < tq T)
    (hn : n ≤ pad.length) :
    fpow pad T a n < tq T ∧ e (fpow pad T a n) = e a ^ n := by
  obtain ⟨h1, h2⟩ := en_fpow_aux hT a ha (rng pad n) (to1 T) hT.o_lt
  refine ⟨h1, ?_⟩
  rw [fpow, h2, hT.o_eq, one_mul, rng_eq hn, List.length_range]

theorem en_fnat (hT : Rep T K e) (n : ℕ) : fnat T n < tq T ∧ e (fnat T n) = (n : K) := by
  induction n using Nat.binaryRec' with
  | zero => simp [fnat, Nat.zero_bits, hT.z_lt, hT.z_eq]
  | bit b n hn ih =>
    obtain ⟨i1, i2⟩ := ih
    have hb : fnat T (Nat.bit b n) =
        (if b then fadd T (fadd T (fnat T n) (fnat T n)) (to1 T)
          else fadd T (fnat T n) (fnat T n)) := by
      unfold fnat
      rw [Nat.bits_append_bit n b hn, List.reverse_cons, List.foldl_append]
      rfl
    have hadd := hT.add_lt _ _ i1 i1
    rw [hb, Nat.bit_val]
    cases b with
    | false =>
      refine ⟨hadd, ?_⟩
      simp only [Bool.false_eq_true, if_false, Bool.toNat_false, add_zero]
      rw [hT.add_eq _ _ i1 i1, i2]; push_cast; ring
    | true =>
      refine ⟨hT.add_lt _ _ hadd hT.o_lt, ?_⟩
      simp only [if_true, Bool.toNat_true]
      rw [hT.add_eq _ _ hadd hT.o_lt, hT.add_eq _ _ i1 i1, i2, hT.o_eq]; push_cast; ring

theorem en_fint (hT : Rep T K e) (z : ℤ) : fint T z < tq T ∧ e (fint T z) = (z : K) := by
  obtain ⟨h1, h2⟩ := en_fnat hT z.natAbs
  unfold fint
  split_ifs with h
  · refine ⟨hT.neg_lt _ h1, ?_⟩
    rw [hT.neg_eq _ h1, h2]
    have : ((z.natAbs : ℤ) : K) = ((-z : ℤ) : K) := by congr 1; omega
    rw [← Int.cast_natCast, this]; push_cast; ring
  · refine ⟨h1, ?_⟩
    rw [h2, ← Int.cast_natCast]
    congr 1; omega

theorem en_dfac_eq (pad : List Unit) (u s : ℕ) (hs : s ≤ pad.length) :
    dfac pad u s = u.descFactorial s := by
  unfold dfac
  rw [rng_eq hs]
  clear hs
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, ih, Nat.descFactorial_succ]
    simp [mul_comm]

theorem en_fac_eq (pad : List Unit) (s : ℕ) (hs : s ≤ pad.length) :
    fac pad s = s.factorial := by
  unfold fac
  rw [rng_eq hs]
  clear hs
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, ih, Nat.factorial_succ]
    simp [mul_comm]

theorem en_nchs_eq (pad : List Unit) (u s : ℕ) (hs : s ≤ pad.length) :
    nchs pad u s = u.choose s := by
  unfold nchs
  rw [en_dfac_eq pad u s hs, en_fac_eq pad s hs, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos s)]

theorem en_fchs (hT : Rep T K e) (pad : List Unit) (u s : ℕ) (hs : s ≤ pad.length) :
    fchs pad T u s < tq T ∧ e (fchs pad T u s) = ((u.choose s : ℕ) : K) := by
  unfold fchs
  rw [← en_nchs_eq pad u s hs]
  exact en_fnat hT _

end Arith

end RSC
end

section
noncomputable section

open scoped BigOperators

namespace RSC

open RSListDecoding MvPolynomial

section CT

variable {K : Type} [Field K]

theorem en_monomial_prod {σ : Type} [Fintype σ] [DecidableEq σ]
    (s : σ →₀ ℕ) : (monomial s (1 : K)) = ∏ v, X v ^ s v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by intro i; simp)]

theorem en_CT_X_none {d : ℕ} (α y : K) :
    contactTranslate (d := d) α y (X none) = C α + X none := by
  simp [contactTranslate, translateToU, rewriteUToE, localT]

theorem en_CT_X_zero {d : ℕ} (α y : K) :
    contactTranslate (d := d) α y (X (some 0)) =
      C y + X none * (X (some none) + localJetSum (R := K) (d := d)) := by
  simp [contactTranslate, translateToU, rewriteUToE, localT, localU, localE]

theorem en_CT_X_succ {d : ℕ} (α y : K) (i : Fin d) :
    contactTranslate (d := d) α y (X (some i.succ)) = X (some (some i)) := by
  simp [contactTranslate, translateToU, rewriteUToE, localY]

theorem en_keyFinsupp_none (d : ℕ) (l : List ℕ) : keyFinsupp d l none = l[0]?.getD 0 := rfl
theorem en_keyFinsupp_E (d : ℕ) (l : List ℕ) : keyFinsupp d l (some none) = l[1]?.getD 0 := rfl
theorem en_keyFinsupp_Y (d : ℕ) (l : List ℕ) (j : Fin d) :
    keyFinsupp d l (some (some j)) = l[j.val + 2]?.getD 0 := rfl

theorem en_CT_monomial {d : ℕ} (α y : K) (u : List ℕ) :
    contactTranslate (d := d) α y (monomial (expF d u) 1) =
      ((C α + X none) ^ (u[0]?.getD 0) *
        (C y + X none * (X (some none) + localJetSum (R := K) (d := d))) ^ (u[1]?.getD 0)) *
      monomial (keyFinsupp d ([0, 0] ++ u.drop 2)) 1 := by
  classical
  rw [en_monomial_prod, en_monomial_prod, map_prod]
  simp only [map_pow]
  rw [Fintype.prod_option, Fin.prod_univ_succ, Fintype.prod_option, Fintype.prod_option]
  rw [en_CT_X_none, en_CT_X_zero]
  simp only [en_CT_X_succ, en_keyFinsupp_none, en_keyFinsupp_E, en_keyFinsupp_Y]
  have h1 : expF d u none = u[0]?.getD 0 := rfl
  have h2 : expF d u (some 0) = u[1]?.getD 0 := rfl
  have h3 : ∀ i : Fin d, expF d u (some i.succ) = u[i.val + 2]?.getD 0 := fun i => rfl
  simp only [h1, h2, h3]
  simp [mul_assoc, Nat.add_comm]

theorem en_reindex {M : Type} [AddCommMonoid M] (g : ℕ → ℕ → M) (a b m : ℕ)
    (h1 : ∀ i c, a < i → g i c = 0) (h2 : ∀ i c, b < c → g i c = 0)
    (h3 : ∀ i c, m ≤ i + c → g i c = 0) :
    ∑ i ∈ Finset.range (a + 1), ∑ c ∈ Finset.range (b + 1), g i c =
      ∑ t ∈ Finset.range m, ∑ c ∈ Finset.range (t + 1), g (t - c) c := by
  set N := a + b + m + 1 with hN
  have hL : ∑ i ∈ Finset.range (a + 1), ∑ c ∈ Finset.range (b + 1), g i c =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, g p.1 p.2 := by
    rw [← Finset.sum_product']
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro p _ hp
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rcases hp with hp | hp
      · exact h1 _ _ (by omega)
      · exact h2 _ _ (by omega)
  have hR : ∑ t ∈ Finset.range m, ∑ c ∈ Finset.range (t + 1), g (t - c) c =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < m), g p.1 p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => (x.1 - x.2, x.2)) (fun p _ => ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨t, c⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · intro p hp
      simp
    · intro x hx; rfl
  rw [hL, hR, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rfl
  · exact h3 p.1 p.2 (by omega)

theorem en_rwPoly_map {d t c : ℕ} :
    map (Int.castRingHom K) (en_rwPoly d t c) =
      X none ^ t * (X (some none) + localJetSum (R := K) (d := d)) ^ c := by
  simp [en_rwPoly, localJetSum, localJetTerm, localT, localY, map_sum]

theorem en_coeff_rwPoly_zero {d t c : ℕ} (k : LocalVariable d →₀ ℕ) (hk : k none < t) :
    coeff k (en_rwPoly d t c) = 0 := by
  classical
  unfold en_rwPoly
  rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
  intro h
  have := h none
  simp at this
  omega

theorem en_expand {d : ℕ} (α y : K) (a b : ℕ) :
    (C α + X none) ^ a *
        (C y + X none * (X (some none) + localJetSum (R := K) (d := d))) ^ b =
      ∑ i ∈ Finset.range (a + 1), ∑ c ∈ Finset.range (b + 1),
        C (((b.choose c : K) * y ^ (b - c)) * ((a.choose i : K) * α ^ (a - i))) *
          map (Int.castRingHom K) (en_rwPoly d (i + c) c) := by
  rw [add_comm (C α), add_comm (C y), add_pow, add_pow, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro c _
  rw [en_rwPoly_map]
  simp only [map_mul, map_pow, map_natCast, mul_pow]
  ring

theorem en_coeff_F {d m : ℕ} (α y : K) (a b : ℕ) (k : LocalVariable d →₀ ℕ) (hk : k none < m) :
    coeff k ((C α + X none) ^ a *
        (C y + X none * (X (some none) + localJetSum (R := K) (d := d))) ^ b) =
      ∑ t ∈ Finset.range m, ∑ c ∈ Finset.range (t + 1),
        ((b.choose c : K) * y ^ (b - c)) * ((a.choose (t - c) : K) * α ^ (a - (t - c))) *
          ((coeff k (en_rwPoly d t c) : ℤ) : K) := by
  rw [en_expand]
  simp only [coeff_sum, coeff_C_mul, coeff_map, eq_intCast]
  have := en_reindex (fun i c => ((b.choose c : K) * y ^ (b - c)) *
      ((a.choose i : K) * α ^ (a - i)) * ((coeff k (en_rwPoly d (i + c) c) : ℤ) : K)) a b m
    (fun i c h => by simp [Nat.choose_eq_zero_of_lt h])
    (fun i c h => by simp [Nat.choose_eq_zero_of_lt h])
    (fun i c h => by simp [en_coeff_rwPoly_zero k (show k none < i + c by omega)])
  rw [this]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro c hc
  rw [Finset.mem_range] at hc
  rw [show t - c + c = t by omega]

end CT

section Keys

theorem en_sub_get (e u : List ℕ) (j : ℕ) (hj : j + 2 < e.length) (hju : j + 2 < u.length) :
    (e.take 2 ++ ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2))[j + 2]?.getD 0 =
      e[j + 2]?.getD 0 - u[j + 2]?.getD 0 := by
  have h2 : (e.take 2).length = 2 := by simp; omega
  rw [List.getElem?_append_right (by omega), h2, Nat.add_sub_cancel]
  have h3 : ((e.drop 2).zip (u.drop 2))[j]? = some (e[j + 2], u[j + 2]) := by
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp [Nat.add_comm]
  rw [List.getElem?_map, h3, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hju]
  rfl

theorem en_key_get01 (e zs : List ℕ) (he : 2 ≤ e.length) :
    (e.take 2 ++ zs)[0]?.getD 0 = e[0]?.getD 0 ∧ (e.take 2 ++ zs)[1]?.getD 0 = e[1]?.getD 0 := by
  constructor
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]; simp
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]; simp

theorem en_key_sub (d : ℕ) (e u : List ℕ) (hl : e.length = d + 2) (hu : u.length = d + 2) :
    keyFinsupp d (e.take 2 ++ ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2)) =
      keyFinsupp d e - keyFinsupp d ([0, 0] ++ u.drop 2) := by
  obtain ⟨g0, g1⟩ := en_key_get01 e (((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2)) (by omega)
  ext v
  rcases v with _ | _ | j
  · rw [Finsupp.tsub_apply, en_keyFinsupp_none, en_keyFinsupp_none, en_keyFinsupp_none, g0]; simp
  · rw [Finsupp.tsub_apply, en_keyFinsupp_E, en_keyFinsupp_E, en_keyFinsupp_E, g1]; simp
  · rw [Finsupp.tsub_apply, en_keyFinsupp_Y, en_keyFinsupp_Y, en_keyFinsupp_Y,
      en_sub_get e u j (by omega) (by omega)]
    simp [List.getElem?_drop, Nat.add_comm]

theorem en_cond_iff (d : ℕ) (e u : List ℕ) (hl : e.length = d + 2) (hu : u.length = d + 2) :
    (((u.drop 2).zip (e.drop 2)).filter (fun p => decide (p.2 < p.1))).isEmpty = true ↔
      keyFinsupp d ([0, 0] ++ u.drop 2) ≤ keyFinsupp d e := by
  rw [List.isEmpty_iff, List.filter_eq_nil_iff, Finsupp.le_def]
  constructor
  · intro h v
    rcases v with _ | _ | j
    · rw [en_keyFinsupp_none]; simp
    · rw [en_keyFinsupp_E]; simp
    · rw [en_keyFinsupp_Y, en_keyFinsupp_Y]
      have hmem : (u[j.val + 2], e[j.val + 2]) ∈ (u.drop 2).zip (e.drop 2) := by
        rw [List.mem_iff_getElem]
        exact ⟨j.val, by simp; omega, by simp [Nat.add_comm]⟩
      have := h _ hmem
      simp only [decide_eq_true_eq, not_lt] at this
      simp [List.getElem?_drop, Nat.add_comm, List.getElem?_eq_getElem (show j.val + 2 < e.length by omega),
        List.getElem?_eq_getElem (show j.val + 2 < u.length by omega)]
      simpa [Nat.add_comm] using this
  · intro h p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    simp only [List.length_zip, List.length_drop, hl, hu, min_self] at hi
    have := h (some (some ⟨i, by omega⟩))
    rw [en_keyFinsupp_Y, en_keyFinsupp_Y] at this
    simp [List.getElem?_drop, List.getElem?_eq_getElem (show i + 2 < e.length by omega),
      List.getElem?_eq_getElem (show 2 + i < u.length by omega)] at this
    simp only [List.getElem_zip, List.getElem_drop, decide_eq_true_eq, not_lt]
    simpa [Nat.add_comm] using this

end Keys

section Main

variable {K : Type} [Field K] {T : TF} {e : ℕ → K}

theorem en_term_lt (hT : Rep T K e) (pad : List Unit) (a y u0 u1 t c : ℕ) (z : ℤ)
    (ha : a < tq T) (hy : y < tq T) :
    fmul T (fmul T (fmul T (fchs pad T u1 c) (fpow pad T y (u1 - c)))
        (fmul T (fchs pad T u0 (t - c)) (fpow pad T a (u0 - (t - c))))) (fint T z) < tq T := by
  have p1 := (en_fpow_aux hT y hy (rng pad (u1 - c)) (to1 T) hT.o_lt).1
  have p2 := (en_fpow_aux hT a ha (rng pad (u0 - (t - c))) (to1 T) hT.o_lt).1
  have c1 := (en_fnat hT (nchs pad u1 c)).1
  have c2 := (en_fnat hT (nchs pad u0 (t - c))).1
  have z1 := (en_fint hT z).1
  unfold fpow at *
  unfold fchs at *
  exact hT.mul_lt _ _ (hT.mul_lt _ _ (hT.mul_lt _ _ c1 p1) (hT.mul_lt _ _ c2 p2)) z1

theorem en_term_eq (hT : Rep T K e) (pad : List Unit) (a y u0 u1 t c : ℕ) (z : ℤ)
    (ha : a < tq T) (hy : y < tq T) (hc : c ≤ pad.length) (htc : t - c ≤ pad.length)
    (h0 : u0 ≤ pad.length) (h1 : u1 ≤ pad.length) :
    e (fmul T (fmul T (fmul T (fchs pad T u1 c) (fpow pad T y (u1 - c)))
        (fmul T (fchs pad T u0 (t - c)) (fpow pad T a (u0 - (t - c))))) (fint T z)) =
      ((u1.choose c : K) * e y ^ (u1 - c)) * ((u0.choose (t - c) : K) * e a ^ (u0 - (t - c))) *
        (z : K) := by
  obtain ⟨p1, q1⟩ := en_fpow hT pad y (u1 - c) hy (by omega)
  obtain ⟨p2, q2⟩ := en_fpow hT pad a (u0 - (t - c)) ha (by omega)
  obtain ⟨c1, d1⟩ := en_fchs hT pad u1 c hc
  obtain ⟨c2, d2⟩ := en_fchs hT pad u0 (t - c) htc
  obtain ⟨z1, z2⟩ := en_fint hT z
  rw [hT.mul_eq _ _ (hT.mul_lt _ _ (hT.mul_lt _ _ c1 p1) (hT.mul_lt _ _ c2 p2)) z1,
    hT.mul_eq _ _ (hT.mul_lt _ _ c1 p1) (hT.mul_lt _ _ c2 p2),
    hT.mul_eq _ _ c1 p1, hT.mul_eq _ _ c2 p2, q1, q2, d1, d2, z2]

theorem entry_spec {K : Type} [Field K] {T : TF} {e : ℕ → K} (hT : Rep T K e) (pad : List Unit)
    (d m W : ℕ) (hd : 0 < d) (a y : ℕ) (ha : a < tq T) (hy : y < tq T)
    (l u : List ℕ) (hl : l ∈ keysOf pad d m W) (hu : u.length = d + 2)
    (h1 : m + d + 2 ≤ pad.length) (h2 : u[0]?.getD 0 ≤ pad.length) (h3 : u[1]?.getD 0 ≤ pad.length)
    (h4 : npow pad (d + 1) m ≤ pad.length)
    (h5 : npow pad (W + 2 * m + 1) (d + 2) ≤ pad.length) :
    entry pad T d m a y l u < tq T ∧
    e (entry pad T d m a y l u) =
      MvPolynomial.coeff (keyFinsupp d l)
        (contactTranslate (d := d) (e a) (e y) (MvPolynomial.monomial (expF d u) (1 : K))) := by
  classical
  have hm : m ≤ pad.length := by omega
  have hll : l.length = d + 2 := ((keysOf_spec pad d m W hd (by omega) h5).2.1 l hl).1
  have hl1 : l[0]?.getD 0 + d * l[1]?.getD 0 < m := by
    unfold keysOf at hl; rw [List.mem_filter] at hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.2.1.1
  have hpw : (d + 1) ^ m ≤ pad.length := by rwa [npow_eq (d + 1) hm] at h4
  rw [en_CT_monomial, coeff_mul_monomial']
  unfold entry
  by_cases hc : keyFinsupp d ([0, 0] ++ u.drop 2) ≤ keyFinsupp d l
  · rw [if_pos ((en_cond_iff d l u hll hu).mpr hc), if_pos hc, mul_one, ← en_key_sub d l u hll hu]
    set l' := l.take 2 ++ ((l.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2) with hl'
    have hl'len : l'.length = d + 2 := by
      rw [hl']; simp [hll, hu]; omega
    have hk : (keyFinsupp d l') none < m := by
      rw [en_keyFinsupp_none, (en_key_get01 l _ (by omega)).1]; omega
    obtain ⟨hlt, heq⟩ := en_fsum hT
      ((rng pad m).flatMap (fun t => (rng pad (t + 1)).map (fun c =>
        fmul T (fmul T (fmul T (fchs pad T (u[1]?.getD 0) c) (fpow pad T y (u[1]?.getD 0 - c)))
          (fmul T (fchs pad T (u[0]?.getD 0) (t - c)) (fpow pad T a (u[0]?.getD 0 - (t - c)))))
          (fint T (tabVal pad d t c l')))))
      (by
        intro x hx
        simp only [List.mem_flatMap, List.mem_map] at hx
        obtain ⟨t, _, c, _, rfl⟩ := hx
        exact en_term_lt hT pad a y _ _ t c _ ha hy)
    refine ⟨hlt, ?_⟩
    rw [heq, en_coeff_F (m := m) (e a) (e y) _ _ _ hk]
    rw [List.map_flatMap, en_sum_flatMap, rng_eq hm, en_list_sum_range]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [rng_eq (show t + 1 ≤ pad.length by omega), List.map_map, en_list_sum_range]
    apply Finset.sum_congr rfl
    intro c hc'
    rw [Finset.mem_range] at hc'
    simp only [Function.comp_apply]
    rw [en_term_eq hT pad a y _ _ t c _ ha hy (by omega) (by omega) h2 h3,
      en_tabVal pad d t c l' hl'len (by omega)
        (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpw)]
  · rw [if_neg (fun h => hc ((en_cond_iff d l u hll hu).mp h)), if_neg hc]
    exact ⟨hT.z_lt, hT.z_eq⟩

theorem constraints_iff_keys {K : Type} [Field K] (pad : List Unit) {d : ℕ} (hd : 0 < d)
    {m A K' B W C : ℕ} (h2 : d + 2 ≤ pad.length) (h3 : npow pad (W + 2 * m + 1) (d + 2) ≤ pad.length)
    {Q : DPoly K d} (hQ : Q ∈ interpSpace K d m A K' B W C) (α y : K) :
    SatisfiesLocalConstraints m α y Q ↔
      ∀ l ∈ keysOf pad d m W, MvPolynomial.coeff (keyFinsupp d l) (contactTranslate (d := d) α y Q) = 0 :=
  en_constraints_iff_keys pad hd h2 h3 hQ α y

end Main

end RSC
end
end

section
namespace RSC

section GS

variable {K : Type} [Field K] {T : TF} {e : ℕ → K}

def gs_v (T : TF) (e : ℕ → K) (r : List ℕ) (j : ℕ) : K := e (r[j]?.getD (tz T))

def gs_D (T : TF) (e : ℕ → K) (N : ℕ) (r : List ℕ) (w : ℕ → K) : K :=
  ∑ j ∈ Finset.range N, gs_v T e r j * w j

theorem gs_get_lt (hz : tz T < tq T) (r : List ℕ) (hr : ∀ a ∈ r, a < tq T) (j : ℕ) :
    r[j]?.getD (tz T) < tq T := by
  cases h : r[j]? with
  | none => simpa using hz
  | some x => simpa using hr x (List.mem_of_getElem? h)

theorem gs_dotZ : ∀ (N : ℕ) (r v : List ℕ), r.length = N → v.length = N →
    ((r.zip v).map (fun p => e p.1 * e p.2)).sum = gs_D T e N r (gs_v T e v) := by
  intro N r
  induction r generalizing N with
  | nil => intro v h1 _; subst h1; simp [gs_D]
  | cons a r ih =>
    intro v h1 h2
    cases v with
    | nil => simp at h1 h2; omega
    | cons b v =>
      simp at h1 h2
      subst h1
      have := ih r.length v rfl (by omega)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      rw [this, gs_D, gs_D, Finset.sum_range_succ']
      simp only [gs_v, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      ring

theorem gs_axpy_len (a : ℕ) (x y : List ℕ) : (axpy T a x y).length = min y.length x.length := by
  simp [axpy]

theorem gs_axpy_lt (hT : Rep T K e) (a : ℕ) (ha : a < tq T) (x y : List ℕ)
    (hx : ∀ b ∈ x, b < tq T) (hy : ∀ b ∈ y, b < tq T) : ∀ b ∈ axpy T a x y, b < tq T := by
  intro b hb
  simp only [axpy, List.mem_map] at hb
  obtain ⟨p, hp, rfl⟩ := hb
  have hh := List.of_mem_zip hp
  exact hT.add_lt _ _ (hy _ hh.1) (hT.neg_lt _ (hT.mul_lt _ _ ha (hx _ hh.2)))

theorem gs_axpy_v (hT : Rep T K e) (a : ℕ) (ha : a < tq T) (x y : List ℕ)
    (hx : ∀ b ∈ x, b < tq T) (hy : ∀ b ∈ y, b < tq T) (hl : x.length = y.length) (j : ℕ) :
    gs_v T e (axpy T a x y) j = gs_v T e y j - e a * gs_v T e x j := by
  simp only [gs_v, axpy, List.getElem?_map]
  by_cases hj : j < y.length
  · have hj' : j < x.length := by omega
    rw [List.getElem?_eq_getElem (by simp; omega : j < (y.zip x).length), List.getElem_zip]
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj']
    simp only [Option.map_some, Option.getD_some, fsub]
    have h1 := hx _ (List.getElem_mem hj')
    have h2 := hy _ (List.getElem_mem hj)
    rw [hT.add_eq _ _ h2 (hT.neg_lt _ (hT.mul_lt _ _ ha h1)), hT.neg_eq _ (hT.mul_lt _ _ ha h1),
      hT.mul_eq _ _ ha h1]
    ring
  · rw [List.getElem?_eq_none (by simp [List.length_zip]; omega), List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega)]
    simp [hT.z_eq]

theorem gs_scale_len (a : ℕ) (x : List ℕ) : (scaleV T a x).length = x.length := by simp [scaleV]

theorem gs_scale_lt (hT : Rep T K e) (a : ℕ) (ha : a < tq T) (x : List ℕ)
    (hx : ∀ b ∈ x, b < tq T) : ∀ b ∈ scaleV T a x, b < tq T := by
  intro b hb
  simp only [scaleV, List.mem_map] at hb
  obtain ⟨p, hp, rfl⟩ := hb
  exact hT.mul_lt _ _ ha (hx _ hp)

theorem gs_scale_v (hT : Rep T K e) (a : ℕ) (ha : a < tq T) (x : List ℕ)
    (hx : ∀ b ∈ x, b < tq T) (j : ℕ) :
    gs_v T e (scaleV T a x) j = e a * gs_v T e x j := by
  simp only [gs_v, scaleV, List.getElem?_map]
  cases h : x[j]? with
  | none => simp [hT.z_eq]
  | some b =>
    simp only [Option.map_some, Option.getD_some]
    exact hT.mul_eq _ _ ha (hx _ (List.mem_of_getElem? h))

theorem gs_D_axpy (hT : Rep T K e) (N a : ℕ) (ha : a < tq T) (x y : List ℕ)
    (hx : ∀ b ∈ x, b < tq T) (hy : ∀ b ∈ y, b < tq T) (hl : x.length = y.length)
    (w : ℕ → K) : gs_D T e N (axpy T a x y) w = gs_D T e N y w - e a * gs_D T e N x w := by
  simp only [gs_D, gs_axpy_v hT a ha x y hx hy hl, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_assoc]

theorem gs_D_scale (hT : Rep T K e) (N a : ℕ) (ha : a < tq T) (x : List ℕ)
    (hx : ∀ b ∈ x, b < tq T) (w : ℕ → K) :
    gs_D T e N (scaleV T a x) w = e a * gs_D T e N x w := by
  simp only [gs_D, gs_scale_v hT a ha x hx, Finset.mul_sum, mul_assoc]

theorem gs_red_cons (pr : ℕ × List ℕ) (rest : List (ℕ × List ℕ)) (r : List ℕ) :
    reduceRow T (pr :: rest) r = reduceRow T rest (axpy T (r[pr.1]?.getD (tz T)) pr.2 r) := rfl

theorem gs_red_len (N : ℕ) : ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ pr ∈ piv, pr.2.length = N) → r.length = N → (reduceRow T piv r).length = N := by
  intro piv
  induction piv with
  | nil => intro r _ h; exact h
  | cons pr rest ih =>
    intro r hp hr
    rw [gs_red_cons]
    apply ih _ (fun x hx => hp x (by simp [hx]))
    rw [gs_axpy_len, hr, hp pr (by simp)]; simp

theorem gs_red_lt (hT : Rep T K e) : ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ pr ∈ piv, ∀ a ∈ pr.2, a < tq T) → (∀ b ∈ r, b < tq T) →
    ∀ b ∈ reduceRow T piv r, b < tq T := by
  intro piv
  induction piv with
  | nil => intro r _ h; exact h
  | cons pr rest ih =>
    intro r hp hr
    rw [gs_red_cons]
    exact ih _ (fun x hx => hp x (by simp [hx]))
      (gs_axpy_lt hT _ (gs_get_lt hT.z_lt r hr _) _ _ (hp pr (by simp)) hr)

theorem gs_red_D (hT : Rep T K e) (N : ℕ) (w : ℕ → K) :
    ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ pr ∈ piv, pr.2.length = N ∧ ∀ a ∈ pr.2, a < tq T) → r.length = N → (∀ b ∈ r, b < tq T) →
    (∀ pr ∈ piv, gs_D T e N pr.2 w = 0) →
    gs_D T e N (reduceRow T piv r) w = gs_D T e N r w := by
  intro piv
  induction piv with
  | nil => intro r _ _ _ _; rfl
  | cons pr rest ih =>
    intro r hp hr hrl hw
    rw [gs_red_cons]
    have hl : pr.2.length = r.length := by rw [(hp pr (by simp)).1, hr]
    have ha := gs_get_lt hT.z_lt r hrl pr.1
    rw [ih _ (fun x hx => hp x (by simp [hx])) (by rw [gs_axpy_len, hr, (hp pr (by simp)).1]; simp)
      (gs_axpy_lt hT _ ha _ _ (hp pr (by simp)).2 hrl)
      (fun x hx => hw x (by simp [hx])), gs_D_axpy hT N _ ha _ _ (hp pr (by simp)).2 hrl hl,
      hw pr (by simp)]
    ring

theorem gs_red_v (hT : Rep T K e) (N c0 : ℕ) :
    ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ pr ∈ piv, pr.2.length = N ∧ ∀ a ∈ pr.2, a < tq T) → r.length = N → (∀ b ∈ r, b < tq T) →
    (∀ pr ∈ piv, gs_v T e pr.2 c0 = 0) →
    gs_v T e (reduceRow T piv r) c0 = gs_v T e r c0 := by
  intro piv
  induction piv with
  | nil => intro r _ _ _ _; rfl
  | cons pr rest ih =>
    intro r hp hr hrl hw
    rw [gs_red_cons]
    have hl : pr.2.length = r.length := by rw [(hp pr (by simp)).1, hr]
    have ha := gs_get_lt hT.z_lt r hrl pr.1
    rw [ih _ (fun x hx => hp x (by simp [hx])) (by rw [gs_axpy_len, hr, (hp pr (by simp)).1]; simp)
      (gs_axpy_lt hT _ ha _ _ (hp pr (by simp)).2 hrl)
      (fun x hx => hw x (by simp [hx])), gs_axpy_v hT _ ha _ _ (hp pr (by simp)).2 hrl hl,
      hw pr (by simp)]
    ring

theorem gs_red_zero (hT : Rep T K e) (N : ℕ) :
    ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ pr ∈ piv, pr.2.length = N ∧ (∀ a ∈ pr.2, a < tq T) ∧ gs_v T e pr.2 pr.1 = 1) →
    (piv.map Prod.fst).Nodup →
    (∀ pr ∈ piv, ∀ pr' ∈ piv, pr.1 ≠ pr'.1 → gs_v T e pr.2 pr'.1 = 0) →
    r.length = N → (∀ b ∈ r, b < tq T) → ∀ pr ∈ piv, gs_v T e (reduceRow T piv r) pr.1 = 0 := by
  intro piv
  induction piv with
  | nil => intro r _ _ _ _ _ pr h; simp at h
  | cons pr rest ih =>
    intro r hp hnd hc hr hrl pr' hpr'
    rw [gs_red_cons]
    have hl : pr.2.length = r.length := by rw [(hp pr (by simp)).1, hr]
    have ha := gs_get_lt hT.z_lt r hrl pr.1
    have hr1 : (axpy T (r[pr.1]?.getD (tz T)) pr.2 r).length = N := by
      rw [gs_axpy_len, hr, (hp pr (by simp)).1]; simp
    have hr1l := gs_axpy_lt hT _ ha _ _ (hp pr (by simp)).2.1 hrl
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hpr' with h | h
    · subst h
      rw [gs_red_v hT N pr'.1 rest _ (fun x hx => ⟨(hp x (by simp [hx])).1, (hp x (by simp [hx])).2.1⟩)
        hr1 hr1l]
      · rw [gs_axpy_v hT _ ha _ _ (hp pr' (by simp)).2.1 hrl hl, (hp pr' (by simp)).2.2]
        simp [gs_v]
      · intro x hx
        apply hc x (by simp [hx]) pr' (by simp)
        intro he
        exact hnd.1 ⟨x, hx, he⟩
    · exact ih _ (fun x hx => hp x (by simp [hx])) hnd.2
        (fun x hx y hy => hc x (by simp [hx]) y (by simp [hy])) hr1 hr1l pr' h

def gs_Ech (T : TF) (e : ℕ → K) (N : ℕ) (piv : List (ℕ × List ℕ)) : Prop :=
  (∀ pr ∈ piv, pr.2.length = N ∧ (∀ a ∈ pr.2, a < tq T) ∧ pr.1 < N ∧ gs_v T e pr.2 pr.1 = 1) ∧
  (piv.map Prod.fst).Nodup ∧
  (∀ pr ∈ piv, ∀ pr' ∈ piv, pr.1 ≠ pr'.1 → gs_v T e pr.2 pr'.1 = 0)

def gs_Inv (T : TF) (e : ℕ → K) (N : ℕ) (P : List (List ℕ)) (piv : List (ℕ × List ℕ)) : Prop :=
  gs_Ech T e N piv ∧
  ∀ w : ℕ → K, (∀ r ∈ P, gs_D T e N r w = 0) ↔ (∀ pr ∈ piv, gs_D T e N pr.2 w = 0)

theorem gs_step_pivot (hT : Rep T K e) (N : ℕ) (piv : List (ℕ × List ℕ)) (r' : List ℕ)
    (p μ : ℕ) (hE : gs_Ech T e N piv) (hr'len : r'.length = N) (hr'lt : ∀ b ∈ r', b < tq T)
    (hp : p < N) (hμlt : μ < tq T)
    (hμ : e μ * gs_v T e r' p = 1) (hz : ∀ pr ∈ piv, gs_v T e r' pr.1 = 0) :
    gs_Ech T e N (piv.map (fun pr => (pr.1, axpy T (pr.2[p]?.getD (tz T)) (scaleV T μ r') pr.2)) ++
        [(p, scaleV T μ r')]) ∧
    ∀ w : ℕ → K, ((∀ pr ∈ piv, gs_D T e N pr.2 w = 0) ∧ gs_D T e N r' w = 0 ↔
      ∀ pr ∈ piv.map (fun pr => (pr.1, axpy T (pr.2[p]?.getD (tz T)) (scaleV T μ r') pr.2)) ++
        [(p, scaleV T μ r')], gs_D T e N pr.2 w = 0) := by
  obtain ⟨hA, hB, hC⟩ := hE
  set r'' := scaleV T μ r' with hr''
  have hr''len : r''.length = N := by rw [hr'', gs_scale_len, hr'len]
  have hr''lt : ∀ b ∈ r'', b < tq T := gs_scale_lt hT μ hμlt r' hr'lt
  have hr''v : ∀ j, gs_v T e r'' j = e μ * gs_v T e r' j := fun j => gs_scale_v hT _ hμlt _ hr'lt j
  have hr''p : gs_v T e r'' p = 1 := by rw [hr''v, hμ]
  have hr''z : ∀ pr ∈ piv, gs_v T e r'' pr.1 = 0 := fun pr h => by rw [hr''v, hz pr h, mul_zero]
  have hr'p : gs_v T e r' p ≠ 0 := by
    intro h; rw [h, mul_zero] at hμ; exact zero_ne_one hμ
  have hpn : p ∉ piv.map Prod.fst := by
    simp only [List.mem_map, not_exists, not_and]
    intro pr hpr he; exact hr'p (he ▸ hz pr hpr)
  have hnew_v : ∀ pr ∈ piv, ∀ j, gs_v T e (axpy T (pr.2[p]?.getD (tz T)) r'' pr.2) j =
      gs_v T e pr.2 j - gs_v T e pr.2 p * gs_v T e r'' j := by
    intro pr hpr j
    rw [gs_axpy_v hT _ (gs_get_lt hT.z_lt _ (hA pr hpr).2.1 _) _ _ hr''lt (hA pr hpr).2.1
      (by rw [hr''len, (hA pr hpr).1])]; rfl
  have hnew_D : ∀ pr ∈ piv, ∀ w, gs_D T e N (axpy T (pr.2[p]?.getD (tz T)) r'' pr.2) w =
      gs_D T e N pr.2 w - gs_v T e pr.2 p * gs_D T e N r'' w := by
    intro pr hpr w
    rw [gs_D_axpy hT _ _ (gs_get_lt hT.z_lt _ (hA pr hpr).2.1 _) _ _ hr''lt (hA pr hpr).2.1
      (by rw [hr''len, (hA pr hpr).1])]; rfl
  have hD'' : ∀ w, gs_D T e N r'' w = e μ * gs_D T e N r' w :=
    fun w => gs_D_scale hT _ _ hμlt _ hr'lt w
  have hmu0 : e μ ≠ 0 := by
    intro h; rw [h, zero_mul] at hμ; exact zero_ne_one hμ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro pr hpr
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpr
    rcases hpr with ⟨pr0, hpr0, rfl⟩ | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := hA pr0 hpr0
      refine ⟨by rw [gs_axpy_len, h1, hr''len]; simp,
        gs_axpy_lt hT _ (gs_get_lt hT.z_lt _ h2 _) _ _ hr''lt h2, h3, ?_⟩
      simp only
      rw [hnew_v pr0 hpr0, h4, hr''z pr0 hpr0, mul_zero, sub_zero]
    · exact ⟨hr''len, hr''lt, hp, hr''p⟩
  · rw [List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil]
    rw [List.nodup_append]
    have hfst : (Prod.fst ∘ fun pr : ℕ × List ℕ =>
        (pr.1, axpy T (pr.2[p]?.getD (tz T)) r'' pr.2)) = Prod.fst := by funext x; rfl
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · rw [hfst]; exact hB
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      rw [hfst] at ha
      intro he
      apply hpn
      rw [← hb, ← he]; exact ha
  · intro pr hpr pr' hpr' hne
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpr hpr'
    rcases hpr with ⟨pr0, hpr0, rfl⟩ | rfl <;> rcases hpr' with ⟨pr1, hpr1, rfl⟩ | rfl
    · simp only at hne ⊢
      rw [hnew_v pr0 hpr0, hC pr0 hpr0 pr1 hpr1 hne, hr''z pr1 hpr1, mul_zero, sub_zero]
    · simp only
      rw [hnew_v pr0 hpr0, hr''p, mul_one, sub_self]
    · exact hr''z pr1 hpr1
    · exact absurd rfl hne
  · intro w
    constructor
    · rintro ⟨h1, h2⟩ pr hpr
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpr
      rcases hpr with ⟨pr0, hpr0, rfl⟩ | rfl
      · simp only; rw [hnew_D pr0 hpr0, h1 pr0 hpr0, hD'', h2]; ring
      · simp only; rw [hD'', h2, mul_zero]
    · intro h
      have h2'' : gs_D T e N r'' w = 0 := h (p, r'') (by simp)
      have h2 : gs_D T e N r' w = 0 := by
        rw [hD''] at h2''
        exact (mul_eq_zero.mp h2'').resolve_left hmu0
      refine ⟨fun pr hpr => ?_, h2⟩
      have := h _ (List.mem_append_left _ (List.mem_map_of_mem hpr))
      simp only at this
      rw [hnew_D pr hpr, h2''] at this
      simpa using this

theorem gs_v_zero_of_all (hT : Rep T K e) (r : List ℕ) (h : ∀ x ∈ r, x = tz T) (j : ℕ) :
    gs_v T e r j = 0 := by
  unfold gs_v
  cases hj : r[j]? with
  | none => simp [hT.z_eq]
  | some x =>
    have : x ∈ r := List.mem_of_getElem? hj
    simp [h x this, hT.z_eq]

theorem gs_step (hT : Rep T K e) (N : ℕ)
    (P : List (List ℕ)) (piv : List (ℕ × List ℕ)) (r : List ℕ) (hI : gs_Inv T e N P piv)
    (hrl : r.length = N) (hrlt : ∀ a ∈ r, a < tq T) :
    gs_Inv T e N (P ++ [r]) (gaussStep T piv r) := by
  obtain ⟨hE, hK⟩ := hI
  have hE0 := hE
  obtain ⟨hA, hB, hC⟩ := hE0
  have hr'len := gs_red_len (T := T) N piv r (fun pr h => (hA pr h).1) hrl
  have hr'z := gs_red_zero hT N piv r (fun pr h => ⟨(hA pr h).1, (hA pr h).2.1, (hA pr h).2.2.2⟩)
    hB hC hrl hrlt
  have hr'D := fun w hw => gs_red_D hT N w piv r (fun pr h => ⟨(hA pr h).1, (hA pr h).2.1⟩) hrl
    hrlt hw
  have hr'lt := gs_red_lt hT piv r (fun pr h => (hA pr h).2.1) hrlt
  have hKP : ∀ w, (∀ x ∈ P ++ [r], gs_D T e N x w = 0) ↔
      (∀ pr ∈ piv, gs_D T e N pr.2 w = 0) ∧ gs_D T e N (reduceRow T piv r) w = 0 := by
    intro w
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro h
      have h1 : ∀ pr ∈ piv, gs_D T e N pr.2 w = 0 := (hK w).mp (fun x hx => h x (Or.inl hx))
      exact ⟨h1, by rw [hr'D w h1]; exact h r (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ x hx
      rcases hx with hx | rfl
      · exact (hK w).mpr h1 x hx
      · rw [← hr'D w h1]; exact h2
  simp only [gaussStep]
  split_ifs with hp
  · set r' := reduceRow T piv r with hr'
    set p := r'.findIdx (fun a => decide (a ≠ tz T)) with hpdef
    have hget : r'[p]?.getD (tz T) = r'[p] := by rw [List.getElem?_eq_getElem hp]; rfl
    have hne : r'[p] ≠ tz T := by
      have := List.findIdx_getElem (p := fun a => decide (a ≠ tz T)) (xs := r') (w := hp)
      exact of_decide_eq_true this
    have hlt : r'[p] < tq T := hr'lt _ (List.getElem_mem hp)
    have hv : gs_v T e r' p ≠ 0 := by
      unfold gs_v; rw [hget]
      intro h0
      exact hne (hT.inj _ _ hlt hT.z_lt (h0.trans hT.z_eq.symm))
    have hglt : r'[p]?.getD (tz T) < tq T := gs_get_lt hT.z_lt r' hr'lt p
    have hμ : e (finv T (r'[p]?.getD (tz T))) * gs_v T e r' p = 1 := by
      rw [hT.inv_eq _ hglt]; exact inv_mul_cancel₀ hv
    obtain ⟨hE', hiff⟩ := gs_step_pivot hT N piv r' p (finv T (r'[p]?.getD (tz T))) hE hr'len
      hr'lt (by omega) (hT.inv_lt _ hglt) hμ hr'z
    exact ⟨hE', fun w => (hKP w).trans (hiff w)⟩
  · refine ⟨hE, fun w => (hKP w).trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩⟩
    have hall : ∀ x ∈ reduceRow T piv r, x = tz T := by
      have heq := Nat.le_antisymm List.findIdx_le_length (Nat.not_lt.mp hp)
      have := List.findIdx_eq_length.mp heq
      intro x hx; simpa using this x hx
    simp [gs_D, gs_v_zero_of_all hT _ hall]

theorem gs_gauss_inv (hT : Rep T K e) (N : ℕ) :
    ∀ (M P : List (List ℕ)) (piv : List (ℕ × List ℕ)), gs_Inv T e N P piv →
    (∀ r ∈ M, r.length = N ∧ ∀ a ∈ r, a < tq T) →
    gs_Inv T e N (P ++ M) (M.foldl (gaussStep T) piv) := by
  intro M
  induction M with
  | nil => intro P piv h _; simpa using h
  | cons r M ih =>
    intro P piv h hM
    rw [List.foldl_cons]
    have := ih (P ++ [r]) _ (gs_step hT N P piv r h (hM r (by simp)).1 (hM r (by simp)).2)
      (fun x hx => hM x (by simp [hx]))
    simpa using this

theorem gs_inv_nil (T : TF) (e : ℕ → K) (N : ℕ) : gs_Inv T e N [] [] := by
  refine ⟨⟨by simp, by simp, by simp⟩, fun w => by simp⟩

theorem gs_step_len (T : TF) (piv : List (ℕ × List ℕ)) (r : List ℕ) :
    (gaussStep T piv r).length ≤ piv.length + 1 := by
  unfold gaussStep
  dsimp only
  split_ifs <;> simp

theorem gs_gauss_len (T : TF) : ∀ (M : List (List ℕ)) (piv : List (ℕ × List ℕ)),
    (M.foldl (gaussStep T) piv).length ≤ piv.length + M.length := by
  intro M
  induction M with
  | nil => intro piv; simp
  | cons r M ih =>
    intro piv
    rw [List.foldl_cons]
    have h1 := ih (gaussStep T piv r)
    have h2 := gs_step_len T piv r
    simp only [List.length_cons]
    omega

theorem gs_head_lt (piv : List (ℕ × List ℕ)) (f : ℕ × List ℕ → Bool)
    (hA : ∀ pr ∈ piv, ∀ a ∈ pr.2, a < tq T) :
    ∀ a ∈ ((piv.filter f).head?.getD (0, [])).2, a < tq T := by
  cases hf : piv.filter f with
  | nil => simp
  | cons x t =>
    have hx : x ∈ piv.filter f := by rw [hf]; simp
    simp only [List.mem_filter] at hx
    simpa using hA x hx.1

end GS

theorem gauss_kernel {K : Type} [Field K] {T : TF} {e : ℕ → K} (hT : Rep T K e) (N : ℕ)
    (M : List (List ℕ)) (hM : ∀ r ∈ M, r.length = N ∧ ∀ a ∈ r, a < tq T) (hlt : M.length < N) :
    (kernelVec T N (gauss T M)).length = N ∧ (∀ a ∈ kernelVec T N (gauss T M), a < tq T) ∧
    (∃ a ∈ kernelVec T N (gauss T M), e a ≠ 0) ∧
    ∀ r ∈ M, (((r.zip (kernelVec T N (gauss T M))).map (fun p => e p.1 * e p.2)).sum) = 0 := by
  have hI : gs_Inv T e N M (gauss T M) := by
    have := gs_gauss_inv hT N M [] [] (gs_inv_nil T e N) hM
    simpa [gauss] using this
  have hlen : (gauss T M).length ≤ M.length := by
    have := gs_gauss_len T M []
    simpa [gauss] using this
  set piv := gauss T M with hpiv
  obtain ⟨⟨hA, hB, hC⟩, hK⟩ := hI
  have hU : ∀ pr ∈ piv, ∀ pr' ∈ piv, pr.1 = pr'.1 → pr = pr' :=
    fun pr h pr' h' he => List.inj_on_of_nodup_map hB h h' he

  have hfree : ∃ j ∈ List.range N, (piv.filter (fun pr => decide (pr.1 = j))).isEmpty = true := by
    by_contra hcon
    have hsub : List.range N ⊆ piv.map Prod.fst := by
      intro j hj
      have h1 : ¬ (piv.filter (fun pr => decide (pr.1 = j))).isEmpty = true :=
        fun h => hcon ⟨j, hj, h⟩
      rw [Bool.not_eq_true, List.isEmpty_eq_false_iff_exists_mem] at h1
      obtain ⟨pr, hpr⟩ := h1
      simp only [List.mem_filter, decide_eq_true_eq] at hpr
      exact List.mem_map.mpr ⟨pr, hpr.1, hpr.2⟩
    have h1 := List.Nodup.length_le_of_subset List.nodup_range hsub
    simp only [List.length_range, List.length_map] at h1
    omega
  set cc := (List.range N).findIdx (fun j => (piv.filter (fun pr => decide (pr.1 = j))).isEmpty)
    with hcdef
  have hcN : cc < N := by
    have := List.findIdx_lt_length_of_exists hfree
    simpa using this
  have hcfree : (piv.filter (fun pr => decide (pr.1 = cc))).isEmpty = true := by
    have := List.findIdx_getElem
      (p := fun j => (piv.filter (fun pr => decide (pr.1 = j))).isEmpty) (xs := List.range N)
      (w := by simpa using hcN)
    simpa [List.getElem_range] using this
  have hcS : ∀ pr ∈ piv, pr.1 ≠ cc := by
    intro pr hpr he
    rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hcfree
    exact hcfree pr hpr (by simp [he])
  have hkv : kernelVec T N piv = (List.range N).map (fun j =>
      if j = cc then to1 T
      else fneg T (((piv.filter (fun pr => decide (pr.1 = j))).head?.getD (0, [])).2[cc]?.getD
        (tz T))) := by
    rfl
  set kv := kernelVec T N piv with hkvdef
  have hkvlen : kv.length = N := by rw [hkv]; simp
  have hkvj : ∀ j < N, kv[j]? = some (if j = cc then to1 T
      else fneg T (((piv.filter (fun pr => decide (pr.1 = j))).head?.getD (0, [])).2[cc]?.getD
        (tz T))) := by
    intro j hj; rw [hkv, List.getElem?_map, List.getElem?_range hj]; rfl
  have hvc : gs_v T e kv cc = 1 := by
    unfold gs_v; rw [hkvj cc hcN]; simp [hT.o_eq]
  have hvpiv : ∀ pr ∈ piv, gs_v T e kv pr.1 = -gs_v T e pr.2 cc := by
    intro pr hpr
    unfold gs_v
    rw [hkvj pr.1 (hA pr hpr).2.2.1, if_neg (hcS pr hpr)]
    have hh : (piv.filter (fun pr' => decide (pr'.1 = pr.1))).head? = some pr := by
      cases hf : piv.filter (fun pr' => decide (pr'.1 = pr.1)) with
      | nil =>
        rw [List.filter_eq_nil_iff] at hf
        exact absurd (by simp) (hf pr hpr)
      | cons x t =>
        have hx : x ∈ piv.filter (fun pr' => decide (pr'.1 = pr.1)) := by rw [hf]; simp
        simp only [List.mem_filter, decide_eq_true_eq] at hx
        simp [hU x hx.1 pr hpr hx.2]
    simp only [hh, Option.getD_some]
    exact hT.neg_eq _ (gs_get_lt hT.z_lt _ (hA pr hpr).2.1 _)
  have hvoth : ∀ j < N, j ≠ cc → (∀ pr ∈ piv, pr.1 ≠ j) → gs_v T e kv j = 0 := by
    intro j hj hjc hjp
    unfold gs_v
    rw [hkvj j hj, if_neg hjc]
    have hf : piv.filter (fun pr' => decide (pr'.1 = j)) = [] := by
      rw [List.filter_eq_nil_iff]; intro pr hpr; simpa using hjp pr hpr
    rw [hf]
    simp [hT.neg_eq _ hT.z_lt, hT.z_eq]
  have hpivker : ∀ pr ∈ piv, gs_D T e N pr.2 (gs_v T e kv) = 0 := by
    intro pr hpr
    unfold gs_D
    have hterm : ∀ j ∈ Finset.range N, gs_v T e pr.2 j * gs_v T e kv j =
        (if j = cc then gs_v T e pr.2 cc else 0) + (if j = pr.1 then -gs_v T e pr.2 cc else 0) := by
      intro j hj
      have hjN := Finset.mem_range.mp hj
      by_cases hjc : j = cc
      · subst hjc
        rw [if_pos rfl, if_neg (Ne.symm (hcS pr hpr)), hvc]; ring
      · rw [if_neg hjc]
        by_cases hjp : j = pr.1
        · subst hjp
          rw [if_pos rfl, hvpiv pr hpr, (hA pr hpr).2.2.2]; ring
        · rw [if_neg hjp]
          by_cases hex' : ∃ pr' ∈ piv, pr'.1 = j
          · obtain ⟨pr', hpr', rfl⟩ := hex'
            rw [hC pr hpr pr' hpr' (Ne.symm hjp)]; ring
          · push Not at hex'
            rw [hvoth j hjN hjc hex']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr hcN), if_pos (Finset.mem_range.mpr (hA pr hpr).2.2.1)]
    ring
  refine ⟨hkvlen, ?_, ?_, ?_⟩
  · intro a ha
    rw [hkv, List.mem_map] at ha
    obtain ⟨j, _, rfl⟩ := ha
    split_ifs
    · exact hT.o_lt
    · exact hT.neg_lt _ (gs_get_lt hT.z_lt _ (gs_head_lt piv _ (fun pr h => (hA pr h).2.1)) _)
  · refine ⟨to1 T, ?_, ?_⟩
    · have := hkvj cc hcN
      rw [if_pos rfl] at this
      exact List.mem_of_getElem? this
    · rw [hT.o_eq]; exact one_ne_zero
  · intro r hr
    rw [gs_dotZ N r kv (hM r hr).1 hkvlen]
    exact (hK (gs_v T e kv)).mpr hpivker r hr

end RSC
end

section
namespace RSC

open RSListDecoding

theorem in_expF_none (d : ℕ) (u : List ℕ) : expF d u none = u[0]?.getD 0 := by
  simp [expF]

theorem in_expF_some (d : ℕ) (u : List ℕ) (j : Fin (d + 1)) :
    expF d u (some j) = u[j.val + 1]?.getD 0 := by
  simp [expF]

theorem in_expF_inj {d : ℕ} {u u' : List ℕ} (hu : u.length = d + 2) (hu' : u'.length = d + 2)
    (h : expF d u = expF d u') : u = u' := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have key : u[i]?.getD 0 = u'[i]?.getD 0 := by
    cases i with
    | zero => have := congrArg (fun f => f none) h; simpa [in_expF_none] using this
    | succ j =>
      have := congrArg (fun f => f (some ⟨j, by omega⟩)) h
      simpa [in_expF_some] using this
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at key
  simpa using key

section
variable {K : Type} [Field K]

theorem in_termsPoly_cons (e : ℕ → K) (d : ℕ) (t : List ℕ × ℕ) (G : List (List ℕ × ℕ)) :
    termsPoly e d (t :: G) = MvPolynomial.monomial (expF d t.1) (e t.2) + termsPoly e d G := by
  simp [termsPoly]

theorem in_termsPoly_nil (e : ℕ → K) (d : ℕ) : termsPoly e d [] = 0 := by
  simp [termsPoly]

theorem in_coeff_termsPoly_zero (e : ℕ → K) (d : ℕ) (s : Option (Fin (d + 1)) →₀ ℕ)
    (G : List (List ℕ × ℕ)) (h : ∀ t ∈ G, expF d t.1 ≠ s) :
    MvPolynomial.coeff s (termsPoly e d G) = 0 := by
  induction G with
  | nil => simp [in_termsPoly_nil]
  | cons t G ih =>
    rw [in_termsPoly_cons, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      if_neg (h t (by simp)), ih (fun x hx => h x (by simp [hx])), zero_add]

theorem in_coeff_termsPoly_zip (e : ℕ → K) (d : ℕ) : ∀ (ms : List (List ℕ)) (w : List ℕ),
    ms.Nodup → (∀ u ∈ ms, u.length = d + 2) → ms.length = w.length →
    ∀ (i : ℕ) (hi : i < ms.length) (hi' : i < w.length),
      MvPolynomial.coeff (expF d ms[i]) (termsPoly e d (ms.zip w)) = e w[i]
  | [], _, _, _, _, i, hi, _ => by simp at hi
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | u :: ms, c :: w, hnd, hlen, hl, i, hi, hi' => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.zip_cons_cons, in_termsPoly_cons, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, if_true]
      rw [in_coeff_termsPoly_zero]
      · simp
      · intro t ht heq
        have ht1 : t.1 ∈ ms := (List.of_mem_zip ht).1
        have := in_expF_inj (hlen _ (by simp [ht1])) (hlen u (by simp)) heq
        exact hnd'.1 (this ▸ ht1)
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hj : j < ms.length := by simpa using hi
      have hne : expF d u ≠ expF d ms[j] := by
        intro heq
        have := in_expF_inj (hlen u (by simp)) (hlen _ (by simp)) heq
        exact hnd'.1 (this ▸ List.getElem_mem _)
      rw [if_neg hne, zero_add]
      exact in_coeff_termsPoly_zip e d ms w hnd'.2 (fun v hv => hlen v (by simp [hv]))
        (by simpa using hl) j (by simpa using hi) (by simpa using hi')

theorem in_termsPoly_mem (e : ℕ → K) {d m A K' B W C : ℕ} (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, expF d t.1 ∈ globalEligibleExponents d m A K' B W C) :
    termsPoly e d G ∈ interpSpace K d m A K' B W C := by
  induction G with
  | nil => rw [in_termsPoly_nil]; exact Submodule.zero_mem _
  | cons t G ih =>
    rw [in_termsPoly_cons]
    refine Submodule.add_mem _ ?_ (ih (fun x hx => hG x (by simp [hx])))
    unfold interpSpace
    rw [MvPolynomial.mem_restrictSupport_iff]
    intro s hs
    have := MvPolynomial.support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    exact hG t (by simp)

theorem in_dot {T : TF} {e : ℕ → K} (hT : Rep T K e) (pad : List Unit) (d m W : ℕ) (hd : 0 < d)
    (a y : ℕ) (ha : a < tq T) (hy : y < tq T) (l : List ℕ) (hl : l ∈ keysOf pad d m W)
    (h1 : m + d + 2 ≤ pad.length) (h4 : npow pad (d + 1) m ≤ pad.length)
    (h5 : npow pad (W + 2 * m + 1) (d + 2) ≤ pad.length) :
    ∀ (ms : List (List ℕ)) (w : List ℕ), ms.length = w.length →
    (∀ u ∈ ms, u.length = d + 2 ∧ u[0]?.getD 0 ≤ pad.length ∧ u[1]?.getD 0 ≤ pad.length) →
    (((ms.map (fun u => entry pad T d m a y l u)).zip w).map (fun p => e p.1 * e p.2)).sum =
      MvPolynomial.coeff (keyFinsupp d l)
        (contactTranslate (d := d) (e a) (e y) (termsPoly e d (ms.zip w)))
  | [], w, _, _ => by simp [in_termsPoly_nil]
  | _ :: _, [], h, _ => by simp at h
  | u :: ms, c :: w, hlen, hu => by
    have hu0 := hu u (by simp)
    rw [List.zip_cons_cons, in_termsPoly_cons, map_add, MvPolynomial.coeff_add,
      List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
      in_dot hT pad d m W hd a y ha hy l hl h1 h4 h5 ms w (by simpa using hlen)
        (fun v hv => hu v (by simp [hv])),
      (entry_spec hT pad d m W hd a y ha hy l u hl hu0.1 h1 hu0.2.1 hu0.2.2 h4 h5).2]
    congr 1
    have hmon : MvPolynomial.monomial (expF d u) (e c) =
        (e c) • MvPolynomial.monomial (expF d u) (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]

end

theorem in_mem_zip_ofFn {n : ℕ} (al yl : Fin n → ℕ) {a b : ℕ}
    (h : (a, b) ∈ (List.ofFn al).zip (List.ofFn yl)) : ∃ i : Fin n, a = al i ∧ b = yl i := by
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h
  have hk' : k < n := by simpa using hk
  refine ⟨⟨k, hk'⟩, ?_, ?_⟩
  · have := congrArg Prod.fst hkeq
    simp at this
    exact this.symm
  · have := congrArg Prod.snd hkeq
    simp at this
    exact this.symm

theorem in_mem_zip_ofFn' {n : ℕ} (al yl : Fin n → ℕ) (i : Fin n) :
    (al i, yl i) ∈ (List.ofFn al).zip (List.ofFn yl) := by
  rw [List.mem_iff_getElem]
  refine ⟨i.val, by simp, ?_⟩
  simp

theorem in_length_flatMap_const {β γ : Type} (l : List β) (f : β → List γ) (C : ℕ)
    (h : ∀ x ∈ l, (f x).length = C) : (l.flatMap f).length = l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx])), Nat.succ_mul]; omega

theorem interpQ_spec {K : Type} [Field K] {T : TF} {e : ℕ → K} (hT : Rep T K e) {n : ℕ}
    (al yl : Fin n → ℕ) (hal : ∀ i, al i < tq T) (hyl : ∀ i, yl i < tq T) (k A : ℕ)
    (pad : List Unit) (τ : ℕ × ℕ × ℕ) (hg : good pad (tq T) k n A τ = true) :
    (∀ t ∈ interpQ pad T k A (List.ofFn al) (List.ofFn yl) τ,
      t.1.length = τ.1 + 2 ∧ t.2 < tq T ∧ t.1[0]?.getD 0 < mOf τ.1 * A ∧
      ∀ i : ℕ, t.1[i + 1]?.getD 0 ≤ Bof τ.1 k A) ∧
    termsPoly e τ.1 (interpQ pad T k A (List.ofFn al) (List.ofFn yl) τ) ≠ 0 ∧
    termsPoly e τ.1 (interpQ pad T k A (List.ofFn al) (List.ofFn yl) τ) ∈
      interpSpace K τ.1 (mOf τ.1) A k (Bof τ.1 k A) τ.2.1 τ.2.2 ∧
    ∀ i, SatisfiesLocalConstraints (mOf τ.1) (e (al i)) (e (yl i))
      (termsPoly e τ.1 (interpQ pad T k A (List.ofFn al) (List.ofFn yl) τ)) := by
  obtain ⟨d, W, C⟩ := τ
  simp only [good, fits, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨hd2, hk2⟩, ⟨⟨⟨⟨⟨hf1, hf2⟩, hf3⟩, hf4⟩, hf5⟩, hf6⟩⟩, hBk⟩, hmq⟩, hcount⟩ := hg
  dsimp only at hd2 hf1 hf2 hf3 hf4 hf5 hf6 hBk hmq hcount ⊢
  have hd : 0 < d := by omega
  obtain ⟨hnd, hms, helig, hcov, hcard⟩ := mons_spec pad d k A W C (by omega) (by omega) hf2
  set m := mOf d with hm
  set B := Bof d k A with hB
  set ms := mons pad d k A W C with hmsdef
  set ks := keysOf pad d m W with hksdef

  have hmsne : 0 < ms.length := by omega
  obtain ⟨u0, hu0⟩ := List.exists_mem_of_length_pos hmsne
  have hmA : 0 < m * A := by have := (hms u0 hu0).2.1; omega
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · rw [h] at hmA; simp at hmA
    · exact h
  have hmle : m ≤ m * A := Nat.le_mul_of_pos_right _ hA1
  have h1 : m + d + 2 ≤ pad.length := by omega
  have hpre : ∀ u ∈ ms, u.length = d + 2 ∧ u[0]?.getD 0 ≤ pad.length ∧
      u[1]?.getD 0 ≤ pad.length := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hms u hu
    exact ⟨h1, by omega, by have := h3 0; simp only [zero_add] at this; omega⟩
  set rs := rows pad T d m (List.ofFn al) (List.ofFn yl) ks ms with hrsdef
  have hrow : ∀ r ∈ rs, ∃ i : Fin n, ∃ l ∈ ks,
      r = ms.map (fun u => entry pad T d m (al i) (yl i) l u) := by
    intro r hr
    simp only [hrsdef, rows, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨⟨a, b⟩, hab, l, hl, rfl⟩ := hr
    obtain ⟨i, rfl, rfl⟩ := in_mem_zip_ofFn al yl hab
    exact ⟨i, l, hl, rfl⟩
  have hMrow : ∀ r ∈ rs, r.length = ms.length ∧ ∀ a ∈ r, a < tq T := by
    intro r hr
    obtain ⟨i, l, hl, rfl⟩ := hrow r hr
    refine ⟨by simp, ?_⟩
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact (entry_spec hT pad d m W hd (al i) (yl i) (hal i) (hyl i) l u hl (hpre u hu).1 h1
      (hpre u hu).2.1 (hpre u hu).2.2 hf4 hf1).1
  have hrslen : rs.length = n * ks.length := by
    simp only [hrsdef, rows]
    rw [in_length_flatMap_const _ _ ks.length (fun x _ => by simp)]
    simp
  obtain ⟨hw1, hw2, hw3, hw4⟩ := gauss_kernel hT ms.length rs hMrow (by omega)
  have hint : interpQ pad T k A (List.ofFn al) (List.ofFn yl) (d, W, C) =
      ms.zip (kernelVec T ms.length (gauss T rs)) := rfl
  rw [hint]
  generalize kernelVec T ms.length (gauss T rs) = w at hw1 hw2 hw3 hw4
  have hQsp : termsPoly e d (ms.zip w) ∈ interpSpace K d m A k B W C := by
    apply in_termsPoly_mem
    intro t ht
    exact helig t.1 (List.of_mem_zip ht).1
  refine ⟨?_, ?_, hQsp, ?_⟩
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hms t.1 (List.of_mem_zip ht).1
    exact ⟨h1, hw2 _ (List.of_mem_zip ht).2, h2, h3⟩
  · obtain ⟨a, ha, ha0⟩ := hw3
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    intro h0
    have := in_coeff_termsPoly_zip e d ms w hnd (fun u hu => (hms u hu).1) hw1.symm i
      (by omega) hi
    rw [h0, MvPolynomial.coeff_zero] at this
    exact ha0 this.symm
  · intro i
    rw [constraints_iff_keys pad hd (by omega) hf1 hQsp]
    intro l hl
    have hr : ms.map (fun u => entry pad T d m (al i) (yl i) l u) ∈ rs := by
      simp only [hrsdef, rows, List.mem_flatMap, List.mem_map]
      exact ⟨_, in_mem_zip_ofFn' al yl i, l, hl, rfl⟩
    have := hw4 _ hr
    rwa [in_dot hT pad d m W hd (al i) (yl i) (hal i) (hyl i) l hl h1 hf4 hf1 ms w hw1.symm
      hpre] at this

end RSC
end

section
namespace RSC

open Polynomial RSListDecoding

theorem va_mem_interpSpace_iff {K : Type} [Field K] {d m A k B W C : ℕ} {Q : DPoly K d} :
    Q ∈ interpSpace K d m A k B W C ↔ ∀ u ∈ Q.support, GlobalEligibleExponent d m A k B W C u := by
  rw [interpSpace, MvPolynomial.mem_restrictSupport_iff]
  simp only [Set.subset_def, Finset.mem_coe, mem_globalEligibleExponents]

theorem va_dspec_comp {K : Type} [Field K] {d : ℕ} (Q : DPoly K d) (P : K[X]) (alpha : K) :
    (dspec Q P).comp (Polynomial.C alpha + Polynomial.X) =
      MvPolynomial.eval₂Hom Polynomial.C
        (fun v : JetVariable d =>
          match v with
          | none => Polynomial.C alpha + Polynomial.X
          | some j =>
              (hasseDerivative (j : ℕ) P).comp
                (Polynomial.C alpha + Polynomial.X)) Q := by
  rw [dspec]
  change Polynomial.compRingHom (Polynomial.C alpha + Polynomial.X)
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun v : Option (Fin (d + 1)) =>
          match v with
          | none => Polynomial.X
          | some j => Polynomial.hasseDeriv (j : ℕ) P) Q) = _
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr
  · ext r
    simp
  · funext v
    rcases v with (_ | j) <;> simp [Polynomial.coe_compRingHom_apply, hasseDerivative]
  · rfl

theorem va_pow_dvd {K : Type} [Field K] {d m : ℕ} (Q : DPoly K d) (P : K[X]) (alpha y : K)
    (hy : P.eval alpha = y) (hQ : SatisfiesLocalConstraints m alpha y Q) :
    (Polynomial.X - Polynomial.C alpha) ^ m ∣ dspec Q P := by
  apply pow_X_sub_C_dvd_of_X_pow_dvd_comp_C_add_X
  rw [va_dspec_comp]
  exact X_pow_dvd_shiftedDifferentialSpecialization_of_contact Q P alpha y hy hQ

theorem va_natDegree_var_le {K : Type} [Field K] {r D : ℕ} (P : K[X]) (hP : P.natDegree ≤ D)
    (v : Option (Fin (r + 1))) :
    (match v with
      | none => Polynomial.X
      | some j => Polynomial.hasseDeriv (j : ℕ) P).natDegree ≤ jetWeight (r := r) D v := by
  cases v with
  | none => exact Polynomial.natDegree_X_le
  | some j =>
      exact (Polynomial.natDegree_hasseDeriv_le P j.val).trans
        (Nat.sub_le_sub_right hP j.val)

theorem va_natDegree_dspec_le {K : Type} [Field K] {r D : ℕ} (Q : DPoly K r) (P : K[X])
    (hP : P.natDegree ≤ D) :
    (dspec Q P).natDegree ≤ Q.weightedTotalDegree (jetWeight (r := r) D) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Q]
  simp only [dspec, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le u.support
    (fun v => (match v with
      | none => Polynomial.X
      | some j => Polynomial.hasseDeriv (j : ℕ) P) ^ u v)).trans ?_
  calc
    ∑ v ∈ u.support,
        ((match v with
          | none => Polynomial.X
          | some j => Polynomial.hasseDeriv (j : ℕ) P) ^ u v).natDegree
        ≤ ∑ v ∈ u.support, u v * jetWeight (r := r) D v := by
          apply Finset.sum_le_sum
          intro v _
          exact Polynomial.natDegree_pow_le.trans
            (Nat.mul_le_mul_left (u v) (va_natDegree_var_le P hP v))
    _ = Finsupp.weight (jetWeight (r := r) D) u := by
          rw [Finsupp.weight_apply]
          simp only [Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
    _ ≤ Q.weightedTotalDegree (jetWeight (r := r) D) :=
          MvPolynomial.le_weightedTotalDegree _ hu

theorem interpSpace_degrees {K : Type} [Field K] {d m A k B W C : ℕ} (hmA : 0 < m * A)
    {Q : DPoly K d} (hQ : Q ∈ interpSpace K d m A k B W C) :
    (∀ j : Fin (d + 1), Q.degreeOf (some j) ≤ B) ∧
    Q.weightedTotalDegree (jetWeight (r := d) (k - 1)) < m * A := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [MvPolynomial.degreeOf_le_iff]
    intro u hu
    exact (jetExponent_le_totalJetDegree u j).trans ((va_mem_interpSpace_iff.mp hQ u hu).2.1)
  · rw [MvPolynomial.weightedTotalDegree, Finset.sup_lt_iff hmA]
    intro u hu
    exact (weight_jetWeight_le_x_add_totalJetDegree u).trans_lt
      ((va_mem_interpSpace_iff.mp hQ u hu).2.2.1)

theorem vanish {K : Type} [Field K] {n d m A k B W C : ℕ} (hk : 0 < k) (hmA : 0 < m * A)
    (α y : Fin n → K) (hα : Function.Injective α) {Q : DPoly K d}
    (hQ : Q ∈ interpSpace K d m A k B W C)
    (hc : ∀ i, SatisfiesLocalConstraints m (α i) (y i) Q)
    (f : K[X]) (hf : f.degree < k) (hag : A ≤ agreeK α y f) : dspec Q f = 0 := by
  classical
  have hfd : f.natDegree ≤ k - 1 := by
    by_cases h0 : f = 0
    · simp [h0]
    · have := (Polynomial.degree_lt_iff_coeff_zero f k).mp hf
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      exact this N (by exact_mod_cast (show k ≤ N by omega))
  let S : Finset (Fin n) := Finset.univ.filter fun i => f.eval (α i) = y i
  apply eq_zero_of_natDegree_lt_agreement_mul_of_pow_X_sub_C_dvd α hα S
  · simpa [agreeK, S] using hag
  · intro i hi
    exact va_pow_dvd Q f (α i) (y i) (Finset.mem_filter.mp hi).2 (hc i)
  · exact (va_natDegree_dspec_le Q f hfd).trans_lt (interpSpace_degrees hmA hQ).2

end RSC
end

section
namespace RSC
open Polynomial

theorem ex_exists_noroot (F : Type) [Field F] [Fintype F] :
    ∃ s t : F, ∀ z : F, z * z ≠ s * z + t := by
  by_contra h
  push Not at h
  let f : F × F → F × F := fun p => (p.1 + p.2, -(p.1 * p.2))
  have hs : Function.Surjective f := by
    rintro ⟨s, t⟩
    obtain ⟨z, hz⟩ := h s t
    refine ⟨(z, s - z), ?_⟩
    simp only [f, Prod.mk.injEq]
    constructor
    · ring
    · linear_combination hz
  have hi := Finite.injective_iff_surjective.mpr hs
  have h01 : f (0, 1) = f (1, 0) := by simp [f]
  have := hi h01
  simp at this

noncomputable def exG {F : Type} [Field F] (s t : F) : F[X] := X ^ 2 - C s * X - C t

theorem ex_G_eq {F : Type} [Field F] (s t : F) :
    exG s t = C 1 * X ^ 2 + C (-s) * X + C (-t) := by
  simp only [exG, C_1, one_mul, C_neg]; ring

theorem ex_G_monic {F : Type} [Field F] (s t : F) : (exG s t).Monic := by
  rw [Monic, ex_G_eq]
  exact leadingCoeff_quadratic one_ne_zero

theorem ex_G_natDegree {F : Type} [Field F] (s t : F) : (exG s t).natDegree = 2 := by
  rw [ex_G_eq]
  exact natDegree_quadratic one_ne_zero

theorem ex_G_eval {F : Type} [Field F] (s t z : F) : (exG s t).eval z = z * z - s * z - t := by
  simp [exG]; ring

theorem ex_G_irred {F : Type} [Field F] (s t : F) (h : ∀ z : F, z * z ≠ s * z + t) :
    Irreducible (exG s t) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [ex_G_natDegree]; simp
  · intro x hx
    rw [IsRoot, ex_G_eval] at hx
    exact h x (by linear_combination hx)

theorem ex_root_sq {F : Type} [Field F] (s t : F) :
    (AdjoinRoot.root (exG s t)) * (AdjoinRoot.root (exG s t)) =
      AdjoinRoot.of (exG s t) s * AdjoinRoot.root (exG s t) + AdjoinRoot.of (exG s t) t := by
  have h : AdjoinRoot.mk (exG s t) (X ^ 2 - C s * X - C t) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  linear_combination h

theorem ex_pair_inj {F : Type} [Field F] (s t : F) (h : ∀ z : F, z * z ≠ s * z + t)
    (a b c d : F)
    (hab : AdjoinRoot.of (exG s t) a + AdjoinRoot.of (exG s t) b * AdjoinRoot.root (exG s t) =
      AdjoinRoot.of (exG s t) c + AdjoinRoot.of (exG s t) d * AdjoinRoot.root (exG s t)) :
    a = c ∧ b = d := by
  have : Fact (Irreducible (exG s t)) := ⟨ex_G_irred s t h⟩
  have hsq := ex_root_sq s t
  set ι := AdjoinRoot.of (exG s t)
  set θ := AdjoinRoot.root (exG s t)
  have hinj : Function.Injective ι := (AdjoinRoot.of (exG s t)).injective
  by_cases hbd : b = d
  · subst hbd
    refine ⟨hinj ?_, rfl⟩
    linear_combination hab
  · exfalso
    have hne : ι (b - d) ≠ 0 := by
      rw [_root_.map_ne_zero]; exact sub_ne_zero.mpr hbd
    have hθ : θ = ι ((c - a) / (b - d)) := by
      rw [map_div₀]
      field_simp
      simp only [map_sub]
      linear_combination hab
    rw [hθ] at hsq
    apply h ((c - a) / (b - d))
    apply hinj
    simp only [map_mul, map_add] at hsq ⊢
    exact hsq

theorem ex_pair_surj {F : Type} [Field F] (s t : F) (x : AdjoinRoot (exG s t)) :
    ∃ a b : F, x = AdjoinRoot.of (exG s t) a + AdjoinRoot.of (exG s t) b * AdjoinRoot.root (exG s t) := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    have hm := ex_G_monic s t
    have hne1 : exG s t ≠ 1 := by
      intro h1; have := ex_G_natDegree s t; rw [h1, natDegree_one] at this; omega
    have hdeg : (p %ₘ exG s t).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt p hm hne1
      rw [ex_G_natDegree] at this; omega
    refine ⟨(p %ₘ exG s t).coeff 0, (p %ₘ exG s t).coeff 1, ?_⟩
    have h1 : AdjoinRoot.mk (exG s t) p = AdjoinRoot.mk (exG s t) (p %ₘ exG s t) := by
      conv_lhs => rw [← modByMonic_add_div p (exG s t)]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [h1, eq_X_add_C_of_natDegree_le_one hdeg]
    simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    ring

end RSC
end

section
namespace RSC
theorem ex_rng (pad : List Unit) (s : ℕ) (h : s ≤ pad.length) : rng pad s = List.range s := by
  unfold rng
  suffices ∀ n, (List.range n).filter (fun i => decide (i < s)) = List.range (min n s) by
    rw [this, Nat.min_eq_right h]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hn : n < s
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), List.range_succ]; simp [hn]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; simp [hn]

theorem ex_fm_len (N M : ℕ) (g : ℕ → ℕ → ℕ) :
    ((List.range N).flatMap (fun x => (List.range M).map (g x))).length = N * M := by
  induction N with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [Nat.succ_mul]

theorem ex_fm_get (N M : ℕ) (g : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < N) (hb : b < M) :
    ((List.range N).flatMap (fun x => (List.range M).map (g x)))[a * M + b]? = some (g a b) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases han : a < n
    · rw [List.getElem?_append_left (by rw [ex_fm_len]; nlinarith)]; exact ih han
    · have han' : a = n := by omega
      subst han'
      rw [List.getElem?_append_right (by rw [ex_fm_len]; omega), ex_fm_len]
      simp [hb]

theorem ex_sw_sw (T : TF) (b : ℕ) : eSw T (eSw T b) = b := by
  unfold eSw; split_ifs <;> omega

theorem ex_sw_lt (T : TF) (b : ℕ) (hz : tz T < tq T) (hb : b < tq T) : eSw T b < tq T := by
  unfold eSw; split_ifs <;> omega

theorem ex_sw_zero (T : TF) : eSw T 0 = tz T := by simp [eSw]

noncomputable def exD {F K : Type} [Field F] [Field K] (T : TF) (e : ℕ → F) (ι : F →+* K) (θ : K)
    (x : ℕ) : K :=
  if x < tq T * tq T then ι (e (x % tq T)) + ι (e (eSw T (x / tq T))) * θ else 0

section Gen

variable {F K : Type} [Field F] [Field K] {T : TF} {e : ℕ → F} (hT : Rep T F e)
  (ι : F →+* K) (θ : K)
include hT

theorem ex_qpos : 0 < tq T := lt_of_le_of_lt (Nat.zero_le _) hT.z_lt

theorem ex_enc (a b : ℕ) (ha : a < tq T) (hb : b < tq T) :
    a + tq T * eSw T b < tq T * tq T ∧
      exD T e ι θ (a + tq T * eSw T b) = ι (e a) + ι (e b) * θ := by
  have hs := ex_sw_lt T b hT.z_lt hb
  have hq := ex_qpos hT
  have hlt : a + tq T * eSw T b < tq T * tq T := by nlinarith
  refine ⟨hlt, ?_⟩
  unfold exD
  rw [if_pos hlt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hq,
    Nat.div_eq_of_lt ha, zero_add, ex_sw_sw]

theorem ex_dec (x : ℕ) (hx : x < tq T * tq T) :
    x % tq T < tq T ∧ eSw T (x / tq T) < tq T ∧
      exD T e ι θ x = ι (e (x % tq T)) + ι (e (eSw T (x / tq T))) * θ := by
  have hq := ex_qpos hT
  refine ⟨Nat.mod_lt _ hq, ex_sw_lt T _ hT.z_lt ((Nat.div_lt_iff_lt_mul hq).mpr hx), ?_⟩
  unfold exD; rw [if_pos hx]

theorem ex_lo (a : ℕ) (ha : a < tq T) : exD T e ι θ a = ι (e a) := by
  have hq := ex_qpos hT
  have hx : a < tq T * tq T := lt_of_lt_of_le ha (Nat.le_mul_self _)
  rw [(ex_dec hT ι θ a hx).2.2, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, ex_sw_zero, hT.z_eq,
    map_zero, zero_mul, add_zero]

theorem ex_add (x y : ℕ) (hx : x < tq T * tq T) (hy : y < tq T * tq T) :
    eAdd T x y < tq T * tq T ∧ exD T e ι θ (eAdd T x y) = exD T e ι θ x + exD T e ι θ y := by
  obtain ⟨hx0, hx1, hdx⟩ := ex_dec hT ι θ x hx
  obtain ⟨hy0, hy1, hdy⟩ := ex_dec hT ι θ y hy
  unfold eAdd
  obtain ⟨hlt, heq⟩ := ex_enc hT ι θ _ _ (hT.add_lt _ _ hx0 hy0) (hT.add_lt _ _ hx1 hy1)
  refine ⟨hlt, ?_⟩
  rw [heq, hdx, hdy, hT.add_eq _ _ hx0 hy0, hT.add_eq _ _ hx1 hy1]
  simp only [map_add]; ring

theorem ex_neg (x : ℕ) (hx : x < tq T * tq T) :
    eNeg T x < tq T * tq T ∧ exD T e ι θ (eNeg T x) = - exD T e ι θ x := by
  obtain ⟨hx0, hx1, hdx⟩ := ex_dec hT ι θ x hx
  unfold eNeg
  obtain ⟨hlt, heq⟩ := ex_enc hT ι θ _ _ (hT.neg_lt _ hx0) (hT.neg_lt _ hx1)
  refine ⟨hlt, ?_⟩
  rw [heq, hdx, hT.neg_eq _ hx0, hT.neg_eq _ hx1]
  simp only [map_neg]; ring

theorem ex_mul (st : ℕ × ℕ) (hs1 : st.1 < tq T) (hs2 : st.2 < tq T)
    (hθ : θ * θ = ι (e st.1) * θ + ι (e st.2))
    (x y : ℕ) (hx : x < tq T * tq T) (hy : y < tq T * tq T) :
    eMul T st x y < tq T * tq T ∧
      exD T e ι θ (eMul T st x y) = exD T e ι θ x * exD T e ι θ y := by
  obtain ⟨hx0, hx1, hdx⟩ := ex_dec hT ι θ x hx
  obtain ⟨hy0, hy1, hdy⟩ := ex_dec hT ι θ y hy
  unfold eMul
  have h11 := hT.mul_lt _ _ hx1 hy1
  have hA := hT.add_lt _ _ (hT.mul_lt _ _ hx0 hy0) (hT.mul_lt _ _ h11 hs2)
  have hB := hT.add_lt _ _ (hT.add_lt _ _ (hT.mul_lt _ _ hx0 hy1) (hT.mul_lt _ _ hx1 hy0))
    (hT.mul_lt _ _ h11 hs1)
  obtain ⟨hlt, heq⟩ := ex_enc hT ι θ _ _ hA hB
  refine ⟨hlt, ?_⟩
  rw [heq, hdx, hdy, hT.add_eq _ _ (hT.mul_lt _ _ hx0 hy0) (hT.mul_lt _ _ h11 hs2),
    hT.add_eq _ _ (hT.add_lt _ _ (hT.mul_lt _ _ hx0 hy1) (hT.mul_lt _ _ hx1 hy0))
      (hT.mul_lt _ _ h11 hs1),
    hT.add_eq _ _ (hT.mul_lt _ _ hx0 hy1) (hT.mul_lt _ _ hx1 hy0),
    hT.mul_eq _ _ hx0 hy0, hT.mul_eq _ _ h11 hs2, hT.mul_eq _ _ h11 hs1, hT.mul_eq _ _ hx1 hy1,
    hT.mul_eq _ _ hx0 hy1, hT.mul_eq _ _ hx1 hy0]
  simp only [map_add, map_mul]
  linear_combination (-(ι (e (eSw T (x / tq T))) * ι (e (eSw T (y / tq T))))) * hθ

theorem ex_inj (hpi : ∀ a b c d : F, ι a + ι b * θ = ι c + ι d * θ → a = c ∧ b = d)
    (x y : ℕ) (hx : x < tq T * tq T) (hy : y < tq T * tq T)
    (h : exD T e ι θ x = exD T e ι θ y) : x = y := by
  obtain ⟨hx0, hx1, hdx⟩ := ex_dec hT ι θ x hx
  obtain ⟨hy0, hy1, hdy⟩ := ex_dec hT ι θ y hy
  rw [hdx, hdy] at h
  obtain ⟨h0, h1⟩ := hpi _ _ _ _ h
  have e0 := hT.inj _ _ hx0 hy0 h0
  have e1 := congrArg (eSw T) (hT.inj _ _ hx1 hy1 h1)
  rw [ex_sw_sw, ex_sw_sw] at e1
  rw [← Nat.div_add_mod x (tq T), ← Nat.div_add_mod y (tq T), e0, e1]

theorem ex_surj (hps : ∀ z : K, ∃ a b : F, z = ι a + ι b * θ) (z : K) :
    ∃ x, x < tq T * tq T ∧ exD T e ι θ x = z := by
  obtain ⟨a, b, rfl⟩ := hps z
  obtain ⟨a', ha', rfl⟩ := hT.surj a
  obtain ⟨b', hb', rfl⟩ := hT.surj b
  exact ⟨_, ex_enc hT ι θ a' b' ha' hb'⟩

end Gen

end RSC
end

section
namespace RSC
theorem ex_tq (pad : List Unit) (T : TF) : tq (extTF pad T) = tq T * tq T := rfl

theorem ex_fadd (pad : List Unit) (T : TF) (hpad : tq T * tq T ≤ pad.length) (x y : ℕ)
    (hx : x < tq T * tq T) (hy : y < tq T * tq T) : fadd (extTF pad T) x y = eAdd T x y := by
  have h := ex_fm_get (tq T * tq T) (tq T * tq T) (fun a b => eAdd T a b) x y hx hy
  rw [← ex_rng pad _ hpad] at h
  exact congrArg (fun o => Option.getD o 0) h

theorem ex_fmul (pad : List Unit) (T : TF) (hpad : tq T * tq T ≤ pad.length) (x y : ℕ)
    (hx : x < tq T * tq T) (hy : y < tq T * tq T) :
    fmul (extTF pad T) x y = eMul T (findQuad pad T) x y := by
  have h := ex_fm_get (tq T * tq T) (tq T * tq T) (fun a b => eMul T (findQuad pad T) a b) x y hx hy
  rw [← ex_rng pad _ hpad] at h
  exact congrArg (fun o => Option.getD o 0) h

theorem ex_fneg (pad : List Unit) (T : TF) (hpad : tq T * tq T ≤ pad.length) (x : ℕ)
    (hx : x < tq T * tq T) : fneg (extTF pad T) x = eNeg T x := by
  have h : ((List.range (tq T * tq T)).map (fun x => eNeg T x))[x]? = some (eNeg T x) := by
    simp [hx]
  rw [← ex_rng pad _ hpad] at h
  exact congrArg (fun o => Option.getD o 0) h

theorem ex_finv (pad : List Unit) (T : TF) (hpad : tq T * tq T ≤ pad.length) (x : ℕ)
    (hx : x < tq T * tq T) : finv (extTF pad T) x = eInv pad T (findQuad pad T) x := by
  have h : ((List.range (tq T * tq T)).map (fun x => eInv pad T (findQuad pad T) x))[x]? =
      some (eInv pad T (findQuad pad T) x) := by
    simp [hx]
  rw [← ex_rng pad _ hpad] at h
  exact congrArg (fun o => Option.getD o 0) h

theorem ex_findQuad {F : Type} [Field F] [Fintype F] {T : TF} {e : ℕ → F} (hT : Rep T F e)
    (pad : List Unit) (hq1 : tq T ≤ pad.length) :
    (findQuad pad T).1 < tq T ∧ (findQuad pad T).2 < tq T ∧
      ∀ z : F, z * z ≠ e (findQuad pad T).1 * z + e (findQuad pad T).2 := by
  have hnr : ∀ s t, s < tq T → t < tq T →
      (noRoot pad T s t = true ↔ ∀ z : F, z * z ≠ e s * z + e t) := by
    intro s t hs ht
    unfold noRoot
    rw [ex_rng pad _ hq1, List.isEmpty_iff, List.filter_eq_nil_iff]
    constructor
    · intro h z hz
      obtain ⟨x, hx, rfl⟩ := hT.surj z
      have h' := h x (List.mem_range.mpr hx)
      simp only [decide_eq_true_eq] at h'
      apply h'
      apply hT.inj _ _ (hT.mul_lt _ _ hx hx) (hT.add_lt _ _ (hT.mul_lt _ _ hs hx) ht)
      rw [hT.mul_eq _ _ hx hx, hT.add_eq _ _ (hT.mul_lt _ _ hs hx) ht, hT.mul_eq _ _ hs hx]
      exact hz
    · intro h x hx hc
      rw [List.mem_range] at hx
      simp only [decide_eq_true_eq] at hc
      apply h (e x)
      have h' := congrArg e hc
      rwa [hT.mul_eq _ _ hx hx, hT.add_eq _ _ (hT.mul_lt _ _ hs hx) ht, hT.mul_eq _ _ hs hx] at h'
  obtain ⟨s', t', hst⟩ := ex_exists_noroot F
  obtain ⟨s, hs, rfl⟩ := hT.surj s'
  obtain ⟨t, ht, rfl⟩ := hT.surj t'
  unfold findQuad
  rw [ex_rng pad _ hq1]
  have hmem : (s, t) ∈ ((List.range (tq T)).flatMap
      (fun s => (List.range (tq T)).map (fun t => (s, t)))).filter
        (fun p => noRoot pad T p.1 p.2) := by
    rw [List.mem_filter]
    refine ⟨?_, (hnr s t hs ht).mpr hst⟩
    simp [hs, ht]
  cases hl : ((List.range (tq T)).flatMap
      (fun s => (List.range (tq T)).map (fun t => (s, t)))).filter
        (fun p => noRoot pad T p.1 p.2) with
  | nil => rw [hl] at hmem; simp at hmem
  | cons h tl =>
    have hh : h ∈ ((List.range (tq T)).flatMap
        (fun s => (List.range (tq T)).map (fun t => (s, t)))).filter
          (fun p => noRoot pad T p.1 p.2) := by rw [hl]; simp
    rw [List.mem_filter] at hh
    obtain ⟨hh1, hn⟩ := hh
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hh1
    obtain ⟨a, ha, b, hb, rfl⟩ := hh1
    simp only [List.head?_cons, Option.getD_some]
    exact ⟨ha, hb, (hnr a b ha hb).mp hn⟩

section Gen

variable {F K : Type} [Field F] [Field K] {T : TF} {e : ℕ → F} (hT : Rep T F e)
  (ι : F →+* K) (θ : K)
include hT

theorem ex_inv (pad : List Unit) (hpad : tq T * tq T ≤ pad.length) (st : ℕ × ℕ)
    (hs1 : st.1 < tq T) (hs2 : st.2 < tq T) (hθ : θ * θ = ι (e st.1) * θ + ι (e st.2))
    (hpi : ∀ a b c d : F, ι a + ι b * θ = ι c + ι d * θ → a = c ∧ b = d)
    (hps : ∀ z : K, ∃ a b : F, z = ι a + ι b * θ)
    (x : ℕ) (hx : x < tq T * tq T) :
    eInv pad T st x < tq T * tq T ∧ exD T e ι θ (eInv pad T st x) = (exD T e ι θ x)⁻¹ := by
  have hq := ex_qpos hT
  have ho : to1 T < tq T * tq T := lt_of_lt_of_le hT.o_lt (Nat.le_mul_self _)
  have hz : tz T < tq T * tq T := lt_of_lt_of_le hT.z_lt (Nat.le_mul_self _)
  have hoe : exD T e ι θ (to1 T) = 1 := by rw [ex_lo hT ι θ _ hT.o_lt, hT.o_eq, map_one]
  unfold eInv
  rw [ex_rng pad _ hpad]
  by_cases h0 : exD T e ι θ x = 0
  · have hnil : (List.range (tq T * tq T)).filter
        (fun y => decide (eMul T st x y = to1 T)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy hc
      rw [List.mem_range] at hy
      simp only [decide_eq_true_eq] at hc
      have h' := (ex_mul hT ι θ st hs1 hs2 hθ x y hx hy).2
      rw [hc, hoe, h0, zero_mul] at h'
      exact one_ne_zero h'
    rw [hnil]
    simp only [List.head?_nil, Option.getD_none]
    refine ⟨hz, ?_⟩
    rw [ex_lo hT ι θ _ hT.z_lt, hT.z_eq, map_zero, h0, inv_zero]
  · obtain ⟨y0, hy0, hy0e⟩ := ex_surj hT ι θ hps (exD T e ι θ x)⁻¹
    have hm : eMul T st x y0 = to1 T := by
      obtain ⟨hl, he⟩ := ex_mul hT ι θ st hs1 hs2 hθ x y0 hx hy0
      apply ex_inj hT ι θ hpi _ _ hl ho
      rw [he, hy0e, mul_inv_cancel₀ h0, hoe]
    have hmem : y0 ∈ (List.range (tq T * tq T)).filter
        (fun y => decide (eMul T st x y = to1 T)) := by
      rw [List.mem_filter]; exact ⟨List.mem_range.mpr hy0, by simp [hm]⟩
    cases hl : (List.range (tq T * tq T)).filter (fun y => decide (eMul T st x y = to1 T)) with
    | nil => rw [hl] at hmem; simp at hmem
    | cons h tl =>
      have hh : h ∈ (List.range (tq T * tq T)).filter
          (fun y => decide (eMul T st x y = to1 T)) := by rw [hl]; simp
      rw [List.mem_filter, List.mem_range] at hh
      simp only [List.head?_cons, Option.getD_some]
      refine ⟨hh.1, ?_⟩
      have h' := (ex_mul hT ι θ st hs1 hs2 hθ x h hx hh.1).2
      rw [of_decide_eq_true hh.2, hoe] at h'
      exact eq_inv_of_mul_eq_one_right h'.symm

theorem ex_rep_gen (pad : List Unit) (hpad : tq T * tq T ≤ pad.length)
    (hs1 : (findQuad pad T).1 < tq T) (hs2 : (findQuad pad T).2 < tq T)
    (hθ : θ * θ = ι (e (findQuad pad T).1) * θ + ι (e (findQuad pad T).2))
    (hpi : ∀ a b c d : F, ι a + ι b * θ = ι c + ι d * θ → a = c ∧ b = d)
    (hps : ∀ z : K, ∃ a b : F, z = ι a + ι b * θ) :
    Rep (extTF pad T) K (exD T e ι θ) where
  inj x y hx hy h := ex_inj hT ι θ hpi x y hx hy h
  surj z := ex_surj hT ι θ hps z
  z_lt := lt_of_lt_of_le hT.z_lt (Nat.le_mul_self _)
  z_eq := by
    show exD T e ι θ (tz T) = 0
    rw [ex_lo hT ι θ _ hT.z_lt, hT.z_eq, map_zero]
  o_lt := lt_of_lt_of_le hT.o_lt (Nat.le_mul_self _)
  o_eq := by
    show exD T e ι θ (to1 T) = 1
    rw [ex_lo hT ι θ _ hT.o_lt, hT.o_eq, map_one]
  add_lt x y hx hy := by
    rw [ex_fadd pad T hpad x y hx hy]; exact (ex_add hT ι θ x y hx hy).1
  add_eq x y hx hy := by
    rw [ex_fadd pad T hpad x y hx hy]; exact (ex_add hT ι θ x y hx hy).2
  mul_lt x y hx hy := by
    rw [ex_fmul pad T hpad x y hx hy]; exact (ex_mul hT ι θ _ hs1 hs2 hθ x y hx hy).1
  mul_eq x y hx hy := by
    rw [ex_fmul pad T hpad x y hx hy]; exact (ex_mul hT ι θ _ hs1 hs2 hθ x y hx hy).2
  neg_lt x hx := by
    rw [ex_fneg pad T hpad x hx]; exact (ex_neg hT ι θ x hx).1
  neg_eq x hx := by
    rw [ex_fneg pad T hpad x hx]; exact (ex_neg hT ι θ x hx).2
  inv_lt x hx := by
    rw [ex_finv pad T hpad x hx]; exact (ex_inv hT ι θ pad hpad _ hs1 hs2 hθ hpi hps x hx).1
  inv_eq x hx := by
    rw [ex_finv pad T hpad x hx]; exact (ex_inv hT ι θ pad hpad _ hs1 hs2 hθ hpi hps x hx).2

end Gen

end RSC
end

section
namespace RSC
theorem ex_ringChar {F K : Type} [Field F] [Field K] (ι : F →+* K) :
    ringChar K = ringChar F := by
  have := charP_of_injective_ringHom ι.injective (ringChar F)
  exact ringChar.eq K (ringChar F)

theorem extTF_rep {F : Type} [Field F] [Fintype F] {T : TF} {e : ℕ → F} (hT : Rep T F e)
    (pad : List Unit) (hpad : tq T * tq T * tq T * tq T + 1 ≤ pad.length) :
    ∃ (K : Type) (_ : Field K) (ι : F →+* K) (e' : ℕ → K),
      Rep (extTF pad T) K e' ∧ tq (extTF pad T) = tq T * tq T ∧
      (∀ a, a < tq T → e' a = ι (e a)) ∧ ringChar K = ringChar F := by
  have hq := ex_qpos hT
  have hQ : tq T * tq T ≤ pad.length := by
    have h1 := Nat.le_mul_self (tq T * tq T)
    have h2 : tq T * tq T * (tq T * tq T) = tq T * tq T * tq T * tq T := by ring
    omega
  have hq1 : tq T ≤ pad.length := le_trans (Nat.le_mul_self _) hQ
  obtain ⟨hs1, hs2, hnr⟩ := ex_findQuad hT pad hq1
  have : Fact (Irreducible (exG (e (findQuad pad T).1) (e (findQuad pad T).2))) :=
    ⟨ex_G_irred _ _ hnr⟩
  set g := exG (e (findQuad pad T).1) (e (findQuad pad T).2) with hg
  exact ⟨AdjoinRoot (exG (e (findQuad pad T).1) (e (findQuad pad T).2)), inferInstance,
    AdjoinRoot.of g, exD T e (AdjoinRoot.of g) (AdjoinRoot.root g),
    ex_rep_gen hT (AdjoinRoot.of g) (AdjoinRoot.root g) pad hQ hs1 hs2 (ex_root_sq _ _) (ex_pair_inj _ _ hnr) (ex_pair_surj _ _),
    rfl, fun a ha => ex_lo hT (AdjoinRoot.of g) (AdjoinRoot.root g) a ha, ex_ringChar (AdjoinRoot.of g)⟩

end RSC
end

section
namespace RSC
open Polynomial

theorem rf_filter_range (s L : ℕ) :
    (List.range L).filter (fun i => decide (i < s)) = List.range (min L s) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : L < s
    · rw [min_eq_left (by omega : L + 1 ≤ s), min_eq_left h.le, List.range_succ]; simp [h]
    · rw [min_eq_right (by omega : s ≤ L + 1), min_eq_right (by omega : s ≤ L)]; simp [h]

theorem rf_rng {pad : List Unit} {s : ℕ} (h : s ≤ pad.length) : rng pad s = List.range s := by
  unfold rng; rw [rf_filter_range, min_eq_right h]

theorem rf_list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem rf_list_prod_range {M : Type*} [CommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).prod = ∏ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

theorem rf_get_map_range {β : Type*} (L s : ℕ) (g : ℕ → β) (d0 : β) (hs : s < L) :
    ((List.range L).map g)[s]?.getD d0 = g s := by
  simp [List.getElem?_map, List.getElem?_range hs]

theorem rf_dfac {pad : List Unit} (u s : ℕ) (hs : s ≤ pad.length) :
    dfac pad u s = u.descFactorial s := by
  unfold dfac; rw [rf_rng hs]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      Nat.descFactorial_succ, mul_comm]

theorem rf_fac {pad : List Unit} (s : ℕ) (hs : s ≤ pad.length) : fac pad s = s.factorial := by
  unfold fac; rw [rf_rng hs]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      Nat.factorial_succ, mul_comm]

theorem rf_nchs {pad : List Unit} (u s : ℕ) (hs : s ≤ pad.length) : nchs pad u s = u.choose s := by
  unfold nchs; rw [rf_dfac u s hs, rf_fac s hs, ← Nat.choose_eq_descFactorial_div_factorial]

section
variable {K : Type} [Field K] {T : TF} {e : ℕ → K}

theorem rf_fsum_foldl (hT : Rep T K e) : ∀ (xs : List ℕ) (s0 : ℕ), s0 < tq T →
    (∀ x ∈ xs, x < tq T) →
    xs.foldl (fadd T) s0 < tq T ∧ e (xs.foldl (fadd T) s0) = e s0 + (xs.map e).sum := by
  intro xs
  induction xs with
  | nil => intro s0 h _; simpa using h
  | cons x xs ih =>
    intro s0 hs hx
    rw [List.foldl_cons]
    have hx0 : x < tq T := hx x List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fadd T s0 x) (hT.add_lt _ _ hs hx0)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    refine ⟨h1, ?_⟩
    rw [h2, hT.add_eq _ _ hs hx0, List.map_cons, List.sum_cons]; ring

theorem rf_fsum_lt (hT : Rep T K e) (xs : List ℕ) (hx : ∀ x ∈ xs, x < tq T) :
    fsum T xs < tq T := by
  unfold fsum; exact (rf_fsum_foldl hT xs _ hT.z_lt hx).1

theorem rf_fsum (hT : Rep T K e) (xs : List ℕ) (hx : ∀ x ∈ xs, x < tq T) :
    e (fsum T xs) = (xs.map e).sum := by
  unfold fsum; rw [(rf_fsum_foldl hT xs _ hT.z_lt hx).2, hT.z_eq, zero_add]

theorem rf_fprod_foldl (hT : Rep T K e) : ∀ (xs : List ℕ) (s0 : ℕ), s0 < tq T →
    (∀ x ∈ xs, x < tq T) →
    xs.foldl (fmul T) s0 < tq T ∧ e (xs.foldl (fmul T) s0) = e s0 * (xs.map e).prod := by
  intro xs
  induction xs with
  | nil => intro s0 h _; simpa using h
  | cons x xs ih =>
    intro s0 hs hx
    rw [List.foldl_cons]
    have hx0 : x < tq T := hx x List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fmul T s0 x) (hT.mul_lt _ _ hs hx0)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    refine ⟨h1, ?_⟩
    rw [h2, hT.mul_eq _ _ hs hx0, List.map_cons, List.prod_cons]; ring

theorem rf_fprod_lt (hT : Rep T K e) (xs : List ℕ) (hx : ∀ x ∈ xs, x < tq T) :
    fprod T xs < tq T := by
  unfold fprod; exact (rf_fprod_foldl hT xs _ hT.o_lt hx).1

theorem rf_fprod (hT : Rep T K e) (xs : List ℕ) (hx : ∀ x ∈ xs, x < tq T) :
    e (fprod T xs) = (xs.map e).prod := by
  unfold fprod; rw [(rf_fprod_foldl hT xs _ hT.o_lt hx).2, hT.o_eq, one_mul]

theorem rf_pow_foldl (hT : Rep T K e) {a : ℕ} (ha : a < tq T) : ∀ (l : List ℕ) (s0 : ℕ),
    s0 < tq T → l.foldl (fun acc _ => fmul T acc a) s0 < tq T ∧
      e (l.foldl (fun acc _ => fmul T acc a) s0) = e s0 * e a ^ l.length := by
  intro l
  induction l with
  | nil => intro s0 h; simpa using h
  | cons x l ih =>
    intro s0 hs
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (fmul T s0 a) (hT.mul_lt _ _ hs ha)
    refine ⟨h1, ?_⟩
    rw [h2, hT.mul_eq _ _ hs ha, List.length_cons]; ring

theorem rf_fpow_lt (hT : Rep T K e) {a : ℕ} (ha : a < tq T) (pad : List Unit) (n : ℕ) :
    fpow pad T a n < tq T := by
  unfold fpow; exact (rf_pow_foldl hT ha _ _ hT.o_lt).1

theorem rf_fpow (hT : Rep T K e) {a : ℕ} (ha : a < tq T) {pad : List Unit} {n : ℕ}
    (hn : n ≤ pad.length) : e (fpow pad T a n) = e a ^ n := by
  unfold fpow
  rw [(rf_pow_foldl hT ha _ _ hT.o_lt).2, hT.o_eq, one_mul, rf_rng hn, List.length_range]

theorem rf_fnat_both (hT : Rep T K e) (n : ℕ) : fnat T n < tq T ∧ e (fnat T n) = (n : K) := by
  induction n using Nat.binaryRec with
  | zero => simp [fnat, hT.z_lt, hT.z_eq]
  | bit b n ih =>
    by_cases h : n = 0 → b = true
    · have ih' := ih
      unfold fnat at ih' ⊢
      rw [Nat.bits_append_bit n b h, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      obtain ⟨h1, h2⟩ := ih'
      generalize (Nat.bits n).reverse.foldl (fun acc b => if b = true then fadd T (fadd T acc acc)
        (to1 T) else fadd T acc acc) (tz T) = x at h1 h2
      cases b
      · simp only [Bool.false_eq_true, if_false]
        refine ⟨hT.add_lt _ _ h1 h1, ?_⟩
        rw [hT.add_eq _ _ h1 h1, h2, Nat.bit_val]; simp only [Bool.toNat_false]; push_cast; ring
      · simp only [if_true]
        have h3 := hT.add_lt _ _ h1 h1
        refine ⟨hT.add_lt _ _ h3 hT.o_lt, ?_⟩
        rw [hT.add_eq _ _ h3 hT.o_lt, hT.add_eq _ _ h1 h1, h2, hT.o_eq, Nat.bit_val, Bool.toNat_true]
        push_cast; ring
    · push Not at h
      obtain ⟨rfl, hb⟩ := h
      simp only [Bool.not_eq_true] at hb
      subst hb
      simp [Nat.bit_val, fnat, hT.z_lt, hT.z_eq]

theorem rf_fnat_lt (hT : Rep T K e) (n : ℕ) : fnat T n < tq T := (rf_fnat_both hT n).1

theorem rf_fnat (hT : Rep T K e) (n : ℕ) : e (fnat T n) = (n : K) := (rf_fnat_both hT n).2

theorem rf_fchs_lt (hT : Rep T K e) (pad : List Unit) (u s : ℕ) : fchs pad T u s < tq T := by
  unfold fchs; exact rf_fnat_lt hT _

theorem rf_fchs (hT : Rep T K e) {pad : List Unit} (u s : ℕ) (hs : s ≤ pad.length) :
    e (fchs pad T u s) = (u.choose s : K) := by
  unfold fchs; rw [rf_fnat hT, rf_nchs u s hs]

theorem rf_getD_lt (hT : Rep T K e) {v : List ℕ} (hv : ∀ x ∈ v, x < tq T) (s : ℕ) :
    v[s]?.getD (tz T) < tq T := by
  by_cases h : s < v.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]; exact hv _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]; exact hT.z_lt

end

theorem rf_natCast_ne_zero {K : Type} [Field K] (m : ℕ) (h0 : 0 < m) (h : m < ringChar K) :
    (m : K) ≠ 0 := by
  rw [Ne, ringChar.spec]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (not_le.mpr h)

theorem rf_choose_ne_zero {K : Type} [Field K] (i j : ℕ) (hji : j ≤ i) (hi : i < ringChar K) :
    (i.choose j : K) ≠ 0 := by
  rw [Ne, ringChar.spec]
  intro h
  have hp0 : ringChar K ≠ 0 := by omega
  have hp : (ringChar K).Prime := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with h1 | h1
    · exact h1
    · exact absurd h1 hp0
  have h1 : ringChar K ∣ i.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hji]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  rw [hp.dvd_factorial] at h1
  omega

end RSC
end

section
namespace RSC
open Polynomial

def rf_Rep {K : Type} [Field K] (T : TF) (e : ℕ → K) (L : ℕ) (v : List ℕ) (p : K[X]) : Prop :=
  v.length = L ∧ (∀ x ∈ v, x < tq T) ∧ ∀ s < L, e (v[s]?.getD (tz T)) = p.coeff s

def rf_Ex {K : Type} [Field K] (T : TF) (e : ℕ → K) (v : List ℕ) (p : K[X]) : Prop :=
  (∀ x ∈ v, x < tq T) ∧ ∀ s, e (v[s]?.getD (tz T)) = p.coeff s

section
variable {K : Type} [Field K] {T : TF} {e : ℕ → K} {pad : List Unit} {L : ℕ}

theorem rf_map_lt {β : Type*} (l : List β) (g : β → ℕ) (h : ∀ x, g x < tq T) :
    ∀ y ∈ l.map g, y < tq T := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact h x

theorem rf_tmul (hT : Rep T K e) (hL : L ≤ pad.length) {a b : List ℕ} {p r : K[X]}
    (ha : rf_Rep T e L a p) (hb : rf_Rep T e L b r) :
    rf_Rep T e L (tmul pad T L a b) (p * r) := by
  have hin : ∀ s, ∀ y ∈ (rng pad (s + 1)).map
      (fun r => fmul T (a[r]?.getD (tz T)) (b[s - r]?.getD (tz T))), y < tq T := by
    intro s
    exact rf_map_lt _ _ (fun r => hT.mul_lt _ _ (rf_getD_lt hT ha.2.1 _) (rf_getD_lt hT hb.2.1 _))
  unfold tmul
  refine ⟨by rw [rf_rng hL]; simp, rf_map_lt _ _ (fun s => rf_fsum_lt hT _ (hin s)),
    fun s hs => ?_⟩
  rw [rf_rng hL, rf_get_map_range _ _ _ _ hs, rf_fsum hT _ (hin s),
    rf_rng (by omega : s + 1 ≤ pad.length), List.map_map,
    rf_list_sum_range, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => p.coeff x * r.coeff y)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  simp only [Function.comp]
  rw [hT.mul_eq _ _ (rf_getD_lt hT ha.2.1 _) (rf_getD_lt hT hb.2.1 _), ha.2.2 x (by omega),
    hb.2.2 (s - x) (by omega)]

theorem rf_tone (hT : Rep T K e) (hL : L ≤ pad.length) : rf_Rep T e L (tone pad T L) 1 := by
  unfold tone
  refine ⟨by rw [rf_rng hL]; simp,
    rf_map_lt _ _ (fun s => by split_ifs; exact hT.o_lt; exact hT.z_lt), fun s hs => ?_⟩
  rw [rf_rng hL, rf_get_map_range _ _ _ _ hs, coeff_one]
  by_cases h : s = 0
  · subst h; simp [hT.o_eq]
  · simp [h, hT.z_eq]

theorem rf_tpow (hT : Rep T K e) (hL : L ≤ pad.length) {a : List ℕ} {p : K[X]}
    (ha : rf_Rep T e L a p) (n : ℕ) (hn : n ≤ pad.length) :
    rf_Rep T e L (tpow pad T L a n) (p ^ n) := by
  unfold tpow; rw [rf_rng hn]
  induction n with
  | zero => simpa using rf_tone hT hL
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact rf_tmul hT hL (ih (by omega)) ha

theorem rf_thasse (hT : Rep T K e) (hL : L ≤ pad.length) {f : List ℕ} {p : K[X]}
    (hf : rf_Ex T e f p) (l : ℕ) (hl : l ≤ pad.length) :
    rf_Rep T e L (thasse pad T L l f) (hasseDeriv l p) := by
  unfold thasse
  refine ⟨by rw [rf_rng hL]; simp,
    rf_map_lt _ _ (fun s => hT.mul_lt _ _ (rf_fchs_lt hT _ _ _) (rf_getD_lt hT hf.1 _)),
    fun s hs => ?_⟩
  rw [rf_rng hL, rf_get_map_range _ _ _ _ hs, hasseDeriv_coeff,
    hT.mul_eq _ _ (rf_fchs_lt hT _ _ _) (rf_getD_lt hT hf.1 _), rf_fchs hT _ _ hl, hf.2]

theorem rf_tshift (hT : Rep T K e) (hL : L ≤ pad.length) {α : ℕ} (hα : α < tq T) (u : ℕ)
    (hu : u ≤ pad.length) :
    rf_Rep T e L (tshift pad T L α u) ((X + C (e α)) ^ u) := by
  unfold tshift
  refine ⟨by rw [rf_rng hL]; simp,
    rf_map_lt _ _ (fun s => hT.mul_lt _ _ (rf_fchs_lt hT _ _ _) (rf_fpow_lt hT hα _ _)),
    fun s hs => ?_⟩
  rw [rf_rng hL, rf_get_map_range _ _ _ _ hs, coeff_X_add_C_pow,
    hT.mul_eq _ _ (rf_fchs_lt hT _ _ _) (rf_fpow_lt hT hα _ _), rf_fchs hT _ _ (by omega),
    rf_fpow hT hα (by omega)]
  ring

theorem rf_tadd (hT : Rep T K e) {a b : List ℕ} {p r : K[X]} (ha : rf_Rep T e L a p)
    (hb : rf_Rep T e L b r) : rf_Rep T e L (tadd T a b) (p + r) := by
  unfold tadd
  refine ⟨by simp [ha.1, hb.1], ?_, fun s hs => ?_⟩
  · intro y hy
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ := List.mem_map.mp hy
    exact hT.add_lt _ _ (ha.2.1 _ (List.of_mem_zip hxz).1) (hb.2.1 _ (List.of_mem_zip hxz).2)
  have h1 : s < a.length := by rw [ha.1]; exact hs
  have h2 : s < b.length := by rw [hb.1]; exact hs
  have h3 : s < (a.zip b).length := by simp [h1, h2]
  rw [List.getElem?_map, List.getElem?_eq_getElem h3, List.getElem_zip]
  simp only [Option.map_some, Option.getD_some, coeff_add]
  rw [← ha.2.2 s hs, ← hb.2.2 s hs, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  simp only [Option.getD_some]
  exact hT.add_eq _ _ (ha.2.1 _ (List.getElem_mem h1)) (hb.2.1 _ (List.getElem_mem h2))

theorem rf_tscale (hT : Rep T K e) {a : List ℕ} {p : K[X]} (ha : rf_Rep T e L a p) {c : ℕ}
    (hc : c < tq T) : rf_Rep T e L (a.map (fun x => fmul T c x)) (C (e c) * p) := by
  refine ⟨by simp [ha.1], ?_, fun s hs => ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hT.mul_lt _ _ hc (ha.2.1 x hx)
  have h1 : s < a.length := by rw [ha.1]; exact hs
  rw [List.getElem?_map, List.getElem?_eq_getElem h1]
  simp only [Option.map_some, Option.getD_some, coeff_C_mul]
  rw [← ha.2.2 s hs, List.getElem?_eq_getElem h1]
  simp only [Option.getD_some]
  exact hT.mul_eq _ _ hc (ha.2.1 _ (List.getElem_mem h1))

theorem rf_tzero (hT : Rep T K e) (hL : L ≤ pad.length) :
    rf_Rep T e L ((rng pad L).map (fun _ => tz T)) 0 := by
  refine ⟨by rw [rf_rng hL]; simp, rf_map_lt _ _ (fun _ => hT.z_lt), fun s hs => ?_⟩
  rw [rf_rng hL, rf_get_map_range _ _ _ _ hs]; simp [hT.z_eq]

end

end RSC
end

section
namespace RSC
open Polynomial

theorem rf_zip_range {γ : Type*} (n : ℕ) (w : List ℕ) (hw : w.length = n) (g : ℕ × ℕ → γ) :
    ((List.range n).zip w).map g = (List.range n).map (fun l => g (l, w[l]?.getD 0)) := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    congr 2
    have : i < w.length := by simp at h1; omega
    simp [List.getElem?_eq_getElem this]

theorem rf_zip_range' {γ : Type*} (n : ℕ) (w zs : List ℕ) (hw : w.length = n)
    (hz : zs.length = n) (g : ℕ × ℕ → γ) :
    (w.zip zs).map g = (List.range n).map (fun l => g (w[l]?.getD 0, zs[l]?.getD 0)) := by
  apply List.ext_getElem
  · simp [hw, hz]
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    have a1 : i < w.length := by omega
    have a2 : i < zs.length := by omega
    simp [List.getElem?_eq_getElem a1, List.getElem?_eq_getElem a2]

theorem rf_eval₂_monomial {K : Type} [Field K] {S : Type*} [CommSemiring S] (d : ℕ) (t : List ℕ)
    (f : K →+* S) (h0 : S) (h : ℕ → S) (c : K) :
    MvPolynomial.eval₂ f (fun v : Option (Fin (d + 1)) => Option.elim v h0 (fun l => h l))
        (MvPolynomial.monomial (expF d t) c) =
      f c * (h0 ^ (t[0]?.getD 0) *
        ((List.range (d + 1)).map (fun l => h l ^ (t[l + 1]?.getD 0))).prod) := by
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option,
    rf_list_prod_range]
  simp [expF]
  rw [Fin.prod_univ_eq_prod_range (fun l => h l ^ (t[l + 1]?.getD 0)) (d + 1)]

theorem rf_mem_le {pad : List Unit} {t : List ℕ} (ht : ∀ i : ℕ, t[i]?.getD 0 ≤ pad.length)
    {x : ℕ} (hx : x ∈ t) : x ≤ pad.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := ht i
  rwa [List.getElem?_eq_getElem hi, Option.getD_some] at this

section
variable {K : Type} [Field K] {T : TF} {e : ℕ → K} {pad : List Unit} {L : ℕ}

theorem rf_inner (hT : Rep T K e) (hL : L ≤ pad.length) {f : List ℕ} {F : K[X]}
    (hf : rf_Ex T e f F) :
    ∀ (ps : List (ℕ × ℕ)) (init : List ℕ) (p0 : K[X]),
      (∀ p ∈ ps, p.1 ≤ pad.length ∧ p.2 ≤ pad.length) → rf_Rep T e L init p0 →
      rf_Rep T e L (ps.foldl (fun pr p => tmul pad T L pr (tpow pad T L (thasse pad T L p.1 f) p.2))
        init) (p0 * (ps.map (fun p => hasseDeriv p.1 F ^ p.2)).prod) := by
  intro ps
  induction ps with
  | nil => intro init p0 _ h; simpa using h
  | cons p ps ih =>
    intro init p0 hps h
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    apply ih _ _ (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp'))
    have hp := hps p List.mem_cons_self
    exact rf_tmul hT hL h (rf_tpow hT hL (rf_thasse hT hL hf p.1 hp.1) p.2 hp.2)

theorem rf_evalTrunc (hT : Rep T K e) (hL : L ≤ pad.length) {d : ℕ} (hd : d + 1 ≤ pad.length)
    {α : ℕ} (hα : α < tq T) {f : List ℕ} {F : K[X]} (hf : rf_Ex T e f F)
    (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ t.2 < tq T ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length) :
    rf_Rep T e L (evalTrunc pad T d L α f G)
      (MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
        Option.elim v (X + C (e α)) (fun l => hasseDeriv (l : ℕ) F)) (termsPoly e d G)) := by
  unfold evalTrunc termsPoly
  rw [← MvPolynomial.coe_eval₂Hom, map_list_sum, List.map_map]
  suffices key : ∀ (G' : List (List ℕ × ℕ)) (acc : List ℕ) (S0 : K[X]),
      (∀ t ∈ G', t.1.length = d + 2 ∧ t.2 < tq T ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length) →
      rf_Rep T e L acc S0 →
      rf_Rep T e L (G'.foldl (fun acc t => tadd T acc
        ((((rng pad (d + 1)).zip t.1.tail).foldl
          (fun pr p => tmul pad T L pr (tpow pad T L (thasse pad T L p.1 f) p.2))
          (tshift pad T L α (t.1.head?.getD 0))).map (fun a => fmul T t.2 a))) acc)
        (S0 + (G'.map (⇑(MvPolynomial.eval₂Hom C (fun v : Option (Fin (d + 1)) =>
          Option.elim v (X + C (e α)) (fun l => hasseDeriv (l : ℕ) F))) ∘
          fun t => MvPolynomial.monomial (expF d t.1) (e t.2))).sum) by
    simpa using key G _ 0 hG (rf_tzero hT hL)
  intro G'
  induction G' with
  | nil => intro acc S0 _ h; simpa using h
  | cons t G' ih =>
    intro acc S0 hG' h
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    apply ih _ _ (fun t' ht' => hG' t' (List.mem_cons_of_mem _ ht'))
    apply rf_tadd hT h
    have ht := hG' t List.mem_cons_self
    have hmono := rf_eval₂_monomial d t.1 C (X + C (e α)) (fun n => hasseDeriv n F) (e t.2)
    rw [Function.comp_apply, MvPolynomial.coe_eval₂Hom, hmono]
    apply rf_tscale hT _ ht.2.1
    rw [rf_rng hd]
    have hz := rf_zip_range (d + 1) t.1.tail (by simp [ht.1]) (fun p => hasseDeriv p.1 F ^ p.2)
    have hin := rf_inner hT hL hf ((List.range (d + 1)).zip t.1.tail)
      (tshift pad T L α (t.1.head?.getD 0))
      ((X + C (e α)) ^ (t.1.head?.getD 0)) ?_ (rf_tshift hT hL hα _ ?_)
    · rw [hz] at hin
      have e0 : t.1.head?.getD 0 = t.1[0]?.getD 0 := by
        cases t.1 <;> simp
      have e1 : List.map (fun l => (hasseDeriv (l, t.1.tail[l]?.getD 0).1) F ^
          (l, t.1.tail[l]?.getD 0).2) (List.range (d + 1)) =
          List.map (fun l => (hasseDeriv l) F ^ t.1[l + 1]?.getD 0) (List.range (d + 1)) := by
        apply List.map_congr_left; intro l _; simp [List.getElem?_tail]
      rw [e1] at hin
      rw [← e0]
      exact hin
    · intro p hp
      have h1 := List.of_mem_zip hp
      refine ⟨?_, rf_mem_le ht.2.2 (List.mem_of_mem_tail h1.2)⟩
      have := List.mem_range.mp h1.1
      omega
    · rw [List.head?_eq_getElem?]; exact ht.2.2 0

theorem rf_evalAt (hT : Rep T K e) {d : ℕ} (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ t.2 < tq T ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length)
    {x : ℕ} (hx : x < tq T) {zs : List ℕ} (hzs : zs.length = d + 1)
    (hz : ∀ z ∈ zs, z < tq T) :
    evalAt pad T G x zs < tq T ∧
    e (evalAt pad T G x zs) = MvPolynomial.eval (fun v : Option (Fin (d + 1)) =>
        Option.elim v (e x) (fun l => e (zs[(l : ℕ)]?.getD 0))) (termsPoly e d G) := by
  have hpl : ∀ t : List ℕ × ℕ, ∀ y ∈ (t.1.tail.zip zs).map (fun p => fpow pad T p.2 p.1),
      y < tq T := by
    intro t y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact rf_fpow_lt hT (hz _ (List.of_mem_zip hp).2) _ _
  have htl : ∀ t ∈ G, fmul T t.2 (fmul T (fpow pad T x (t.1.head?.getD 0))
      (fprod T ((t.1.tail.zip zs).map (fun p => fpow pad T p.2 p.1)))) < tq T := by
    intro t ht
    exact hT.mul_lt _ _ (hG t ht).2.1
      (hT.mul_lt _ _ (rf_fpow_lt hT hx _ _) (rf_fprod_lt hT _ (hpl t)))
  have hall : ∀ y ∈ G.map (fun t => fmul T t.2 (fmul T (fpow pad T x (t.1.head?.getD 0))
      (fprod T ((t.1.tail.zip zs).map (fun p => fpow pad T p.2 p.1))))), y < tq T := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact htl t ht
  unfold evalAt
  refine ⟨rf_fsum_lt hT _ hall, ?_⟩
  unfold termsPoly
  rw [rf_fsum hT _ hall, MvPolynomial.eval, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t htG
  have ht := hG t htG
  rw [MvPolynomial.coe_eval₂Hom]
  simp only [Function.comp_apply]
  rw [rf_eval₂_monomial d t.1 (RingHom.id _) (e x) (fun n => e (zs[n]?.getD 0)) (e t.2)]
  have hpw : t.1.head?.getD 0 ≤ pad.length := by rw [List.head?_eq_getElem?]; exact ht.2.2 0
  rw [hT.mul_eq _ _ ht.2.1 (hT.mul_lt _ _ (rf_fpow_lt hT hx _ _) (rf_fprod_lt hT _ (hpl t))),
    hT.mul_eq _ _ (rf_fpow_lt hT hx _ _) (rf_fprod_lt hT _ (hpl t)), rf_fprod hT _ (hpl t),
    rf_fpow hT hx hpw]
  rw [rf_zip_range' (d + 1) t.1.tail zs (by simp [ht.1]) hzs, List.map_map]
  have e0 : t.1.head?.getD 0 = t.1[0]?.getD 0 := by cases t.1 <;> simp
  rw [e0]
  simp only [RingHom.id_apply]
  congr 2
  congr 1
  apply List.map_congr_left
  intro l hl
  have hl' : l < zs.length := by rw [hzs]; exact List.mem_range.mp hl
  have hzl : zs[l]?.getD 0 < tq T := by
    rw [List.getElem?_eq_getElem hl', Option.getD_some]; exact hz _ (List.getElem_mem hl')
  simp only [Function.comp]
  rw [rf_fpow hT hzl]
  · simp [List.getElem?_tail]
  · have := ht.2.2 (l + 1)
    simpa [List.getElem?_tail] using this

end

end RSC
end

section
namespace RSC
open Polynomial

noncomputable def rf_pderivs {K : Type} [Field K] (d : ℕ) (ev : List ℕ) (Q : DPoly K d) :
    DPoly K d :=
  (List.finRange (d + 1)).foldl
    (fun G j => (⇑(MvPolynomial.pderiv (R := K) (some j)))^[ev[j.val]?.getD 0] G) Q

theorem rf_iter_pderiv_monomial {R σ : Type*} [CommSemiring R] (i : σ) (k : ℕ) (s : σ →₀ ℕ)
    (a : R) :
    (⇑(MvPolynomial.pderiv (R := R) i))^[k] (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - Finsupp.single i k) (a * ((s i).descFactorial k : R)) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_monomial, tsub_tsub,
      ← Finsupp.single_add, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.descFactorial_succ]
    push_cast
    ring

theorem rf_iter_add {R σ : Type*} [CommSemiring R] (i : σ) (k : ℕ) (x y : MvPolynomial σ R) :
    (⇑(MvPolynomial.pderiv (R := R) i))^[k] (x + y) =
      (⇑(MvPolynomial.pderiv (R := R) i))^[k] x + (⇑(MvPolynomial.pderiv (R := R) i))^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

theorem rf_iter_zero {R σ : Type*} [CommSemiring R] (i : σ) (k : ℕ) :
    (⇑(MvPolynomial.pderiv (R := R) i))^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_zero, ih]

section
variable {K : Type} [Field K] {d : ℕ}

theorem rf_fold_add (ev : List ℕ) : ∀ (l : List (Fin (d + 1))) (x y : DPoly K d),
    l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := K) (some j)))^[ev[j.val]?.getD 0] G) (x + y) =
      l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := K) (some j)))^[ev[j.val]?.getD 0] G) x +
      l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := K) (some j)))^[ev[j.val]?.getD 0] G) y := by
  intro l
  induction l with
  | nil => intro x y; rfl
  | cons j l ih =>
    intro x y; rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, rf_iter_add, ih]

theorem rf_fold_zero (ev : List ℕ) : ∀ (l : List (Fin (d + 1))),
    l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := K) (some j)))^[ev[j.val]?.getD 0] G)
      (0 : DPoly K d) = 0 := by
  intro l
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, rf_iter_zero, ih]

theorem rf_pderivs_sum (ev : List ℕ) (xs : List (DPoly K d)) :
    rf_pderivs d ev xs.sum = (xs.map (rf_pderivs d ev)).sum := by
  induction xs with
  | nil => simp [rf_pderivs, rf_fold_zero]
  | cons x xs ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]; unfold rf_pderivs; rw [rf_fold_add]

theorem rf_fold_monomial (ev : List ℕ) : ∀ (l : List (Fin (d + 1))), l.Nodup →
    ∀ (s : Option (Fin (d + 1)) →₀ ℕ) (a : K),
    l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := K) (some j)))^[ev[j.val]?.getD 0] G)
        (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - (l.map (fun j => Finsupp.single (some j) (ev[j.val]?.getD 0))).sum)
        (a * (l.map (fun j => ((s (some j)).descFactorial (ev[j.val]?.getD 0) : K))).prod) := by
  intro l
  induction l with
  | nil => intro _ s a; simp
  | cons j l ih =>
    intro hnd s a
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, rf_iter_pderiv_monomial, ih hnd.2, List.map_cons, List.sum_cons,
      tsub_tsub, List.map_cons, List.prod_cons, mul_assoc]
    congr 3
    congr 1
    apply List.map_congr_left
    intro j' hj'
    have hne : (some j' : Option (Fin (d + 1))) ≠ some j := by
      intro h; apply hnd.1; rw [Option.some.inj h] at hj'; exact hj'
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, tsub_zero]

theorem rf_finsupp_list_sum_apply {α : Type*} (l : List α) (g : α → Option (Fin (d + 1)) →₀ ℕ)
    (v : Option (Fin (d + 1))) : (l.map g).sum v = (l.map (fun x => g x v)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

end

theorem rf_expF_some {d : ℕ} (u : List ℕ) (j : Fin (d + 1)) :
    expF d u (some j) = u[j.val + 1]?.getD 0 := by
  simp [expF]

theorem rf_expF_none {d : ℕ} (u : List ℕ) : expF d u none = u[0]?.getD 0 := by
  simp [expF]

section
variable {K : Type} [Field K] {T : TF} {e : ℕ → K} {d : ℕ}

theorem rf_derivE_lbl_lt (hT : Rep T K e) (pad : List Unit) (ev : List ℕ) (t : List ℕ × ℕ)
    (ht : t.2 < tq T) :
    fmul T t.2 (fprod T ((t.1.tail.zip ev).map (fun p => fnat T (dfac pad p.1 p.2)))) < tq T :=
  hT.mul_lt _ _ ht (rf_fprod_lt hT _ (rf_map_lt _ _ (fun _ => rf_fnat_lt hT _)))

theorem rf_derivE_term (hT : Rep T K e) (pad : List Unit) (ev : List ℕ) (he : ev.length = d + 1)
    (t : List ℕ × ℕ) (ht : t.1.length = d + 2) (ht2 : t.2 < tq T)
    (hpad : ∀ l ∈ ev, l ≤ pad.length) :
    MvPolynomial.monomial (expF d (t.1.head?.getD 0 :: (t.1.tail.zip ev).map (fun p => p.1 - p.2)))
        (e (fmul T t.2 (fprod T ((t.1.tail.zip ev).map (fun p => fnat T (dfac pad p.1 p.2)))))) =
      rf_pderivs d ev (MvPolynomial.monomial (expF d t.1) (e t.2)) := by
  have htl : t.1.tail.length = d + 1 := by simp [ht]
  have hexp : expF d (t.1.head?.getD 0 :: (t.1.tail.zip ev).map (fun p => p.1 - p.2)) =
      expF d t.1 - ((List.finRange (d + 1)).map
        (fun j => Finsupp.single (some j) (ev[j.val]?.getD 0))).sum := by
    ext v
    rw [Finsupp.tsub_apply, rf_finsupp_list_sum_apply]
    cases v with
    | none =>
      have e0 : t.1.head?.getD 0 = t.1[0]?.getD 0 := by cases t.1 <;> simp
      simp [expF, e0]
    | some j =>
      rw [← Fin.sum_univ_def]
      simp only [Finsupp.single_apply, Option.some.injEq]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, if_true]
      have hj1 : j.val < (t.1.tail.zip ev).length := by simp [htl, he]; omega
      rw [rf_expF_some, rf_expF_some, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_eq_getElem hj1, List.getElem_zip]
      simp only [Option.map_some, Option.getD_some]
      have a2 : j.val < ev.length := by omega
      rw [List.getElem?_eq_getElem a2, List.getElem_tail]
      have a3 : j.val + 1 < t.1.length := by omega
      rw [List.getElem?_eq_getElem a3]
      simp
  have hb : ∀ l : ℕ, ev[l]?.getD 0 ≤ pad.length := by
    intro l
    by_cases hl : l < ev.length
    · rw [List.getElem?_eq_getElem hl]; exact hpad _ (List.getElem_mem hl)
    · rw [List.getElem?_eq_none (by omega)]; simp
  have hcoef : e (fmul T t.2 (fprod T ((t.1.tail.zip ev).map (fun p => fnat T (dfac pad p.1 p.2))))) =
      e t.2 * ((List.finRange (d + 1)).map
        (fun j => (((expF d t.1) (some j)).descFactorial (ev[j.val]?.getD 0) : K))).prod := by
    rw [hT.mul_eq _ _ ht2 (rf_fprod_lt hT _ (rf_map_lt _ _ (fun _ => rf_fnat_lt hT _))),
      rf_fprod hT _ (rf_map_lt _ _ (fun _ => rf_fnat_lt hT _)), List.map_map]
    congr 1
    rw [rf_zip_range' (d + 1) t.1.tail ev htl he, ← Fin.prod_univ_def]
    rw [show (∏ j : Fin (d + 1), (((expF d t.1) (some j)).descFactorial (ev[(j : ℕ)]?.getD 0) : K)) =
        ∏ j : Fin (d + 1), (((t.1[(j : ℕ) + 1]?.getD 0).descFactorial (ev[(j : ℕ)]?.getD 0) : K)) from
      Finset.prod_congr rfl (fun j _ => by simp [expF])]
    rw [Fin.prod_univ_eq_prod_range
      (fun l => (((t.1[l + 1]?.getD 0).descFactorial (ev[l]?.getD 0) : K))) (d + 1),
      rf_list_prod_range]
    apply Finset.prod_congr rfl
    intro l _
    simp only [Function.comp]
    rw [rf_fnat hT, rf_dfac _ _ (hb l)]
    simp [List.getElem?_tail]
  unfold rf_pderivs
  rw [rf_fold_monomial ev _ (List.nodup_finRange _), hexp, hcoef]

theorem rf_derivE_spec (hT : Rep T K e) (pad : List Unit) (ev : List ℕ) (he : ev.length = d + 1)
    (G : List (List ℕ × ℕ)) (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ t.2 < tq T)
    (hpad : ∀ l ∈ ev, l ≤ pad.length) :
    termsPoly e d (derivE pad T ev G) = rf_pderivs d ev (termsPoly e d G) ∧
    ∀ t ∈ derivE pad T ev G, t.1.length = d + 2 ∧ t.2 < tq T ∧
      ∃ s ∈ G, ∀ i : ℕ, t.1[i]?.getD 0 ≤ s.1[i]?.getD 0 := by
  constructor
  · unfold termsPoly derivE
    rw [List.map_map, rf_pderivs_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact rf_derivE_term hT pad ev he t (hG t ht).1 (hG t ht).2 hpad
  · intro t' ht'
    unfold derivE at ht'
    rw [List.mem_map] at ht'
    obtain ⟨t, htG, rfl⟩ := ht'
    have ht := (hG t htG).1
    refine ⟨by simp [ht, he], rf_derivE_lbl_lt hT pad ev t (hG t htG).2, t, htG, ?_⟩
    intro i
    cases i with
    | zero =>
      have e0 : t.1.head?.getD 0 = t.1[0]?.getD 0 := by cases t.1 <;> simp
      simp [e0]
    | succ k =>
      simp only [List.getElem?_cons_succ, List.getElem?_map]
      cases h : (t.1.tail.zip ev)[k]? with
      | none => simp
      | some p =>
        have h2 := List.getElem?_zip_eq_some.mp h
        have h3 : t.1[k + 1]? = some p.1 := by rw [← h2.1, List.getElem?_tail]
        simp [h3]

end

end RSC
end

section
namespace RSC
open Polynomial

theorem rf_first_order {R S σ : Type*} [CommSemiring R] [CommRing S] [DecidableEq σ]
    (g : R →+* S) (φ : σ → S) (j : σ) (δ : S) (hδ : δ * δ = 0) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ g (Function.update φ j (φ j + δ)) p =
      MvPolynomial.eval₂ g φ p + δ * MvPolynomial.eval₂ g φ (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.pderiv_C]
  | add p r hp hr =>
    rw [MvPolynomial.eval₂_add, hp, hr, map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]; ring
  | mul_X p n hp =>
    rw [MvPolynomial.eval₂_mul, hp, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul]
    by_cases h : n = j
    · subst h
      simp only [Function.update_self, MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      linear_combination (MvPolynomial.eval₂ g φ (MvPolynomial.pderiv n p)) * hδ
    · simp only [Function.update_of_ne h, MvPolynomial.pderiv_X_of_ne h, mul_zero, add_zero,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      ring

theorem rf_taylor_hasse {R : Type*} [CommRing R] (a : R) (l : ℕ) (P : R[X]) :
    taylor a (hasseDeriv l P) = hasseDeriv l (taylor a P) := by
  ext n
  rw [taylor_coeff, hasseDeriv_coeff, taylor_coeff]
  have h := congrArg (fun L => L P) (hasseDeriv_comp (R := R) n l)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h, nsmul_eq_mul, eval_mul, eval_natCast, add_comm n l, Nat.choose_symm_add]

theorem rf_taylor_spec {K : Type} [Field K] {d : ℕ} (Gp : DPoly K d) (P : K[X]) (a : K) :
    taylor a (dspec Gp P) =
      MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
        Option.elim v (X + C a) (fun l => hasseDeriv (l : ℕ) (taylor a P))) Gp := by
  unfold dspec
  change (taylorAlgHom a).toRingHom (MvPolynomial.eval₂Hom _ _ Gp) = _
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  congr 1
  · ext c; simp
  · funext v
    cases v with
    | none => simp
    | some l => simp [rf_taylor_hasse]

theorem rf_mk_eq_zero {K : Type} [Field K] {N : ℕ} (p : K[X]) (h : ∀ n < N, p.coeff n = 0) :
    Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ N}) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (X_pow_dvd_iff.mpr h))

theorem rf_coeff_of_mk_eq_zero {K : Type} [Field K] {N : ℕ} (p : K[X])
    (h : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ N}) p = 0) : ∀ n < N, p.coeff n = 0 :=
  X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))

theorem rf_coeff_step {K : Type} [Field K] {d : ℕ} (Gp : MvPolynomial (Option (Fin (d + 1))) K)
    (j : Fin (d + 1)) (a' : K) (F F' : K[X]) (i : ℕ) (hji : (j : ℕ) < i)
    (hF' : ∀ s, F'.coeff s = if s < i then F.coeff s else 0)
    (hvars : ∀ l : Fin (d + 1), j < l → some l ∉ Gp.vars)
    (hzero : MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
        Option.elim v (X + C a') (fun l => hasseDeriv (l : ℕ) F)) Gp = 0) :
    (MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
        Option.elim v (X + C a') (fun l => hasseDeriv (l : ℕ) F')) Gp).coeff (i - j) +
      ((i.choose j : K) * F.coeff i) *
        MvPolynomial.eval (fun v : Option (Fin (d + 1)) => Option.elim v a' (fun l => F.coeff l))
          (MvPolynomial.pderiv (some j) Gp) = 0 := by
  classical
  set N := i - (j : ℕ) + 1 with hN
  set mk := Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ N}) with hmk
  set c := (i.choose j : K) * F.coeff i with hc
  set φF : Option (Fin (d + 1)) → K[X] :=
    fun v => Option.elim v (X + C a') (fun l => hasseDeriv (l : ℕ) F) with hφF
  set φF' : Option (Fin (d + 1)) → K[X] :=
    fun v => Option.elim v (X + C a') (fun l => hasseDeriv (l : ℕ) F') with hφF'
  set φ2 : Option (Fin (d + 1)) → K[X] :=
    fun v => Option.elim v (X + C a') (fun l => if l ≤ j then hasseDeriv (l : ℕ) F' else C (F.coeff l))
    with hφ2
  set δ := mk (C c * X ^ (i - (j : ℕ))) with hδdef
  have hδ : δ * δ = 0 := by
    rw [hδdef, ← map_mul]
    apply rf_mk_eq_zero
    intro n hn
    have : C c * X ^ (i - (j : ℕ)) * (C c * X ^ (i - (j : ℕ))) =
        C (c * c) * X ^ (i - (j : ℕ) + (i - (j : ℕ))) := by
      rw [show C (c * c) = C c * C c from C_mul, pow_add]; ring
    rw [this, coeff_C_mul_X_pow]
    rw [if_neg (by omega)]
  have hA : ∀ v ∈ Gp.vars, mk (φF v) = Function.update (fun v => mk (φ2 v)) (some j)
      (mk (φ2 (some j)) + δ) v := by
    intro v hv
    cases v with
    | none =>
      rw [Function.update_of_ne (by simp)]
      rfl
    | some l =>
      rcases lt_trichotomy l j with hl | hl | hl
      · rw [Function.update_of_ne (by simp [hl.ne])]
        simp only [hφF, hφ2, Option.elim, if_pos hl.le]
        rw [hmk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
        intro n hn
        rw [coeff_sub, hasseDeriv_coeff, hasseDeriv_coeff, hF', if_pos]
        · ring
        · have : (l : ℕ) < j := hl
          omega
      · subst hl
        rw [Function.update_self, hδdef, ← map_add]
        simp only [hφF, hφ2, Option.elim, if_pos le_rfl]
        rw [hmk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
        intro n hn
        rw [coeff_sub, coeff_add, hasseDeriv_coeff, hasseDeriv_coeff, hF', coeff_C_mul_X_pow]
        by_cases hn2 : n + (l : ℕ) < i
        · rw [if_pos hn2, if_neg (by omega)]; ring
        · have hni : n = i - l := by omega
          rw [if_neg hn2, if_pos hni, hc, hni, Nat.sub_add_cancel hji.le]
          ring
      · exact absurd hv (hvars l hl)
  have h1 : mk (MvPolynomial.eval₂ C φF Gp) = 0 := by
    rw [show MvPolynomial.eval₂ C φF Gp = 0 from hzero, map_zero]
  have hmap : ∀ (φ : Option (Fin (d + 1)) → K[X]) (p : MvPolynomial (Option (Fin (d + 1))) K),
      mk (MvPolynomial.eval₂ C φ p) = MvPolynomial.eval₂ (mk.comp C) (fun v => mk (φ v)) p := by
    intro φ p
    rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.map_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  rw [hmap] at h1
  have h3 : MvPolynomial.eval₂ (mk.comp C) (fun v => mk (φF v)) Gp =
      MvPolynomial.eval₂ (mk.comp C) (Function.update (fun v => mk (φ2 v)) (some j)
        (mk (φ2 (some j)) + δ)) Gp := by
    rw [← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom]
    exact MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => hA v hv) rfl
  rw [h3, rf_first_order (mk.comp C) (fun v => mk (φ2 v)) (some j) δ hδ Gp, ← hmap, ← hmap,
    hδdef, ← map_mul, ← map_add] at h1
  have h4 := rf_coeff_of_mk_eq_zero _ h1 (i - (j : ℕ)) (by omega)
  have hA2 : MvPolynomial.eval₂ C φ2 Gp = MvPolynomial.eval₂ C φF' Gp := by
    rw [← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom]
    refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
    cases v with
    | none => rfl
    | some l =>
      by_cases hl : l ≤ j
      · simp only [hφ2, hφF', Option.elim, if_pos hl]
      · exact absurd hv (hvars l (lt_of_not_ge hl))
  have hB : (MvPolynomial.eval₂ C φ2 (MvPolynomial.pderiv (some j) Gp)).coeff 0 =
      MvPolynomial.eval (fun v : Option (Fin (d + 1)) => Option.elim v a' (fun l => F.coeff l))
        (MvPolynomial.pderiv (some j) Gp) := by
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, ← MvPolynomial.coe_eval₂Hom,
      MvPolynomial.map_eval₂Hom, MvPolynomial.eval]
    have e1 : (evalRingHom (0 : K)).comp C = RingHom.id K := by ext x; simp
    have e2 : (fun v => (evalRingHom (0 : K)) (φ2 v)) =
        (fun v : Option (Fin (d + 1)) => Option.elim v a' (fun l => F.coeff l)) := by
      funext v
      cases v with
      | none => simp [hφ2]
      | some l =>
        by_cases hl : l ≤ j
        · simp only [hφ2, Option.elim, if_pos hl, coe_evalRingHom]
          rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, hF', if_pos]
          · simp
          · have : (l : ℕ) ≤ j := hl
            omega
        · simp [hφ2, hl]
    rw [e1, e2]
  rw [coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hB, hA2] at h4
  exact h4

theorem rf_filter_gt (j K : ℕ) :
    (List.range K).filter (fun i => decide (j < i)) = List.range' (j + 1) (K - (j + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : j < K
    · rw [show K + 1 - (j + 1) = K - (j + 1) + 1 by omega, List.range'_concat]
      simp [h]
    · rw [show K + 1 - (j + 1) = K - (j + 1) by omega]; simp [h]

theorem rf_taylor_inv {K : Type} [Field K] (P : K[X]) (a : K) (N : ℕ) (hP : P.natDegree < N)
    (s : ℕ) :
    ∑ i ∈ Finset.range N, (taylor a P).coeff i * (i.choose s : K) * (-a) ^ (i - s) = P.coeff s := by
  set F := taylor a P with hF
  have hFd : F.natDegree < N := by rw [hF, natDegree_taylor]; exact hP
  have hPF : P = taylor (-a) F := by rw [hF, taylor_taylor, neg_add_cancel, taylor_zero]
  set h : ℕ → K := fun i => F.coeff i * (i.choose s : K) * (-a) ^ (i - s) with hh
  have e1 : ∑ i ∈ Finset.range (s + N), h i = ∑ i ∈ Finset.range N, h i := by
    rw [add_comm, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range s, h (N + x) = 0 := by
      apply Finset.sum_eq_zero; intro x _
      simp only [hh]; rw [coeff_eq_zero_of_natDegree_lt (by omega)]; ring
    rw [this, add_zero]
  have e2 : ∑ i ∈ Finset.range (s + N), h i = ∑ m ∈ Finset.range N, h (s + m) := by
    rw [Finset.sum_range_add]
    have : ∑ x ∈ Finset.range s, h x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.mem_range] at hx
      simp only [hh]; rw [Nat.choose_eq_zero_of_lt hx]; simp
    rw [this, zero_add]
  show ∑ i ∈ Finset.range N, h i = P.coeff s
  rw [← e1, e2, hPF, taylor_coeff,
    eval_eq_sum_range' (lt_of_le_of_lt (natDegree_hasseDeriv_le F s)
      (lt_of_le_of_lt (Nat.sub_le _ _) hFd))]
  apply Finset.sum_congr rfl
  intro m _
  simp only [hh, hasseDeriv_coeff]
  rw [add_comm m s, Nat.add_sub_cancel_left]
  ring

theorem rf_pderivs_unitV_fold {K : Type} [Field K] {d : ℕ} (j : Fin (d + 1)) :
    ∀ (l : List (Fin (d + 1))), l.Nodup → ∀ Q : DPoly K d,
      l.foldl (fun G k => (⇑(MvPolynomial.pderiv (R := K) (some k)))^[(unitV d j)[k.val]?.getD 0] G) Q =
        if j ∈ l then MvPolynomial.pderiv (some j) Q else Q := by
  have hu : ∀ k : Fin (d + 1), (unitV d j)[k.val]?.getD 0 = if k = j then 1 else 0 := by
    intro k
    unfold unitV
    rw [rf_get_map_range _ _ _ _ k.isLt]
    simp [Fin.ext_iff]
  intro l
  induction l with
  | nil => intro _ Q; simp
  | cons k l ih =>
    intro hnd Q
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2, hu]
    by_cases hk : k = j
    · subst hk
      simp [hnd.1]
    · have : j ∈ k :: l ↔ j ∈ l := by simp [Ne.symm hk]
      simp [hk, this]

theorem rf_pderivs_unitV {K : Type} [Field K] {d : ℕ} (j : Fin (d + 1)) (Q : DPoly K d) :
    rf_pderivs d (unitV d j) Q = MvPolynomial.pderiv (some j) Q := by
  unfold rf_pderivs
  rw [rf_pderivs_unitV_fold j _ (List.nodup_finRange _)]
  simp

end RSC
end

section
namespace RSC
open Polynomial

noncomputable def rf_lab {K : Type} [Field K] (T : TF) (e : ℕ → K) (x : K) : ℕ := by
  classical
  exact if h : ∃ a, a < tq T ∧ e a = x then Classical.choose h else 0

theorem rf_take_range (n m : ℕ) (h : m ≤ n) : (List.range n).take m = List.range m := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp

theorem rf_polyL_coeff {K : Type} [Field K] (e : ℕ → K) (z : ℕ) (hz : e z = 0) (cv : List ℕ)
    (n : ℕ) : (polyL e cv).coeff n = e (cv[n]?.getD z) := by
  unfold polyL
  rw [finsetSum_coeff]
  by_cases h : n < cv.length
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp [coeff_monomial, List.getElem?_eq_getElem h]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h'; apply hb; ext; exact h'
    · simp
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.getD_none, hz]
    apply Finset.sum_eq_zero
    intro b _
    rw [coeff_monomial, if_neg]
    intro h'; have := b.isLt; omega

section
variable {K : Type} [Field K] {T : TF} {e : ℕ → K}

theorem rf_lab_spec (hT : Rep T K e) (x : K) : rf_lab T e x < tq T ∧ e (rf_lab T e x) = x := by
  unfold rf_lab
  rw [dif_pos (hT.surj x)]
  exact Classical.choose_spec (hT.surj x)

theorem rf_Ex_exists (hT : Rep T K e) (f : List ℕ) (hf : ∀ x ∈ f, x < tq T) :
    ∃ F : K[X], rf_Ex T e f F :=
  ⟨polyL e f, hf, fun s => (rf_polyL_coeff e (tz T) hT.z_eq f s).symm⟩

theorem rf_final (hT : Rep T K e) (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) {a : ℕ}
    (ha : a < tq T) (P : K[X]) (hP : P.natDegree < k) (fL : List ℕ)
    (hfL : ∀ i < k, fL[i]?.getD (tz T) < tq T ∧
      e (fL[i]?.getD (tz T)) = (taylor (e a) P).coeff i) :
    polyL e ((rng pad k).map (fun s => fsum T ((rng pad k).map (fun i =>
        fmul T (fmul T (fL[i]?.getD (tz T)) (fchs pad T i s)) (fpow pad T (fneg T a) (i - s)))))) =
      P := by
  have hna := hT.neg_lt a ha
  rw [rf_rng hk]
  ext n
  rw [rf_polyL_coeff e (tz T) hT.z_eq]
  by_cases hn : n < k
  · have hin : ∀ y ∈ (List.range k).map (fun i => fmul T (fmul T (fL[i]?.getD (tz T))
        (fchs pad T i n)) (fpow pad T (fneg T a) (i - n))), y < tq T := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact hT.mul_lt _ _ (hT.mul_lt _ _ (hfL i (List.mem_range.mp hi)).1 (rf_fchs_lt hT _ _ _))
        (rf_fpow_lt hT hna _ _)
    rw [rf_get_map_range _ _ _ _ hn, rf_fsum hT _ hin, List.map_map, rf_list_sum_range,
      ← rf_taylor_inv P (e a) k hP n]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [Function.comp]
    have h1 := hfL i hi
    rw [hT.mul_eq _ _ (hT.mul_lt _ _ h1.1 (rf_fchs_lt hT _ _ _)) (rf_fpow_lt hT hna _ _),
      hT.mul_eq _ _ h1.1 (rf_fchs_lt hT _ _ _), rf_fchs hT _ _ (by omega),
      rf_fpow hT hna (by omega), hT.neg_eq _ ha, h1.2]
  · rw [List.getElem?_eq_none (by simp; omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [hT.z_eq]

theorem rf_unitV_le (pad : List Unit) (d j : ℕ) (h : 1 ≤ pad.length) :
    ∀ l ∈ unitV d j, l ≤ pad.length := by
  intro l hl
  unfold unitV at hl
  rw [List.mem_map] at hl
  obtain ⟨x, _, rfl⟩ := hl
  split_ifs <;> omega

theorem rf_derivE_bound (hT : Rep T K e) (pad : List Unit) {d : ℕ} (ev : List ℕ)
    (he : ev.length = d + 1) (hev : ∀ l ∈ ev, l ≤ pad.length) (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ t.2 < tq T ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length) :
    ∀ t ∈ derivE pad T ev G, t.1.length = d + 2 ∧ t.2 < tq T ∧
      ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length := by
  have hU := rf_derivE_spec hT pad ev he G (fun t ht => ⟨(hG t ht).1, (hG t ht).2.1⟩) hev
  intro t ht
  obtain ⟨h1, h2, s, hs, hle⟩ := hU.2 t ht
  exact ⟨h1, h2, fun i => (hle i).trans ((hG s hs).2.2 i)⟩

theorem rf_liftC_shape (hT : Rep T K e) (pad : List Unit) {d k : ℕ} (hkpad : k ≤ pad.length)
    (hdpad : d + 1 ≤ pad.length) (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ t.2 < tq T ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length)
    (j : ℕ) {a : ℕ} (ha : a < tq T) (β : List ℕ) (hβl : β.length = d + 1)
    (hβlt : ∀ x ∈ β, x < tq T) :
    (liftC pad T d k G j a β).length = k ∧ ∀ x ∈ liftC pad T d k G j a β, x < tq T := by
  have hUb := rf_derivE_bound hT pad (unitV d j) (by simp [unitV])
    (rf_unitV_le pad d j (by omega)) G hG
  have hbe := (rf_evalAt hT _ hUb ha hβl hβlt).1
  set bl := evalAt pad T (derivE pad T (unitV d j) G) a β with hbl
  have hfold : ∀ (l : List ℕ), (∀ i ∈ l, i + 1 ≤ pad.length) → ∀ (f0 : List ℕ),
      (∀ x ∈ f0, x < tq T) → ∀ x ∈ l.foldl (fun f i =>
        f ++ [fmul T (fneg T ((evalTrunc pad T d (i - j + 1) a f G)[i - j]?.getD (tz T)))
          (finv T (fmul T bl (fchs pad T i j)))]) f0, x < tq T := by
    intro l
    induction l with
    | nil => intro _ f0 hf0; simpa using hf0
    | cons i l ih =>
      intro hl f0 hf0
      rw [List.foldl_cons]
      apply ih (fun i' hi' => hl i' (List.mem_cons_of_mem _ hi'))
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hf0 x hx
      · rw [List.mem_singleton] at hx
        subst hx
        obtain ⟨F0, hF0⟩ := rf_Ex_exists hT f0 hf0
        have hi := hl i List.mem_cons_self
        have hrep := rf_evalTrunc hT (L := i - j + 1) (by omega) hdpad ha hF0 G hG
        exact hT.mul_lt _ _ (hT.neg_lt _ (rf_getD_lt hT hrep.2.1 _))
          (hT.inv_lt _ (hT.mul_lt _ _ hbe (rf_fchs_lt hT _ _ _)))
  have hf := hfold ((rng pad k).filter (fun i => decide (j < i))) (by
      intro i hi
      rw [List.mem_filter, rf_rng hkpad, List.mem_range] at hi
      omega) (β.take (j + 1)) (fun x hx => hβlt x (List.mem_of_mem_take hx))
  dsimp only [liftC]
  refine ⟨by rw [rf_rng hkpad]; simp, ?_⟩
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  apply rf_fsum_lt hT
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  exact hT.mul_lt _ _ (hT.mul_lt _ _ (rf_getD_lt hT hf _) (rf_fchs_lt hT _ _ _))
    (rf_fpow_lt hT (hT.neg_lt _ ha) _ _)

theorem rf_lift_correct (hT : Rep T K e) (pad : List Unit) {d k : ℕ}
    (hkpad : k ≤ pad.length) (hdpad : d + 1 ≤ pad.length) (hkc : k < ringChar K)
    (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ t.2 < tq T ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length)
    (j : Fin (d + 1)) {a : ℕ} (ha : a < tq T) (P : K[X]) (hP : P.natDegree < k)
    (β : List ℕ) (hβl : β.length = d + 1) (hβlt : ∀ x ∈ β, x < tq T)
    (hβ : ∀ l < d + 1, e (β[l]?.getD 0) = (taylor (e a) P).coeff l)
    (hvars : ∀ l : Fin (d + 1), j < l → some l ∉ (termsPoly e d G).vars)
    (hb : MvPolynomial.eval (fun v : Option (Fin (d + 1)) =>
        Option.elim v (e a) (fun l => (taylor (e a) P).coeff l))
      (MvPolynomial.pderiv (some j) (termsPoly e d G)) ≠ 0)
    (hsol : dspec (termsPoly e d G) P = 0) :
    polyL e (liftC pad T d k G j a β) = P := by
  set Gp := termsPoly e d G with hGp
  set F := taylor (e a) P with hF
  set fv : ℕ → ℕ := fun s => rf_lab T e (F.coeff s) with hfv
  have hfv1 : ∀ s, fv s < tq T := fun s => (rf_lab_spec hT _).1
  have hfv2 : ∀ s, e (fv s) = F.coeff s := fun s => (rf_lab_spec hT _).2
  have hβeq : β = (List.range (d + 1)).map fv := by
    apply List.ext_getElem (by simp [hβl])
    intro l h1 h2
    have hl : l < d + 1 := by omega
    rw [List.getElem_map, List.getElem_range]
    apply hT.inj _ _ (hβlt _ (List.getElem_mem h1)) (hfv1 l)
    rw [hfv2, ← hβ l hl, List.getElem?_eq_getElem h1, Option.getD_some]
  have hU := rf_derivE_spec hT pad (unitV d j) (by simp [unitV]) G
    (fun t ht => ⟨(hG t ht).1, (hG t ht).2.1⟩) (rf_unitV_le pad d j (by omega))
  have hUb := rf_derivE_bound hT pad (unitV d j) (by simp [unitV])
    (rf_unitV_le pad d j (by omega)) G hG
  set pt : Option (Fin (d + 1)) → K := fun v => Option.elim v (e a) (fun l => F.coeff l)
    with hpt
  have hbe := rf_evalAt hT _ hUb ha hβl hβlt
  have hbcast : e (evalAt pad T (derivE pad T (unitV d j) G) a β) =
      MvPolynomial.eval pt (MvPolynomial.pderiv (some j) Gp) := by
    rw [hbe.2, hU.1, rf_pderivs_unitV]
    have hfun : (fun v : Option (Fin (d + 1)) =>
        Option.elim v (e a) (fun l => e (β[(l : ℕ)]?.getD 0))) = pt := by
      funext v
      cases v with
      | none => rfl
      | some l => simp only [Option.elim, hpt]; rw [hβ l l.isLt]
    rw [hfun]
  have hzero : MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
      Option.elim v (X + C (e a)) (fun l => hasseDeriv (l : ℕ) F)) Gp = 0 := by
    rw [hF, ← rf_taylor_spec, hsol, map_zero]
  set bl := evalAt pad T (derivE pad T (unitV d j) G) a β with hbl
  have hstep : ∀ i : ℕ, (j : ℕ) < i → i < k →
      ((List.range i).map fv) ++ [fmul T (fneg T ((evalTrunc pad T d (i - j + 1) a
        ((List.range i).map fv) G)[i - j]?.getD (tz T)))
        (finv T (fmul T bl (fchs pad T i j)))] = (List.range (i + 1)).map fv := by
    intro i hji hik
    rw [List.range_succ, List.map_append, List.map_singleton]
    congr 2
    set F' : K[X] := ∑ s ∈ Finset.range i, monomial s (F.coeff s) with hF'
    have hF'c : ∀ s, F'.coeff s = if s < i then F.coeff s else 0 := by
      intro s
      rw [hF', finsetSum_coeff]
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq' (Finset.range i) s (fun x => F.coeff x)]
      simp
    have hEx : rf_Ex T e ((List.range i).map fv) F' := by
      refine ⟨rf_map_lt _ _ hfv1, fun s => ?_⟩
      rw [hF'c]
      by_cases hs : s < i
      · rw [if_pos hs, rf_get_map_range _ _ _ _ hs, hfv2]
      · rw [if_neg hs, List.getElem?_eq_none (by simp; omega)]; simp [hT.z_eq]
    have hrep := rf_evalTrunc hT (L := i - j + 1) (by omega) hdpad ha hEx G hG
    have hc := hrep.2.2 (i - j) (by omega)
    have hstepc := rf_coeff_step Gp j (e a) F F' i hji hF'c hvars hzero
    have hC := rf_choose_ne_zero (K := K) i j hji.le (by omega)
    have hjpad : (j : ℕ) ≤ pad.length := by have := j.isLt; omega
    have hcc_lt := rf_getD_lt hT hrep.2.1 (i - j)
    generalize (evalTrunc pad T d (i - j + 1) a ((List.range i).map fv) G)[i - j]?.getD (tz T)
      = cc at hc hcc_lt
    have hch := rf_fchs_lt hT pad i j
    have hbl : bl < tq T := hbe.1
    have hden := hT.mul_lt _ _ hbl hch
    have hx : e (fmul T (fneg T cc) (finv T (fmul T bl (fchs pad T i j)))) = F.coeff i := by
      rw [hT.mul_eq _ _ (hT.neg_lt _ hcc_lt) (hT.inv_lt _ hden), hT.neg_eq _ hcc_lt,
        hT.inv_eq _ hden, hT.mul_eq _ _ hbl hch, hbcast, rf_fchs hT _ _ hjpad, hc]
      have h2 : (MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
          Option.elim v (X + C (e a)) (fun l => hasseDeriv (l : ℕ) F')) Gp).coeff (i - j) =
          -((i.choose j : K) * F.coeff i * MvPolynomial.eval pt (MvPolynomial.pderiv (some j) Gp)) := by
        linear_combination hstepc
      rw [h2, neg_neg]
      field_simp
    apply hT.inj _ _ (hT.mul_lt _ _ (hT.neg_lt _ hcc_lt) (hT.inv_lt _ hden)) (hfv1 i)
    rw [hx, hfv2]
  have hloop : ∀ m : ℕ, (∀ i, (j : ℕ) + 1 ≤ i → i < (j : ℕ) + 1 + m → i < k) →
      (List.range' ((j : ℕ) + 1) m).foldl (fun f i => f ++ [fmul T (fneg T
        ((evalTrunc pad T d (i - j + 1) a f G)[i - j]?.getD (tz T)))
        (finv T (fmul T bl (fchs pad T i j)))]) ((List.range ((j : ℕ) + 1)).map fv) =
        (List.range ((j : ℕ) + 1 + m)).map fv := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range'_concat, List.foldl_append, ih (fun i h1 h2 => hm i h1 (by omega)),
        List.foldl_cons, List.foldl_nil, one_mul]
      rw [hstep _ (by omega) (hm _ (by omega) (by omega))]
      congr 2
  have key : ∀ i < k, ((((rng pad k).filter (fun i => decide ((j : ℕ) < i))).foldl
      (fun f i => f ++ [fmul T (fneg T ((evalTrunc pad T d (i - j + 1) a f G)[i - j]?.getD (tz T)))
        (finv T (fmul T bl (fchs pad T i j)))]) (β.take ((j : ℕ) + 1)))[i]?.getD (tz T) =
          fv i) := by
    intro i hi
    have hjd : (j : ℕ) + 1 ≤ d + 1 := by have := j.isLt; omega
    rw [rf_rng hkpad, rf_filter_gt,
      show β.take ((j : ℕ) + 1) = (List.range ((j : ℕ) + 1)).map fv by
        rw [hβeq, ← List.map_take, rf_take_range _ _ hjd],
      hloop _ (fun i h1 h2 => by omega)]
    exact rf_get_map_range _ _ _ _ (by omega)
  dsimp only [liftC]
  exact rf_final hT pad k hkpad ha P hP _ (fun i hi => by rw [key i hi]; exact ⟨hfv1 i, hfv2 i⟩)

end

end RSC
end

section
namespace RSC
open Polynomial RSListDecoding

section General
variable {R : Type*} [CommSemiring R] {σ : Type*}

theorem rf_mem_support_pderiv {i : σ} {p : MvPolynomial σ R} {m : σ →₀ ℕ}
    (h : m ∈ (MvPolynomial.pderiv i p).support) : m + Finsupp.single i 1 ∈ p.support := by
  rw [MvPolynomial.mem_support_iff] at h ⊢
  rw [MvPolynomial.coeff_pderiv] at h
  intro h0; apply h; rw [h0, zero_mul]

theorem rf_pderiv_comm (i j : σ) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  ext m
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [add_assoc m (Finsupp.single i 1), add_comm (Finsupp.single i 1) (Finsupp.single j 1),
      ← add_assoc]
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hij, if_neg (Ne.symm hij),
      add_zero]
    ring

theorem rf_mem_support_iterate {i : σ} (k : ℕ) {p : MvPolynomial σ R} {m : σ →₀ ℕ}
    (h : m ∈ ((⇑(MvPolynomial.pderiv (R := R) i))^[k] p).support) :
    m + k • Finsupp.single i 1 ∈ p.support := by
  induction k generalizing m with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    have := ih (rf_mem_support_pderiv h)
    convert this using 1
    rw [succ_nsmul]; abel

end General

variable {K : Type} [Field K] {d : ℕ}

noncomputable def rf_step (f : Fin (d + 1) → ℕ) (G : MvPolynomial (Option (Fin (d + 1))) K)
    (j : Fin (d + 1)) : MvPolynomial (Option (Fin (d + 1))) K :=
  (⇑(MvPolynomial.pderiv (R := K) (some j)))^[f j] G

theorem rf_pderivs_eq' (e : List ℕ) (Q : MvPolynomial (Option (Fin (d + 1))) K) :
    rf_pderivs d e Q = (List.finRange (d + 1)).foldl (rf_step (fun j => e[j.val]?.getD 0)) Q := rfl

theorem rf_mem_support_foldl (f : Fin (d + 1) → ℕ) (L : List (Fin (d + 1)))
    (G : MvPolynomial (Option (Fin (d + 1))) K) {m : Option (Fin (d + 1)) →₀ ℕ}
    (h : m ∈ (L.foldl (rf_step f) G).support) :
    m + (L.map (fun j => f j • Finsupp.single (some j) 1)).sum ∈ G.support := by
  induction L generalizing G m with
  | nil => simpa using h
  | cons a L ih =>
    simp only [List.foldl_cons] at h
    have h1 := ih _ h
    have h2 := rf_mem_support_iterate (f a) h1
    simp only [List.map_cons, List.sum_cons]
    convert h2 using 1; abel

theorem rf_pderiv_foldl (i : Option (Fin (d + 1))) (f : Fin (d + 1) → ℕ) (L : List (Fin (d + 1)))
    (G : MvPolynomial (Option (Fin (d + 1))) K) :
    MvPolynomial.pderiv i (L.foldl (rf_step f) G) = L.foldl (rf_step f) (MvPolynomial.pderiv i G) := by
  induction L generalizing G with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    unfold rf_step
    have hc : Function.Commute (⇑(MvPolynomial.pderiv (R := K) i))
        (⇑(MvPolynomial.pderiv (R := K) (some a))) := fun p => rf_pderiv_comm i (some a) p
    exact hc.iterate_right (f a) G

theorem rf_foldl_congr (f g : Fin (d + 1) → ℕ) (L : List (Fin (d + 1)))
    (h : ∀ x ∈ L, f x = g x) (G : MvPolynomial (Option (Fin (d + 1))) K) :
    L.foldl (rf_step f) G = L.foldl (rf_step g) G := by
  induction L generalizing G with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons]
    rw [show rf_step f G a = rf_step g G a by unfold rf_step; rw [h a (by simp)]]
    exact ih (fun x hx => h x (by simp [hx])) _

theorem rf_foldl_zero (L : List (Fin (d + 1))) (G : MvPolynomial (Option (Fin (d + 1))) K) :
    L.foldl (rf_step (fun _ => 0)) G = G := by
  induction L generalizing G with
  | nil => rfl
  | cons a L ih => simp only [List.foldl_cons]; rw [show rf_step (fun _ => 0) G a = G from rfl, ih]

theorem rf_foldl_bump (f : Fin (d + 1) → ℕ) (j : Fin (d + 1)) (L : List (Fin (d + 1)))
    (hL : L.Nodup) (hj : j ∈ L) (G : MvPolynomial (Option (Fin (d + 1))) K) :
    L.foldl (rf_step (Function.update f j (f j + 1))) G =
      L.foldl (rf_step f) (MvPolynomial.pderiv (some j) G) := by
  induction L generalizing G with
  | nil => simp at hj
  | cons a L ih =>
    simp only [List.foldl_cons]
    obtain ⟨haL, hL'⟩ := List.nodup_cons.mp hL
    by_cases ha : a = j
    · subst ha
      have e1 : rf_step (Function.update f a (f a + 1)) G a =
          rf_step f (MvPolynomial.pderiv (some a) G) a := by
        simp [rf_step, Function.iterate_succ_apply]
      rw [e1]
      apply rf_foldl_congr
      intro x hx
      have : x ≠ a := fun h => haL (h ▸ hx)
      simp [Function.update_of_ne this]
    · have hjL : j ∈ L := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h.symm ha
        · exact h
      have e1 : rf_step (Function.update f j (f j + 1)) G a = rf_step f G a := by
        simp [rf_step, Function.update_of_ne ha]
      rw [e1, ih hL' hjL]
      congr 1
      unfold rf_step
      have hc : Function.Commute (⇑(MvPolynomial.pderiv (R := K) (some j)))
          (⇑(MvPolynomial.pderiv (R := K) (some a))) :=
        fun p => rf_pderiv_comm (some j) (some a) p
      exact hc.iterate_right (f a) G

theorem rf_getD_set (e : List ℕ) (he : e.length = d + 1) (j : Fin (d + 1)) :
    (fun l : Fin (d + 1) => (e.set j.val (e[j.val]?.getD 0 + 1))[l.val]?.getD 0) =
      Function.update (fun l : Fin (d + 1) => e[l.val]?.getD 0) j (e[j.val]?.getD 0 + 1) := by
  funext l
  by_cases hl : l = j
  · subst hl
    simp [he, Fin.is_le]
  · have : j.val ≠ l.val := fun h => hl (Fin.ext h).symm
    simp [this, Function.update_of_ne hl]

theorem rf_pderiv_pderivs (e : List ℕ) (he : e.length = d + 1) (j : Fin (d + 1))
    (Q : MvPolynomial (Option (Fin (d + 1))) K) :
    MvPolynomial.pderiv (some j) (rf_pderivs d e Q) =
      rf_pderivs d (e.set j.val (e[j.val]?.getD 0 + 1)) Q := by
  rw [rf_pderivs_eq', rf_pderivs_eq', rf_pderiv_foldl, rf_getD_set e he j,
    rf_foldl_bump _ _ _ (List.nodup_finRange _) (List.mem_finRange _)]

theorem rf_pderivs_zero (Q : MvPolynomial (Option (Fin (d + 1))) K) :
    rf_pderivs d (List.replicate (d + 1) 0) Q = Q := by
  rw [rf_pderivs_eq']
  rw [rf_foldl_congr _ (fun _ => 0) _ (fun x _ => by simp [Fin.is_le])]
  exact rf_foldl_zero _ _

noncomputable def rf_shift (e : List ℕ) : Option (Fin (d + 1)) →₀ ℕ :=
  ((List.finRange (d + 1)).map (fun j => (e[j.val]?.getD 0) • Finsupp.single (some j) 1)).sum

theorem rf_shift_apply (e : List ℕ) (l : Fin (d + 1)) :
    (rf_shift (d := d) e) (some l) = e[l.val]?.getD 0 := by
  classical
  unfold rf_shift
  rw [← Fin.sum_univ_def, Finsupp.finsetSum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem rf_mem_support_pderivs (e : List ℕ) (Q : MvPolynomial (Option (Fin (d + 1))) K)
    {m : Option (Fin (d + 1)) →₀ ℕ} (h : m ∈ (rf_pderivs d e Q).support) :
    m + rf_shift e ∈ Q.support := by
  rw [rf_pderivs_eq'] at h
  exact rf_mem_support_foldl _ _ _ h

theorem rf_nonzero_valid (e : List ℕ) (Q : MvPolynomial (Option (Fin (d + 1))) K)
    (h : rf_pderivs d e Q ≠ 0) (l : Fin (d + 1)) : e[l.val]?.getD 0 ≤ Q.degreeOf (some l) := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have hm' := rf_mem_support_pderivs e Q (MvPolynomial.mem_support_iff.mpr hm)
  have := MvPolynomial.monomial_le_degreeOf (some l) hm'
  rw [Finsupp.add_apply, rf_shift_apply] at this
  omega

theorem rf_degreeOf_le (e : List ℕ) (Q : MvPolynomial (Option (Fin (d + 1))) K)
    {m : Option (Fin (d + 1)) →₀ ℕ} (h : m ∈ (rf_pderivs d e Q).support) (v : Option (Fin (d + 1))) :
    m v ≤ Q.degreeOf v := by
  have := MvPolynomial.monomial_le_degreeOf v (rf_mem_support_pderivs e Q h)
  rw [Finsupp.add_apply] at this
  omega

theorem rf_wtd_le (w : Option (Fin (d + 1)) → ℕ) (e : List ℕ)
    (Q : MvPolynomial (Option (Fin (d + 1))) K) :
    (rf_pderivs d e Q).weightedTotalDegree w ≤ Q.weightedTotalDegree w := by
  unfold MvPolynomial.weightedTotalDegree
  apply Finset.sup_le
  intro m hm
  have h1 := MvPolynomial.le_weightedTotalDegree w (rf_mem_support_pderivs e Q hm)
  rw [map_add] at h1
  exact le_trans (Nat.le_add_right _ _) h1

theorem rf_natDegree_var_le {r D : ℕ} (P : K[X]) (hP : P.natDegree ≤ D)
    (v : Option (Fin (r + 1))) :
    (match v with
      | none => Polynomial.X
      | some j => Polynomial.hasseDeriv (j : ℕ) P).natDegree ≤ jetWeight (r := r) D v := by
  cases v with
  | none => exact Polynomial.natDegree_X_le
  | some j =>
      exact (Polynomial.natDegree_hasseDeriv_le P j.val).trans
        (Nat.sub_le_sub_right hP j.val)

theorem rf_natDegree_dspec_le {r D : ℕ} (Q : DPoly K r) (P : K[X]) (hP : P.natDegree ≤ D) :
    (dspec Q P).natDegree ≤ Q.weightedTotalDegree (jetWeight (r := r) D) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Q]
  simp only [dspec, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le u.support
    (fun v => (match v with
      | none => Polynomial.X
      | some j => Polynomial.hasseDeriv (j : ℕ) P) ^ u v)).trans ?_
  calc
    ∑ v ∈ u.support,
        ((match v with
          | none => Polynomial.X
          | some j => Polynomial.hasseDeriv (j : ℕ) P) ^ u v).natDegree
        ≤ ∑ v ∈ u.support, u v * jetWeight (r := r) D v := by
          apply Finset.sum_le_sum
          intro v _
          exact Polynomial.natDegree_pow_le.trans
            (Nat.mul_le_mul_left (u v) (rf_natDegree_var_le P hP v))
    _ = Finsupp.weight (jetWeight (r := r) D) u := by
          rw [Finsupp.weight_apply]
          simp only [Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
    _ ≤ Q.weightedTotalDegree (jetWeight (r := r) D) :=
          MvPolynomial.le_weightedTotalDegree _ hu

theorem rf_X_only (G : DPoly K d) (hG : G ≠ 0)
    (hv : ∀ l : Fin (d + 1), some l ∉ G.vars) (P : K[X]) : dspec G P ≠ 0 := by
  have hsub : (↑G.vars : Set (Option (Fin (d + 1)))) ⊆
      Set.range (fun _ : Unit => (none : Option (Fin (d + 1)))) := by
    intro v hv'
    cases v with
    | none => exact ⟨(), rfl⟩
    | some l => exact absurd hv' (hv l)
  obtain ⟨p, hp⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range G _
    (Function.injective_of_subsingleton _) hsub
  have hp0 : p ≠ 0 := by
    rintro rfl; apply hG; rw [← hp, map_zero]
  unfold dspec
  rw [← hp, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  intro h0
  apply hp0
  apply (MvPolynomial.uniqueAlgEquiv K Unit).injective
  rw [map_zero]
  exact h0

theorem rf_eval_spec (H : DPoly K d) (P : K[X]) (a : K) :
    (dspec H P).eval a = MvPolynomial.eval (fun v : Option (Fin (d + 1)) =>
      Option.elim v a (fun l => (taylor a P).coeff l)) H := by
  unfold dspec
  rw [MvPolynomial.coe_eval₂Hom, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  have h1 : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id K := by
    ext x; simp
  rw [h1]
  show MvPolynomial.eval₂ _ _ H = MvPolynomial.eval₂ _ _ H
  congr 1
  funext v
  cases v with
  | none => simp
  | some l => simp [taylor_coeff]

theorem rf_certificate {k D : ℕ} (Q : DPoly K d) (hQ : Q ≠ 0)
    (hdeg : ∀ j : Fin (d + 1), Q.degreeOf (some j) < ringChar K)
    (hw : Q.weightedTotalDegree (jetWeight (r := d) (k - 1)) < D)
    (pts : ℕ → K) (hinj : ∀ a b, a < D → b < D → pts a = pts b → a = b)
    (P : K[X]) (hP : P.natDegree ≤ k - 1) (hsol : dspec Q P = 0) :
    ∃ e : List ℕ, e.length = d + 1 ∧ (∀ j : Fin (d + 1), e[j.val]?.getD 0 ≤ Q.degreeOf (some j)) ∧
      ∃ j : Fin (d + 1), ∃ a : ℕ, a < D ∧
        dspec (rf_pderivs d e Q) P = 0 ∧
        (∀ l : Fin (d + 1), j < l → some l ∉ (rf_pderivs d e Q).vars) ∧
        MvPolynomial.eval (fun v : Option (Fin (d + 1)) =>
            Option.elim v (pts a) (fun l => (taylor (pts a) P).coeff l))
          (MvPolynomial.pderiv (some j) (rf_pderivs d e Q)) ≠ 0 := by
  classical
  have hS : ∃ n : ℕ, ∃ e : List ℕ, e.length = d + 1 ∧ rf_pderivs d e Q ≠ 0 ∧
      dspec (rf_pderivs d e Q) P = 0 ∧ (rf_pderivs d e Q).totalDegree = n :=
    ⟨_, List.replicate (d + 1) 0, by simp, by rw [rf_pderivs_zero]; exact hQ,
      by rw [rf_pderivs_zero]; exact hsol, rfl⟩
  obtain ⟨e, hel, hG0, hGP, hGd⟩ := Nat.find_spec hS
  set G := rf_pderivs d e Q with hGdef
  have hex : ∃ l : Fin (d + 1), some l ∈ G.vars := by
    by_contra h
    push Not at h
    exact rf_X_only G hG0 h P hGP
  obtain ⟨l0, hl0⟩ := hex
  set T := Finset.univ.filter (fun l : Fin (d + 1) => some l ∈ G.vars) with hT
  have hTne : T.Nonempty := ⟨l0, by simp [T, hl0]⟩
  set j := T.max' hTne with hj
  have hjvar : some j ∈ G.vars := by
    have := T.max'_mem hTne
    simpa [T] using this
  have hjmax : ∀ l : Fin (d + 1), j < l → some l ∉ G.vars := by
    intro l hl hlv
    have : l ≤ j := T.le_max' l (by simp [T, hlv])
    exact absurd hl (not_lt.mpr this)
  set e' := e.set j.val (e[j.val]?.getD 0 + 1) with he'
  have hH : MvPolynomial.pderiv (some j) G = rf_pderivs d e' Q := rf_pderiv_pderivs e hel j Q
  obtain ⟨m, hmG, hmj⟩ := (MvPolynomial.mem_vars_iff_mem_support (some j)).mp hjvar
  have hmj' : m (some j) ≠ 0 := Finsupp.mem_support_iff.mp hmj
  have hmq : m (some j) < ringChar K :=
    lt_of_le_of_lt (rf_degreeOf_le e Q hmG (some j)) (hdeg j)
  have hH0 : MvPolynomial.pderiv (some j) G ≠ 0 := by
    intro h0
    have hc := congrArg (MvPolynomial.coeff (m - Finsupp.single (some j) 1)) h0
    rw [MvPolynomial.coeff_pderiv, Finsupp.sub_add_single_one_cancel hmj', MvPolynomial.coeff_zero]
      at hc
    have h1 : MvPolynomial.coeff m G ≠ 0 := MvPolynomial.mem_support_iff.mp hmG
    have h2 : ((((m - Finsupp.single (some j) 1 : Option (Fin (d + 1)) →₀ ℕ)) (some j) : ℕ) : K)
        + 1 ≠ 0 := by
      have : ((((m - Finsupp.single (some j) 1 : Option (Fin (d + 1)) →₀ ℕ)) (some j) : ℕ) : K)
          + 1 = ((m (some j) : ℕ) : K) := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        push_cast [Nat.one_le_iff_ne_zero.mpr hmj']
        ring
      rw [this]
      exact rf_natCast_ne_zero _ (Nat.pos_of_ne_zero hmj') hmq
    exact mul_ne_zero h1 h2 hc
  have htd : (MvPolynomial.pderiv (some j) G).totalDegree < G.totalDegree := by
    obtain ⟨b0, hb0⟩ := MvPolynomial.ne_zero_iff.mp hH0
    have key : ∀ b ∈ (MvPolynomial.pderiv (some j) G).support,
        (b.sum fun _ e => e) < G.totalDegree := by
      intro b hb
      have h1 := MvPolynomial.le_totalDegree (rf_mem_support_pderiv hb)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at h1
      omega
    have hpos : 0 < G.totalDegree :=
      lt_of_le_of_lt (Nat.zero_le _) (key b0 (MvPolynomial.mem_support_iff.mpr hb0))
    unfold MvPolynomial.totalDegree
    exact (Finset.sup_lt_iff (show (⊥ : ℕ) < G.totalDegree from hpos)).mpr key
  have hHP : dspec (MvPolynomial.pderiv (some j) G) P ≠ 0 := by
    intro hz
    have hmin := Nat.find_min' hS ⟨e', by simp [e', hel], hH ▸ hH0, hH ▸ hz, rfl⟩
    rw [← hH] at hmin
    omega
  have hdegH : (dspec (MvPolynomial.pderiv (some j) G) P).natDegree < D := by
    refine lt_of_le_of_lt (rf_natDegree_dspec_le _ P hP) ?_
    rw [hH]
    exact lt_of_le_of_lt (rf_wtd_le _ e' Q) hw
  have hexa : ∃ a : ℕ, a < D ∧ (dspec (MvPolynomial.pderiv (some j) G) P).eval (pts a) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hHP
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : Fin D => pts (i : ℕ)) ?_ (fun i => hall i i.isLt) (by simpa using hdegH)
    intro i i' hii
    exact Fin.ext (hinj _ _ i.isLt i'.isLt hii)
  obtain ⟨a, ha, hane⟩ := hexa
  refine ⟨e, hel, rf_nonzero_valid e Q hG0, j, a, ha, hGP, hjmax, ?_⟩
  rw [← rf_eval_spec]
  exact hane

end RSC
end

section
namespace RSC

open Polynomial RSListDecoding

theorem rf_mem_rng {pad : List Unit} {s i : ℕ} : i ∈ rng pad s ↔ i < pad.length ∧ i < s := by
  simp [rng]

theorem rf_support_termsPoly {K : Type} [Field K] (e : ℕ → K) (d : ℕ) :
    ∀ (G : List (List ℕ × ℕ)) (m : Option (Fin (d + 1)) →₀ ℕ),
      m ∈ (termsPoly e d G).support → ∃ t ∈ G, expF d t.1 = m := by
  intro G
  induction G with
  | nil => intro m hm; simp [termsPoly] at hm
  | cons t G ih =>
    intro m hm
    have hsplit : termsPoly e d (t :: G) =
        MvPolynomial.monomial (expF d t.1) (e t.2) + termsPoly e d G := by
      simp [termsPoly]
    rw [hsplit] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · have := MvPolynomial.support_monomial_subset h
      rw [Finset.mem_singleton] at this
      exact ⟨t, List.mem_cons_self, this.symm⟩
    · obtain ⟨s, hs, hse⟩ := ih m h
      exact ⟨s, List.mem_cons_of_mem _ hs, hse⟩

theorem rf_degreeOf_termsPoly {K : Type} [Field K] (e : ℕ → K) (d B : ℕ)
    (G : List (List ℕ × ℕ)) (hG : ∀ t ∈ G, ∀ i : ℕ, t.1[i + 1]?.getD 0 ≤ B) (j : Fin (d + 1)) :
    (termsPoly e d G).degreeOf (some j) ≤ B := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  obtain ⟨t, ht, rfl⟩ := rf_support_termsPoly e d G m hm
  rw [rf_expF_some]
  exact hG t ht j.val

theorem candLarge_spec {K : Type} [Field K] {T : TF} {e : ℕ → K} (hT : Rep T K e)
    (pad : List Unit) (d k B D : ℕ) (Q : List (List ℕ × ℕ))
    (hQ : ∀ t ∈ Q, t.1.length = d + 2 ∧ t.2 < tq T ∧ t.1[0]?.getD 0 < D ∧
      ∀ i : ℕ, t.1[i + 1]?.getD 0 ≤ B)
    (hk : 1 ≤ k) (hD : D ≤ tq T) (hBc : B < ringChar K) (hkc : k < ringChar K)
    (h1 : B + d + k + D + 2 ≤ pad.length) (h2 : tq T ≤ pad.length)
    (h3 : npow pad (B + 1) (d + 1) ≤ pad.length) (h4 : npow pad (tq T) (d + 1) ≤ pad.length) :
    (∀ c ∈ candLarge pad T d k B D Q, c.length = k ∧ ∀ a ∈ c, a < tq T) ∧
    (termsPoly e d Q ≠ 0 →
      (termsPoly e d Q).weightedTotalDegree (jetWeight (r := d) (k - 1)) < D →
      ∀ f : K[X], f.natDegree < k → dspec (termsPoly e d Q) f = 0 →
        ∃ c ∈ candLarge pad T d k B D Q, polyL e c = f) := by
  have hkpad : k ≤ pad.length := by omega
  have hdpad : d + 1 ≤ pad.length := by omega
  have hDq : D ≤ pad.length := by omega
  have hb1 := bvecs_spec (pad := pad) (b := B + 1) (t := d + 1) hdpad
    (by rw [← npow_eq (B + 1) hdpad]; exact h3)
  have hb2 := bvecs_spec (pad := pad) (b := tq T) (t := d + 1) hdpad
    (by rw [← npow_eq (tq T) hdpad]; exact h4)
  have hQb : ∀ t ∈ Q, t.1.length = d + 2 ∧ t.2 < tq T ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length := by
    intro t ht
    obtain ⟨h1', h2', h3', h4'⟩ := hQ t ht
    refine ⟨h1', h2', fun i => ?_⟩
    cases i with
    | zero => omega
    | succ i => have := h4' i; omega
  have hevb : ∀ ev ∈ bvecs pad (B + 1) (d + 1), ev.length = d + 1 ∧ ∀ l ∈ ev, l ≤ pad.length := by
    intro ev hev
    obtain ⟨hl, hlt⟩ := (hb1.2 ev).mp hev
    exact ⟨hl, fun l hl' => by have := hlt l hl'; omega⟩
  refine ⟨?_, ?_⟩
  · intro cv hcv
    unfold candLarge at hcv
    simp only [List.mem_flatMap, List.mem_map] at hcv
    obtain ⟨ev, hev, j, _, a, ha, β, hβ, rfl⟩ := hcv
    have haD := (rf_mem_rng.mp ha).2
    obtain ⟨hβl, hβlt⟩ := (hb2.2 β).mp hβ
    exact rf_liftC_shape hT pad hkpad hdpad _
      (rf_derivE_bound hT pad ev (hevb ev hev).1 (hevb ev hev).2 Q hQb) j (by omega) β hβl hβlt
  · intro hQ0 hw f hf hsol
    have hdeg : ∀ j : Fin (d + 1), (termsPoly e d Q).degreeOf (some j) ≤ B :=
      rf_degreeOf_termsPoly e d B Q (fun t ht => (hQ t ht).2.2.2)
    obtain ⟨ev, hevl, heve, j, a, haD, hsolE, hvars, hb⟩ :=
      rf_certificate (k := k) (D := D) _ hQ0 (fun j => lt_of_le_of_lt (hdeg j) hBc) hw e
        (fun a b ha hb hab => hT.inj a b (by omega) (by omega) hab) f (by omega) hsol
    have hevB : ∀ l ∈ ev, l < B + 1 := by
      intro l hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have h1' := heve ⟨i, by omega⟩
      have h2' := hdeg ⟨i, by omega⟩
      simp only [List.getElem?_eq_getElem hi, Option.getD_some] at h1'
      omega
    have hevmem : ev ∈ bvecs pad (B + 1) (d + 1) := (hb1.2 ev).mpr ⟨hevl, hevB⟩
    have hGe := (rf_derivE_spec hT pad ev hevl Q (fun t ht => ⟨(hQ t ht).1, (hQ t ht).2.1⟩)
      (hevb ev hevmem).2).1
    have hGb := rf_derivE_bound hT pad ev hevl (hevb ev hevmem).2 Q hQb
    set β := (List.range (d + 1)).map (fun l => rf_lab T e ((taylor (e a) f).coeff l)) with hβdef
    have hβl : β.length = d + 1 := by simp [β]
    have hβlt : ∀ x ∈ β, x < tq T := rf_map_lt _ _ (fun l => (rf_lab_spec hT _).1)
    have hβ : ∀ l < d + 1, e (β[l]?.getD 0) = (taylor (e a) f).coeff l := by
      intro l hl
      rw [hβdef, rf_get_map_range _ _ _ _ hl]
      exact (rf_lab_spec hT _).2
    have hlift := rf_lift_correct hT pad hkpad hdpad hkc (derivE pad T ev Q) hGb j
      (by omega : a < tq T) f hf β hβl hβlt hβ (by rw [hGe]; exact hvars) (by rw [hGe]; exact hb)
      (by rw [hGe]; exact hsolE)
    refine ⟨_, ?_, hlift⟩
    unfold candLarge
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨ev, hevmem, j.val, rf_mem_rng.mpr ⟨by omega, j.isLt⟩, a,
      rf_mem_rng.mpr ⟨by omega, haD⟩, β, (hb2.2 β).mpr ⟨hβl, hβlt⟩, rfl⟩

end RSC
end

section
namespace RSC

open Polynomial RSCapacity.ListDecoding RSListDecoding

theorem al_polyL_coeff {K : Type} [Field K] (e : ℕ → K) (c : List ℕ) (j : ℕ) :
    (polyL e c).coeff j = if h : j < c.length then e (c.get ⟨j, h⟩) else 0 := by
  unfold polyL
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hbj; apply hb; ext; exact hbj
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro hbj; apply h; rw [← hbj]; exact b.2

theorem al_polyL_map {F K : Type} [Field F] [Field K] (ι : F →+* K) (e : ℕ → F) (e' : ℕ → K)
    (q : ℕ) (he : ∀ a, a < q → e' a = ι (e a)) (c : List ℕ) (hc : ∀ a ∈ c, a < q) :
    polyL e' c = Polynomial.map ι (polyL e c) := by
  ext j
  rw [Polynomial.coeff_map, al_polyL_coeff, al_polyL_coeff]
  split_ifs with h
  · exact he _ (hc _ (List.get_mem _ _))
  · simp

theorem al_termsPoly_map {F K : Type} [Field F] [Field K] (ι : F →+* K) (e : ℕ → F) (e' : ℕ → K)
    (q d : ℕ) (he : ∀ a, a < q → e' a = ι (e a)) (Q : List (List ℕ × ℕ))
    (hQ : ∀ t ∈ Q, t.2 < q) :
    termsPoly e' d Q = MvPolynomial.map ι (termsPoly e d Q) := by
  induction Q with
  | nil => simp [termsPoly]
  | cons t Q ih =>
    have h1 : termsPoly e' d Q = MvPolynomial.map ι (termsPoly e d Q) :=
      ih (fun s hs => hQ s (List.mem_cons_of_mem _ hs))
    have h2 : e' t.2 = ι (e t.2) := he _ (hQ t List.mem_cons_self)
    unfold termsPoly at h1 ⊢
    simp only [List.map_cons, List.sum_cons, map_add, MvPolynomial.map_monomial, h1, h2]

theorem al_hasseDeriv_map {F K : Type} [Field F] [Field K] (ι : F →+* K) (j : ℕ) (f : F[X]) :
    Polynomial.map ι (hasseDeriv j f) = hasseDeriv j (Polynomial.map ι f) := by
  ext n
  simp [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map]

theorem al_dspec_map {F K : Type} [Field F] [Field K] (ι : F →+* K) {d : ℕ} (Q : DPoly F d)
    (f : F[X]) :
    dspec (MvPolynomial.map ι Q) (Polynomial.map ι f) = Polynomial.map ι (dspec Q f) := by
  unfold dspec
  simp only [MvPolynomial.coe_eval₂Hom]
  rw [MvPolynomial.eval₂_map, ← Polynomial.coe_mapRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · ext x
    simp
  · funext v
    rcases v with _ | j
    · simp
    · simp [al_hasseDeriv_map]

theorem al_wtd_map {F K : Type} [Field F] [Field K] (ι : F →+* K) {d : ℕ} (w : Option (Fin (d + 1)) → ℕ)
    (Q : DPoly F d) :
    (MvPolynomial.map ι Q).weightedTotalDegree w = Q.weightedTotalDegree w := by
  unfold MvPolynomial.weightedTotalDegree
  rw [MvPolynomial.support_map_of_injective Q ι.injective]

theorem al_agreement_eq {F : Type} [Field F] [Fintype F] {n : ℕ} (α y : Fin n → F) (f : F[X]) :
    agreement α y f = agreeK α y f := by
  unfold agreement agreeK evaluation
  congr

theorem algCands_complete {F : Type} [Field F] [Fintype F] {T : TF} {e : ℕ → F} (hT : Rep T F e)
    {n : ℕ} (al yl : Fin n → ℕ) (hal : ∀ i, al i < tq T) (hyl : ∀ i, yl i < tq T)
    (hinj : Function.Injective (fun i => e (al i))) (k A : ℕ) (hkc : k < ringChar F)
    (pad : List Unit) (τ : ℕ × ℕ × ℕ) (hg : good pad (tq T) k n A τ = true) :
    (∀ c ∈ algCands pad T k A (List.ofFn al) (List.ofFn yl) τ, c.length = k ∧ ∀ a ∈ c, a < tq T) ∧
    ∀ f : F[X], f.degree < k → A ≤ agreement (fun i => e (al i)) (fun i => e (yl i)) f →
      ∃ c ∈ algCands pad T k A (List.ofFn al) (List.ofFn yl) τ, polyL e c = f := by
  obtain ⟨hQspec, hQne, hQsp, hQc⟩ := interpQ_spec hT al yl hal hyl k A pad τ hg
  have hg' := hg
  simp only [good, fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hg'
  obtain ⟨hd2, hk2, _, hf2, hf3, _, hf5, hf6, hBk, hmAq, _⟩ := hg'
  set d := τ.1 with hd
  set Q := interpQ pad T k A (List.ofFn al) (List.ofFn yl) τ with hQdef
  set q := tq T with hq
  have hq1 : 1 ≤ q := by have := hT.z_lt; omega
  obtain ⟨K, instK, ι, e', hRep', htq', he', hchar⟩ :=
    extTF_rep hT pad (by rw [← hq]; exact hf5)
  rw [← hq] at htq'

  have hmA : 0 < mOf d * A := by
    cases hQl : Q with
    | nil => exact absurd (by rw [hQl]; simp [termsPoly]) hQne
    | cons t _ =>
      have := (hQspec t (by rw [hQl]; exact List.mem_cons_self)).2.2.1
      omega
  have hqq : q ≤ q * q := Nat.le_mul_of_pos_left q (by omega)
  have hspec := candLarge_spec hRep' pad d k (Bof d k A) (mOf d * A) Q
    (fun t ht => by
      obtain ⟨h1, h2, h3, h4⟩ := hQspec t ht
      exact ⟨h1, by rw [htq']; omega, h3, h4⟩)
    (by omega) (by rw [htq']; omega) (by rw [hchar]; omega) (by rw [hchar]; exact hkc)
    (by omega) (by rw [htq']; nlinarith) hf2 (by rw [htq']; exact hf6)
  have hlab : ∀ c ∈ algCands pad T k A (List.ofFn al) (List.ofFn yl) τ,
      c.length = k ∧ ∀ a ∈ c, a < tq T := by
    intro c hc
    unfold algCands at hc
    rw [List.mem_filter] at hc
    obtain ⟨hc1, hc2⟩ := hc
    refine ⟨(hspec.1 c hc1).1, fun a ha => ?_⟩
    have := List.isEmpty_iff.mp hc2
    rw [List.filter_eq_nil_iff] at this
    have := this a ha
    simp only [decide_eq_true_eq] at this
    omega
  refine ⟨hlab, fun f hf hag => ?_⟩
  have hvan : dspec (termsPoly e d Q) f = 0 :=
    vanish (by omega) hmA (fun i => e (al i)) (fun i => e (yl i)) hinj hQsp hQc f hf
      (by rw [← al_agreement_eq]; exact hag)
  have hmap : termsPoly e' d Q = MvPolynomial.map ι (termsPoly e d Q) :=
    al_termsPoly_map ι e e' q d he' Q (fun t ht => (hQspec t ht).2.1)
  have hdeg := (interpSpace_degrees hmA hQsp).2
  have hfnat : (Polynomial.map ι f).natDegree < k := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective]
    by_cases hf0 : f = 0
    · subst hf0; simp; omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt hf0).2 hf
  obtain ⟨cv, hc, hcf⟩ := hspec.2
    (by rw [hmap]; exact fun h => hQne ((MvPolynomial.map_injective ι ι.injective) (by rw [h]; simp)))
    (by rw [hmap, al_wtd_map]; exact hdeg) _ hfnat
    (by rw [hmap, al_dspec_map, hvan]; simp)
  obtain ⟨hclen, hclab⟩ := hspec.1 cv hc
  rw [htq'] at hclab

  have hcq : ∀ a ∈ cv, a < q := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hco := congrArg (fun p => Polynomial.coeff p i) hcf
    simp only [al_polyL_coeff, Polynomial.coeff_map, dif_pos hi] at hco
    obtain ⟨L, hL, hLe⟩ := hT.surj (f.coeff i)
    have h1 : e' L = e' (cv.get ⟨i, hi⟩) := by rw [he' L hL, hLe, hco]
    have h2 := hRep'.inj L (cv.get ⟨i, hi⟩) (by rw [htq']; omega)
      (by rw [htq']; exact hclab _ (List.get_mem _ _)) h1
    have : cv.get ⟨i, hi⟩ = cv[i] := rfl
    omega
  refine ⟨cv, ?_, ?_⟩
  · unfold algCands
    rw [List.mem_filter]
    refine ⟨hc, ?_⟩
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    intro a ha
    have := hcq a ha
    simp only [decide_eq_true_eq]
    omega
  · apply Polynomial.map_injective ι ι.injective
    rw [← al_polyL_map ι e e' q he' cv hcq, hcf]

end RSC
end

section
namespace RSC

open RSListDecoding

theorem ef_rng_mem {pad : List Unit} {s i : ℕ} : i ∈ rng pad s ↔ i < pad.length ∧ i < s := by
  simp [rng]

theorem ef_finrank_contact (pad : List Unit) (d m W : ℕ) (hd : 0 < d) (h2 : d + 2 ≤ pad.length)
    (h3 : npow pad (W + 2 * m + 1) (d + 2) ≤ pad.length) :
    Module.finrank (ZMod 2) (contactEnvelopeSpace (R := ZMod 2) (d := d) m W) =
      (keysOf pad d m W).length := by
  obtain ⟨hnd, hmem, hsurj, hinj⟩ := keysOf_spec pad d m W hd h2 h3
  have hset : {e : LocalVariable d →₀ ℕ | ContactEnvelopeExponent (d := d) m W e} =
      ↑((keysOf pad d m W).toFinset.image (keyFinsupp d)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.coe_image, List.coe_toFinset, Set.mem_image]
    constructor
    · intro hs
      obtain ⟨l, hl, rfl⟩ := hsurj s hs
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact (hmem l hl).2
  have hb := MvPolynomial.basisRestrictSupport (ZMod 2)
    {e : LocalVariable d →₀ ℕ | ContactEnvelopeExponent (d := d) m W e}
  have hfin : Module.finrank (ZMod 2) (contactEnvelopeSpace (R := ZMod 2) (d := d) m W) =
      Nat.card {e : LocalVariable d →₀ ℕ | ContactEnvelopeExponent (d := d) m W e} :=
    Module.finrank_eq_nat_card_basis hb
  rw [hfin, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn,
    List.toFinset_card_of_nodup hnd]
  intro l₁ hl₁ l₂ hl₂ h
  exact hinj l₁ (List.mem_toFinset.mp hl₁) l₂ (List.mem_toFinset.mp hl₂) h

theorem ef_card_mono (d A k K' B' W C : ℕ) (hk : 2 ≤ k) (hkK : k ≤ K') :
    (globalEligibleExponents d (mOf d) A K' B' W C).card ≤
      (globalEligibleExponents d (mOf d) A k (Bof d k A) W C).card := by
  apply Finset.card_le_card
  intro u hu
  rw [mem_globalEligibleExponents] at hu ⊢
  obtain ⟨h1, _h2, h3, h4, h5⟩ := hu
  refine ⟨h1, ?_, ?_, h4, h5⟩
  · unfold Bof
    have hmul : (k - 1) * totalJetDegree u ≤ (K' - 1) * totalJetDegree u :=
      Nat.mul_le_mul_right _ (by omega)
    have hlt : totalJetDegree u * (k - 1) < mOf d * A := by
      rw [Nat.mul_comm]; omega
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  · have hmul : (k - 1) * totalJetDegree u ≤ (K' - 1) * totalJetDegree u :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem ef_Bof_le (d k A R : ℕ) (hk : 2 ≤ k) (hA : A ≤ R * k) :
    Bof d k A ≤ 2 * (mOf d * R + 1) := by
  unfold Bof
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have h1 : mOf d * A ≤ mOf d * (R * k) := Nat.mul_le_mul_left _ hA
  have h2 : mOf d * (R * k) + k ≤ 2 * (k - 1) * (mOf d * R + 1) := by
    have : k ≤ 2 * (k - 1) := by omega
    calc mOf d * (R * k) + k = k * (mOf d * R + 1) := by ring
      _ ≤ 2 * (k - 1) * (mOf d * R + 1) := Nat.mul_le_mul_right _ this
  rw [show 2 * (k - 1) * (mOf d * R + 1) = (k - 1) * (2 * (mOf d * R + 1)) by ring] at h2
  omega

theorem ef_agree (A n : ℕ) (hn : 0 < n) : agreementThreshold ((A : ℝ) / n) n = A := by
  unfold agreementThreshold
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_mul_cancel₀ _ this, Nat.ceil_natCast]

theorem ef_amb (ε θ : ℝ) (hε : 0 < ε) (hθ : θ = ε / (1 + ε)) (k n A : ℕ) (hn : 0 < n)
    (hA : (k : ℝ) * (1 + ε) ≤ A) : k ≤ ambientDimension ((A : ℝ) / n) θ n := by
  unfold ambientDimension
  apply Nat.le_floor
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1e : (1 + ε) ≠ 0 := by linarith
  have heq : (1 - θ) * ((A : ℝ) / n) * n = A / (1 + ε) := by
    rw [hθ]; field_simp; ring
  rw [heq, le_div_iff₀ (by linarith)]
  exact hA

theorem ef_large (θ ε₁ ε₂ : ℝ) (d : ℕ) (hθ : 0 < θ) (hθ1 : θ < 1) (h12 : ε₁ ≤ ε₂)
    (h : 1 < (θ ^ 3 / 262144) * ((1 - θ) * ε₁ / 2) * (d : ℝ) ^ rankSavingExponent θ) :
    1 < (θ ^ 3 / 262144) * ((1 - θ) * ε₂ / 2) * (d : ℝ) ^ rankSavingExponent θ := by
  have hp : 0 ≤ (d : ℝ) ^ rankSavingExponent θ := Real.rpow_nonneg (by positivity) _
  have h1 : 0 ≤ 1 - θ := by linarith
  have : (θ ^ 3 / 262144) * ((1 - θ) * ε₁ / 2) * (d : ℝ) ^ rankSavingExponent θ ≤
      (θ ^ 3 / 262144) * ((1 - θ) * ε₂ / 2) * (d : ℝ) ^ rankSavingExponent θ := by
    apply mul_le_mul_of_nonneg_right _ hp
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := mul_le_mul_of_nonneg_left h12 h1
    linarith
  linarith

theorem ef_W_le (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (d : ℕ) (hd : 1 ≤ d) :
    interpolationWeightBudgetAt θ d ≤ 2 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd'
  have hnum : 0 ≤ (1 + θ / 2) * (d : ℝ) * (multiplicityAt d : ℝ) := by positivity
  have h : (interpolationWeightBudgetAt θ d : ℝ) ≤ 2 * (d : ℝ) ^ 4 := by
    unfold interpolationWeightBudgetAt
    refine (Nat.floor_le (div_nonneg hnum (by linarith))).trans ?_
    refine (div_le_self hnum (by linarith)).trans ?_
    simp only [multiplicityAt, Nat.cast_pow]
    have : (1 + θ / 2) * (d : ℝ) * (d : ℝ) ^ 3 = (1 + θ / 2) * (d : ℝ) ^ 4 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact_mod_cast h

theorem ef_C_le (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (d : ℕ) :
    higherJetDegreeBudgetAt θ d ≤ 2 * d ^ 3 := by
  have h : (higherJetDegreeBudgetAt θ d : ℝ) ≤ 2 * (d : ℝ) ^ 3 := by
    unfold higherJetDegreeBudgetAt
    refine (Nat.floor_le (by positivity)).trans ?_
    simp only [multiplicityAt, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact_mod_cast h

theorem ef_mem_tuples (pad : List Unit) (d W C : ℕ) (hd : d < pad.length) (hW : W < pad.length)
    (hW2 : W ≤ 2 * d ^ 4) (hC : C < pad.length) (hC2 : C ≤ 2 * d ^ 3) :
    (d, W, C) ∈ tuples pad := by
  unfold tuples
  rw [List.mem_flatMap]
  refine ⟨d, ef_rng_mem.2 ⟨hd, hd⟩, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨W, ef_rng_mem.2 ⟨hW, by omega⟩, ?_⟩
  rw [List.mem_map]
  exact ⟨C, ef_rng_mem.2 ⟨hC, by omega⟩, rfl⟩

theorem ef_good (pad : List Unit) (q k n A d W C : ℕ) (hd2 : 2 ≤ d) (hk : 2 ≤ k)
    (f1 : npow pad (W + 2 * mOf d + 1) (d + 2) ≤ pad.length)
    (f2 : npow pad (Bof d k A + 1) (d + 1) ≤ pad.length)
    (f3 : mOf d * A + Bof d k A + d + k + n + 2 ≤ pad.length)
    (f4 : npow pad (d + 1) (mOf d) ≤ pad.length)
    (f5 : q * q * q * q + 1 ≤ pad.length)
    (f6 : npow pad (q * q) (d + 1) ≤ pad.length)
    (g1 : Bof d k A < k) (g2 : mOf d * A < q * q)
    (g3 : n * (keysOf pad d (mOf d) W).length < (mons pad d k A W C).length) :
    good pad q k n A (d, W, C) = true := by
  simp only [good, fits, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hd2, hk⟩, ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩⟩, g1⟩, g2⟩, g3⟩

theorem ef_dim (ε ρ θ : ℝ) (hε : 0 < ε) (hθ : θ = ε / (1 + ε)) (d : ℕ)
    (hd2 : 2 ≤ d)
    (hbox : 2 ≤ θ * (multiplicityAt d : ℝ) / 16)
    (hshell : scaledExponentCount d (interpolationWeightBudgetAt θ d + multiplicityAt d) ≤
        scaledShellFactor θ d *
          goodScaledExponentCount d (interpolationWeightBudgetAt θ d) (higherJetDegreeBudgetAt θ d))
    (hfactor : (scaledShellFactor θ d : ℝ) ≤ 2 * (d : ℝ) ^ scaledShellExponent θ)
    (hlarge : 1 < (θ ^ 3 / 262144) * ((1 - θ) * ρ / 2) * (d : ℝ) ^ rankSavingExponent θ)
    (pad : List Unit) (k n A : ℕ) (hk2 : 2 ≤ k) (hdk : d < k) (hn : 0 < n)
    (hρk : ρ ≤ (k : ℝ) / n) (hA : (k : ℝ) * (1 + ε) ≤ A)
    (h1 : mOf d * A ≤ pad.length) (h2 : d + 2 ≤ pad.length)
    (h3 : npow pad (Bof d k A + 1) (d + 1) ≤ pad.length)
    (h4 : npow pad (interpolationWeightBudgetAt θ d + 2 * mOf d + 1) (d + 2) ≤ pad.length) :
    n * (keysOf pad d (mOf d) (interpolationWeightBudgetAt θ d)).length <
      (mons pad d k A (interpolationWeightBudgetAt θ d) (higherJetDegreeBudgetAt θ d)).length := by
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hkA : (k : ℝ) ≤ A := by
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hApos : (0 : ℝ) < A := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hε' : 0 < (A : ℝ) / n := div_pos hApos hnR
  have hρε : ρ ≤ (A : ℝ) / n := hρk.trans (by gcongr)
  have hlarge' := ef_large θ ρ ((A : ℝ) / n) d hθ0 hθ1 hρε hlarge
  have hamb := ef_amb ε θ hε hθ k n A hn hA
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (1 < 2) := ⟨by norm_num⟩
  have hdim := freeOrder_interpolation_dimension_lt (q := 2) hε' hθ0 hθ1 hd2 hn
    (by omega) hbox hshell hfactor hlarge'
  rw [finrank_interpolationSpace_eq_card, ef_agree A n hn] at hdim
  have hm : multiplicityAt d = mOf d := rfl
  rw [hm, ef_finrank_contact pad d (mOf d) _ (by omega) h2 h4] at hdim
  have hmono := ef_card_mono d A k (ambientDimension ((A : ℝ) / n) θ n)
    (interpolationDegreeBudgetAt d ((A : ℝ) / n) θ n) (interpolationWeightBudgetAt θ d)
    (higherJetDegreeBudgetAt θ d) hk2 hamb
  have hlen := (mons_spec pad d k A (interpolationWeightBudgetAt θ d)
    (higherJetDegreeBudgetAt θ d) h1 h2 h3).2.2.2.2
  rw [hlen]
  exact lt_of_lt_of_le hdim hmono

theorem ef_nRk (ρ : ℝ) (hρ : 0 < ρ) (k n : ℕ) (hn : 0 < n) (hρk : ρ ≤ (k : ℝ) / n) :
    n ≤ ⌈1 / ρ⌉₊ * k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ρ * n ≤ k := by rw [le_div_iff₀ hnR] at hρk; exact hρk
  have hR : 1 / ρ ≤ (⌈1 / ρ⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (n : ℝ) ≤ (⌈1 / ρ⌉₊ : ℝ) * k := by
    have : (n : ℝ) = (ρ * n) * (1 / ρ) := by field_simp
    rw [this]
    calc (ρ * n) * (1 / ρ) ≤ k * (1 / ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ k * (⌈1 / ρ⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = (⌈1 / ρ⌉₊ : ℝ) * k := by ring
  exact_mod_cast h2

theorem ef_kA (ε : ℝ) (hε : 0 < ε) (k A : ℕ) (hA : (k : ℝ) * (1 + ε) ≤ A) : k ≤ A := by
  have h0 : (0 : ℝ) ≤ k := by positivity
  have : (k : ℝ) ≤ A := by nlinarith
  exact_mod_cast this

theorem ef_qpow (q e t : ℕ) (hq : 1 ≤ q) (ht : t ≤ e) : q ^ t ≤ q ^ e :=
  Nat.pow_le_pow_right (by omega) ht

theorem good_exists (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ c e N : ℕ, 0 < N ∧ ∀ q k n A : ℕ, N ≤ k → N ≤ n → ρ ≤ (k : ℝ) / n →
      (k : ℝ) * (1 + ε) ≤ A → A ≤ n → n ≤ q →
      ∀ pad : List Unit, c * q ^ e ≤ pad.length → ∃ τ ∈ tuples pad, good pad q k n A τ = true := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ε / (1 + ε) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  obtain ⟨d, hd⟩ := exists_freeOrderThreshold hρ hθ0 hθ1
  obtain ⟨hd2, hbox, hshell, hfactor, hlarge⟩ := hd d le_rfl
  obtain ⟨W, hW⟩ : ∃ W, W = interpolationWeightBudgetAt θ d := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = higherJetDegreeBudgetAt θ d := ⟨_, rfl⟩
  obtain ⟨D4, hD4⟩ : ∃ x, x = 2 * d ^ 4 := ⟨_, rfl⟩
  obtain ⟨D3, hD3⟩ : ∃ x, x = 2 * d ^ 3 := ⟨_, rfl⟩
  have hW2 : W ≤ 2 * d ^ 4 := by rw [hW]; exact ef_W_le θ hθ0 hθ1 d (by omega)
  have hC2 : C ≤ 2 * d ^ 3 := by rw [hC]; exact ef_C_le θ hθ0 hθ1 d
  obtain ⟨m, hm⟩ : ∃ m, m = mOf d := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ⌈1 / ρ⌉₊ := ⟨_, rfl⟩
  obtain ⟨Bm, hBm⟩ : ∃ x, x = 2 * (m * R + 1) := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ x, x = (W + 2 * m + 1) ^ (d + 2) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ x, x = (Bm + 1) ^ (d + 1) := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ x, x = (d + 1) ^ m := ⟨_, rfl⟩
  refine ⟨P1 + P2 + P3 + m + Bm + d + D4 + D3 + 9, 2 * d + 4, d + m + Bm + 2, by omega, ?_⟩
  intro q k n A hNk hNn hρk hA hAn hnq pad hpad
  obtain ⟨c, hc⟩ : ∃ c, c = P1 + P2 + P3 + m + Bm + d + D4 + D3 + 9 := ⟨_, rfl⟩
  rw [← hc] at hpad
  obtain ⟨L, hL⟩ : ∃ L, L = pad.length := ⟨_, rfl⟩
  rw [← hL] at hpad
  have hn : 0 < n := by omega
  have hk2 : 2 ≤ k := by omega
  have hnRk : n ≤ R * k := by rw [hR]; exact ef_nRk ρ hρ k n hn hρk
  have hkA : k ≤ A := ef_kA ε hε k A hA
  have hBof : Bof d k A ≤ Bm := by
    have := ef_Bof_le d k A R hk2 (hAn.trans hnRk)
    rw [← hm, ← hBm] at this
    exact this
  have hq1 : 1 ≤ q := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q ^ (2 * d + 4) := ⟨_, rfl⟩
  rw [← hQ] at hpad
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_pow _ _ (by omega)
  have hqQ : q ≤ Q := by
    have := ef_qpow q (2 * d + 4) 1 hq1 (by omega)
    rw [pow_one, ← hQ] at this
    exact this
  have hq4 : q * q * q * q ≤ Q := by
    have := ef_qpow q (2 * d + 4) 4 hq1 (by omega)
    rw [← hQ] at this
    calc q * q * q * q = q ^ 4 := by ring
      _ ≤ Q := this
  have hq6 : (q * q) ^ (d + 1) ≤ Q := by
    have := ef_qpow q (2 * d + 4) (2 * (d + 1)) hq1 (by omega)
    rw [← hQ] at this
    calc (q * q) ^ (d + 1) = q ^ (2 * (d + 1)) := by ring
      _ ≤ Q := this
  have hcL : c ≤ L := (Nat.le_mul_of_pos_right c hQ1).trans hpad
  have hQL : Q ≤ L := by
    have : 1 * Q ≤ c * Q := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2Q : 2 * Q ≤ c * Q := Nat.mul_le_mul_right _ (by omega)
  have f1 : npow pad (W + 2 * mOf d + 1) (d + 2) ≤ pad.length := by
    rw [npow_eq _ (by omega), ← hm, ← hP1, ← hL]; omega
  have f2 : npow pad (Bof d k A + 1) (d + 1) ≤ pad.length := by
    rw [npow_eq _ (by omega), ← hL]
    have : (Bof d k A + 1) ^ (d + 1) ≤ (Bm + 1) ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
    omega
  have hmA : mOf d * A ≤ m * Q := by
    rw [← hm]; exact Nat.mul_le_mul_left m (hAn.trans (hnq.trans hqQ))
  have f3 : mOf d * A + Bof d k A + d + k + n + 2 ≤ pad.length := by
    rw [← hL]
    have e1 : (m + 3 + (Bm + d + 2)) * Q ≤ c * Q := Nat.mul_le_mul_right _ (by omega)
    have e2 : Bm + d + 2 ≤ (Bm + d + 2) * Q := Nat.le_mul_of_pos_right _ hQ1
    have e3 : (m + 3 + (Bm + d + 2)) * Q = m * Q + 3 * Q + (Bm + d + 2) * Q := by ring
    omega
  have f4 : npow pad (d + 1) (mOf d) ≤ pad.length := by
    rw [npow_eq _ (by omega), ← hm, ← hP3, ← hL]; omega
  have f5 : q * q * q * q + 1 ≤ pad.length := by rw [← hL]; omega
  have f6 : npow pad (q * q) (d + 1) ≤ pad.length := by
    rw [npow_eq _ (by omega), ← hL]; omega
  have g1 : Bof d k A < k := by omega
  have g2 : mOf d * A < q * q := by
    rw [← hm]
    calc m * A ≤ m * q := Nat.mul_le_mul_left _ (hAn.trans hnq)
      _ < q * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have g3 := ef_dim ε ρ θ hε hθ d hd2 hbox hshell hfactor hlarge pad k n A hk2 (by omega) hn hρk hA
    (by omega) (by omega) f2 (by rw [← hW]; exact f1)
  rw [← hW, ← hC] at g3
  exact ⟨(d, W, C), ef_mem_tuples pad d W C (by omega) (by omega) hW2 (by omega) hC2,
    ef_good pad q k n A d W C hd2 hk2 f1 f2 f3 f4 f5 f6 g1 g2 g3⟩

end RSC
end

section
namespace RSC

open Polynomial RSCapacity.ListDecoding

theorem mn_head_good {X : Type} {l : List X} {p : X → Bool} (d : X)
    (h : (l.filter p).isEmpty = false) : p ((l.filter p).head?.getD d) = true := by
  cases hl : l.filter p with
  | nil => rw [hl] at h; simp at h
  | cons a t =>
      have ha : a ∈ l.filter p := by rw [hl]; exact List.mem_cons_self
      simpa using (List.mem_filter.1 ha).2

theorem mn_agreement_le {F : Type} [Field F] [Fintype F] {n : ℕ} (α y : Fin n → F) (f : F[X]) :
    agreement α y f ≤ n := by
  classical
  unfold agreement
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem dec_term (w : List Bool) (pad : List Unit)
    (h : pq (udec w) ^ pk (udec w) + pk (udec w) ≤ pad.length) : (dec (w, pad)).1 = true := by
  have hk : pk (udec w) ≤ pad.length := by omega
  have hn := npow_eq (pad := pad) (pq (udec w)) hk
  unfold dec
  simp only
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exfalso; apply h3; rw [hn]; exact h
  · rfl

section Sound

variable {F : Type} [Field F] [Fintype F]

theorem mn_output (P : FieldPresentation F) (k n A : ℕ) (α y : Fin n → F) (L : List (List ℕ))
    (hL : ∀ c ∈ L, c.length = k ∧ ∀ a ∈ c, a < Fintype.card F)
    (hnd : (L.map (polyL (labelE P))).Nodup)
    (hmem : ∀ f : F[X], f ∈ L.map (polyL (labelE P)) ↔ decodingTarget k A α y f) :
    polynomialOutput P k (decodingTarget k A α y) (encOutU L) :=
  ⟨L.map (polyL (labelE P)), hnd, fun f hf => ((hmem f).1 hf).1, output_eq P k L hL, hmem⟩

theorem dec_sound (P : FieldPresentation F) (k n A : ℕ) (α y : Fin n → F)
    (hkc : k < ringChar F) (hα : Function.Injective α) (pad : List Unit)
    (h : (dec (decoderInput P k n A α y, pad)).1 = true) :
    polynomialOutput P k (decodingTarget k A α y) (dec (decoderInput P k n A α y, pad)).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := parse_input P k n A α y
  have rep := presTF_rep P
  have hq : tq (presTF P) = Fintype.card F := rfl
  have hal : ∀ i, labs P α i < tq (presTF P) := fun i => (labs_lt P α i).1
  have hyl : ∀ i, labs P y i < tq (presTF P) := fun i => (labs_lt P y i).1
  have hαe : (fun i => labelE P (labs P α i)) = α := funext fun i => (labs_lt P α i).2
  have hye : (fun i => labelE P (labs P y i)) = y := funext fun i => (labs_lt P y i).2
  have hinj : Function.Injective (fun i => labelE P (labs P α i)) := by rw [hαe]; exact hα

  have fin : ∀ cands : List (List ℕ), (∀ c ∈ cands, c.length = k ∧ ∀ a ∈ c, a < tq (presTF P)) →
      (∀ f : F[X], f.degree < k →
        A ≤ agreement (fun i => labelE P (labs P α i)) (fun i => labelE P (labs P y i)) f →
        ∃ c ∈ cands, polyL (labelE P) c = f) →
      polynomialOutput P k (decodingTarget k A α y)
        (encOutU (prune (presTF P) A (List.ofFn (labs P α)) (List.ofFn (labs P y)) cands)) := by
    intro cands hc hcomp
    obtain ⟨p1, p2, p3⟩ := prune_exact rep (labs P α) (labs P y) hal hyl k A cands hc hcomp
    rw [hαe, hye] at p3
    exact mn_output P k n A α y _ p1 p2 p3
  unfold dec at h ⊢
  simp only [h1, h2, h3, h4, h5, h6, h7] at h ⊢
  split_ifs at h ⊢ with c1 c2 c3
  · refine mn_output P k n A α y [] (by simp) (by simp) (fun f => ?_)
    simp only [List.map_nil, List.not_mem_nil, false_iff]
    intro ⟨_, hag⟩
    have := mn_agreement_le α y f
    omega
  · have hb := candBF_spec rep pad k c3
    exact fin _ hb.1 (fun f hf _ => hb.2 f hf)
  · have hg := mn_head_good (0, 0, 0) (by simpa using c2)
    have ha := algCands_complete rep (labs P α) (labs P y) hal hyl hinj k A hkc pad _ hg
    exact fin _ ha.1 ha.2

end Sound

theorem dec_eff (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ c e N : ℕ, 0 < N ∧ ∀ (F : Type) [Field F] [Fintype F] (P : FieldPresentation F)
      (k n A : ℕ) (α y : Fin n → F),
      N ≤ k → N ≤ n → ρ ≤ (k : ℝ) / n → A ≤ n + 1 → ((k : ℝ) * (1 + ε) ≤ A ∨ A = n + 1) →
      Function.Injective α → ∀ pad : List Unit, c * Fintype.card F ^ e ≤ pad.length →
      (dec (decoderInput P k n A α y, pad)).1 = true := by
  obtain ⟨c, e, N, hN, H⟩ := good_exists ε ρ hε hρ
  refine ⟨c, e, N, hN, ?_⟩
  intro F _ _ P k n A α y hNk hNn hρk hA hcap hα pad hpad
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := parse_input P k n A α y
  have hnq : n ≤ Fintype.card F := by
    simpa using Fintype.card_le_of_injective α hα
  unfold dec
  simp only [h1, h2, h3, h4, h5, h6, h7]
  by_cases hnA : n < A
  · simp [hnA]
  · have hAn : A ≤ n := by omega
    have hcap' : (k : ℝ) * (1 + ε) ≤ A := by
      rcases hcap with h | h
      · exact h
      · omega
    obtain ⟨τ, hτ, hg⟩ := H (Fintype.card F) k n A hNk hNn hρk hcap' hAn hnq pad hpad
    have hne : ((tuples pad).filter (good pad (Fintype.card F) k n A)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      exact ⟨τ, List.mem_filter.2 ⟨hτ, hg⟩⟩
    simp [hnA, hne]

end RSC
end

section
namespace RSC

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

abbrev St := List Bool × List Unit

def stepF (x : St) : List Bool ⊕ St :=
  if (dec x).1 then .inl (dec x).2 else .inr (x.1, x.2 ++ x.2)

abbrev eSt : St → List Bool := enc

noncomputable def stepProg : PolyProgram eSt (encodeLoop eSt id) stepF := by
  let D : PolyProgram eSt (encodePair encodeBool (encodeList encodeBool)) dec := poly_dec.program
  let test := D.comp (PolyProgram.fst encodeBool (encodeList encodeBool))
  let done := ((D.comp (PolyProgram.snd encodeBool (encodeList encodeBool))).comp
    BooleanLists.unpackProgram).comp (PolyProgram.injectLeft eSt id)
  let p1 := PolyProgram.fst (encodeList encodeBool) (encodeList (fun _ : Unit => ([] : List Bool)))
  let p2 := PolyProgram.snd (encodeList encodeBool) (encodeList (fun _ : Unit => ([] : List Bool)))
  let dbl := (p2.fanout p2).comp (PolyProgram.listAppend (fun _ : Unit => ([] : List Bool)) ())
  let recur := (p1.fanout dbl).comp (PolyProgram.injectRight eSt id)
  exact (PolyProgram.ite test recur done).congr _ (fun s => by
    by_cases h : (dec s).1 <;> simp [stepF, h])

noncomputable def initProg : PolyProgram id eSt (fun w : List Bool => (w, [()])) :=
  (BooleanLists.packProgram.fanout
    (PolyProgram.constant id (encodeList (fun _ : Unit => ([] : List Bool))) [()])).congr _
    (fun _ => rfl)

noncomputable def Mdec : Machine := Compose.machine initProg.machine (Loop.machine stepProg.machine)

theorem mm_lenU (p : List Unit) : (encodeList (fun _ : Unit => ([] : List Bool)) p).length = p.length := by
  induction p with
  | nil => rfl
  | cons u p ih => rw [EncodedList.cons_length, ih]; simp <;> omega

theorem mm_lenB (w : List Bool) : (encodeList encodeBool w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [EncodedList.cons_length, ih]; simp [encodeBool]; ring

theorem mm_lenSt (w : List Bool) (p : List Unit) : (eSt (w, p)).length = 6 * w.length + 1 + p.length := by
  show (encodePair (encodeList encodeBool) (encodeList (fun _ : Unit => ([] : List Bool))) (w, p)).length = _
  rw [encodePair_length, mm_lenU, mm_lenB]; ring

theorem loop_run (w : List Bool) (L0 : ℕ)
    (hterm : ∀ pad : List Unit, L0 ≤ pad.length → (dec (w, pad)).1 = true) :
    ∀ (m : ℕ) (pad : List Unit), L0 - pad.length ≤ m → 1 ≤ pad.length → pad.length ≤ 2 * L0 + 1 →
      ∃ (nn : ℕ) (pad' : List Unit), nn ≤ L0 - pad.length + 1 ∧ (dec (w, pad')).1 = true ∧
        BoundedRun eSt stepF (6 * w.length + 2 * L0 + 2) nn (w, pad) (dec (w, pad')).2 := by
  intro m
  induction m with
  | zero =>
      intro pad hm h1 h2
      have hf := hterm pad (by omega)
      refine ⟨1, pad, by omega, hf, BoundedRun.stop ?_ (by simp [stepF, hf])⟩
      rw [mm_lenSt]; omega
  | succ m ih =>
      intro pad hm h1 h2
      by_cases hf : (dec (w, pad)).1 = true
      · refine ⟨1, pad, by omega, hf, BoundedRun.stop ?_ (by simp [stepF, hf])⟩
        rw [mm_lenSt]; omega
      · have hlt : pad.length < L0 := by
          by_contra hc
          exact hf (hterm pad (by omega))
        obtain ⟨nn, pad', hnn, hf', hr⟩ := ih (pad ++ pad) (by simp; omega) (by simp; omega)
          (by simp; omega)
        refine ⟨nn + 1, pad', ?_, hf', BoundedRun.step ?_ (by simp [stepF, hf]) hr⟩
        · simp at hnn; omega
        · rw [mm_lenSt]; omega

noncomputable def Tb (L L0 : ℕ) : ℕ :=
  initProg.time.eval L + 2 * (6 * L + 2) + 2 +
    (L0 + 1) * (stepProg.time.eval (6 * L + 2 * L0 + 2) +
      2 * stepProg.sizeBound.eval (6 * L + 2 * L0 + 2) + 3)

theorem Tb_mono {L L' L0 L0' : ℕ} (h : L ≤ L') (h0 : L0 ≤ L0') : Tb L L0 ≤ Tb L' L0' := by
  unfold Tb
  have hS : 6 * L + 2 * L0 + 2 ≤ 6 * L' + 2 * L0' + 2 := by omega
  have a1 := polynomial_eval_mono initProg.time h
  have a2 := polynomial_eval_mono stepProg.time hS
  have a3 := polynomial_eval_mono stepProg.sizeBound hS
  have a4 : (L0 + 1) * (stepProg.time.eval (6 * L + 2 * L0 + 2) +
      2 * stepProg.sizeBound.eval (6 * L + 2 * L0 + 2) + 3) ≤ (L0' + 1) * (stepProg.time.eval (6 * L' + 2 * L0' + 2) +
      2 * stepProg.sizeBound.eval (6 * L' + 2 * L0' + 2) + 3) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem dec_machine (w : List Bool) (L0 : ℕ)
    (hterm : ∀ pad : List Unit, L0 ≤ pad.length → (dec (w, pad)).1 = true) :
    ∃ (t : ℕ) (pad' : List Unit), (dec (w, pad')).1 = true ∧ t ≤ Tb w.length L0 ∧
      Trace Mdec.step t (Mdec.initialCfg w) (Mdec.finalCfg (dec (w, pad')).2) := by
  have hI := initProg.outputs w
  have tI : Trace initProg.machine.step hI.steps (initProg.machine.initialCfg w)
      (initProg.machine.finalCfg (eSt (w, [()]))) := Trace.of_iterate hI.evals_in_steps
  have h1 : hI.steps ≤ initProg.time.eval w.length := hI.steps_le_m
  obtain ⟨nn, pad', hnn, hf, hrun⟩ := loop_run w L0 hterm _ [()] le_rfl (by simp) (by simp)
  obtain ⟨t2, ht2, tr2⟩ := stepProg.run_loop hrun
  have tr := Compose.run initProg.machine (Loop.machine stepProg.machine) tI tr2
  refine ⟨_, pad', hf, ?_, tr⟩
  rw [mm_lenSt]
  have hnn' : nn ≤ L0 + 1 := by simp at hnn; omega
  have : t2 ≤ (L0 + 1) * stepProg.passTime (6 * w.length + 2 * L0 + 2) :=
    ht2.trans (Nat.mul_le_mul_right _ hnn')
  unfold Tb
  unfold PolyProgram.passTime at this
  simp only [List.length_singleton]
  omega

def PB (g : ℕ → ℕ) : Prop := ∃ D : ℕ, ∀ q : ℕ, 2 ≤ q → g q ≤ q ^ D

theorem mm_poly_bound (p : Polynomial ℕ) : ∃ c : ℕ, ∀ x : ℕ, p.eval x ≤ c * (x + 1) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨c, hc⟩ := hp
      obtain ⟨d, hd⟩ := hq
      refine ⟨c + d, fun x => ?_⟩
      rw [Polynomial.eval_add]
      have h1 : c * (x + 1) ^ c ≤ c * (x + 1) ^ (c + d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : d * (x + 1) ^ d ≤ d * (x + 1) ^ (c + d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      calc p.eval x + q.eval x ≤ c * (x + 1) ^ (c + d) + d * (x + 1) ^ (c + d) :=
            Nat.add_le_add ((hc x).trans h1) ((hd x).trans h2)
        _ = (c + d) * (x + 1) ^ (c + d) := by ring
  | monomial n a =>
      refine ⟨a + n, fun x => ?_⟩
      rw [Polynomial.eval_monomial]
      have h1 : x ^ n ≤ (x + 1) ^ (a + n) :=
        (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.mul_le_mul (by omega) h1

namespace PB

theorem mono {g h : ℕ → ℕ} (hg : PB g) (hh : ∀ q, 2 ≤ q → h q ≤ g q) : PB h := by
  obtain ⟨D, hD⟩ := hg
  exact ⟨D, fun q hq => (hh q hq).trans (hD q hq)⟩

theorem const (c : ℕ) : PB (fun _ => c) :=
  ⟨c, fun q hq => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hq c)⟩

theorem ident : PB (fun q => q) := ⟨1, fun _ _ => by simp⟩

theorem mul {g h : ℕ → ℕ} (hg : PB g) (hh : PB h) : PB (fun q => g q * h q) := by
  obtain ⟨D, hD⟩ := hg
  obtain ⟨E, hE⟩ := hh
  exact ⟨D + E, fun q hq => by rw [pow_add]; exact Nat.mul_le_mul (hD q hq) (hE q hq)⟩

theorem add {g h : ℕ → ℕ} (hg : PB g) (hh : PB h) : PB (fun q => g q + h q) := by
  obtain ⟨D, hD⟩ := hg
  obtain ⟨E, hE⟩ := hh
  refine ⟨D + E + 1, fun q hq => ?_⟩
  have h1 : q ^ D ≤ q ^ (D + E) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : q ^ E ≤ q ^ (D + E) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : q ^ (D + E + 1) = q * q ^ (D + E) := by rw [pow_succ]; ring
  have h4 : 2 * q ^ (D + E) ≤ q * q ^ (D + E) := Nat.mul_le_mul_right _ hq
  have := hD q hq
  have := hE q hq
  show g q + h q ≤ _
  omega

theorem pow {g : ℕ → ℕ} (hg : PB g) (d : ℕ) : PB (fun q => g q ^ d) := by
  induction d with
  | zero => exact (const 1).mono (fun q _ => by simp)
  | succ d ih => exact (ih.mul hg).mono (fun q _ => (pow_succ (g q) d).le)

theorem peval {g : ℕ → ℕ} (hg : PB g) (p : Polynomial ℕ) : PB (fun q => p.eval (g q)) := by
  obtain ⟨c, hc⟩ := mm_poly_bound p
  exact ((const c).mul ((hg.add (const 1)).pow c)).mono (fun q _ => hc (g q))

end PB

def Wq (q : ℕ) : ℕ := 4 * (q + 1) ^ 3 + 3 * (q + 1) + 3 + 2 * (q + 1) * (q + 1)

theorem PB_Wq : PB Wq := by
  have h1 : PB (fun q => q + 1) := PB.ident.add (PB.const 1)
  exact ((((PB.const 4).mul (h1.pow 3)).add ((PB.const 3).mul h1)).add (PB.const 3)).add
    (((PB.const 2).mul h1).mul h1) |>.mono (fun q _ => le_of_eq (by unfold Wq; ring))

theorem PB_Tb (c1 e1 : ℕ) : PB (fun q => Tb (Wq q) (c1 * q ^ e1)) := by
  have hW := PB_Wq
  have hL := (PB.const c1).mul (PB.ident.pow e1)
  have hS : PB (fun q => 6 * Wq q + 2 * (c1 * q ^ e1) + 2) :=
    (((PB.const 6).mul hW).add ((PB.const 2).mul hL)).add (PB.const 2)
  have := (((hW.peval initProg.time).add ((PB.const 2).mul (((PB.const 6).mul hW).add
    (PB.const 2)))).add (PB.const 2)).add ((hL.add (PB.const 1)).mul
    (((hS.peval stepProg.time).add ((PB.const 2).mul (hS.peval stepProg.sizeBound))).add
      (PB.const 3)))
  exact this.mono (fun q _ => le_of_eq (by unfold Tb; rfl))

theorem mm_card_ge_two (F : Type) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

theorem mm_k_le (F : Type) [Field F] [Fintype F] {k : ℕ} (hk : k < ringChar F) :
    k ≤ Fintype.card F := by
  have h := ringChar.dvd (FiniteField.cast_card_eq_zero F)
  have := Nat.le_of_dvd Fintype.card_pos h
  omega

open RSCapacity.ListDecoding in
theorem capacity_main :
    ∃ decoder : Program, FuzzyExtractors.ImprovedJSFull.Deterministic decoder ∧
      (∀ (F : Type) [Field F] [Fintype F] (P : FieldPresentation F)
        (k n A : ℕ) (α y : Fin n → F),
        0 < k → 0 < n → k < ringChar F → A ≤ n + 1 → Function.Injective α →
        Executes decoder (decoderInput P k n A α y)
          (polynomialOutput P k (decodingTarget k A α y))) ∧
      ∀ ε ρ : ℝ, 0 < ε → 0 < ρ →
        ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
        ∀ (F : Type) [Field F] [Fintype F] (P : FieldPresentation F)
          (k n A : ℕ) (α y : Fin n → F),
          N ≤ k → N ≤ n → k < ringChar F → ρ ≤ (k : ℝ) / n →
          A ≤ n + 1 → ((k : ℝ) * (1 + ε) ≤ A ∨ A = n + 1) →
          Function.Injective α →
          ExecutesWithin decoder (decoderInput P k n A α y)
            (((Fintype.card F : ℕ) : ℝ) ^ C)
            (polynomialOutput P k (decodingTarget k A α y)) := by
  obtain ⟨Pg, hdet, c, hsim⟩ := simulate Mdec
  refine ⟨Pg, hdet, ?_, ?_⟩
  · intro F _ _ P k n A α y _ _ hkc _ hα
    obtain ⟨t, pad', hfl, -, tr⟩ := dec_machine (decoderInput P k n A α y) _
      (fun pad h => dec_term _ pad h)
    obtain ⟨T, hT, -, hout⟩ := hsim _ _ t tr
    exact ⟨T, hT, hout ▸ dec_sound P k n A α y hkc hα pad' hfl⟩
  · intro ε ρ hε hρ
    obtain ⟨c1, e1, N, hN, Heff⟩ := dec_eff ε ρ hε hρ
    obtain ⟨D, hD⟩ : PB (fun q => c * (Tb (Wq q) (c1 * q ^ e1) + Wq q + 1) ^ 3) :=
      (PB.const c).mul ((((PB_Tb c1 e1).add PB_Wq).add (PB.const 1)).pow 3)
    refine ⟨((D + 1 : ℕ) : ℝ), by positivity, N, hN, ?_⟩
    intro F _ _ P k n A α y hNk hNn hkc hρk hA hcap hα
    set q := Fintype.card F with hqdef
    have hq2 : 2 ≤ q := mm_card_ge_two F
    have hnq : n ≤ q := by simpa using Fintype.card_le_of_injective α hα
    have hkq : k ≤ q := mm_k_le F hkc
    obtain ⟨t, pad', hfl, ht, tr⟩ := dec_machine (decoderInput P k n A α y) (c1 * q ^ e1)
      (fun pad h => Heff F P k n A α y hNk hNn hρk hA hcap hα pad h)
    obtain ⟨T, hT, hTb, hout⟩ := hsim _ _ t tr
    have hlen : (decoderInput P k n A α y).length ≤ Wq q := by
      have := input_length P k n A α y
      have h2 : 2 * n * (q + 1) ≤ 2 * (q + 1) * (q + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      unfold Wq
      rw [← hqdef] at this
      omega
    have hTq : T ≤ q ^ (D + 1) := by
      have h1 : t ≤ Tb (Wq q) (c1 * q ^ e1) := ht.trans (Tb_mono hlen le_rfl)
      have h2 : c * (t + (decoderInput P k n A α y).length + 1) ^ 3 ≤
          c * (Tb (Wq q) (c1 * q ^ e1) + Wq q + 1) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      exact hTb.trans (h2.trans ((hD q hq2).trans (Nat.pow_le_pow_right (by omega) (by omega))))
    refine ⟨T, hT, ?_, hout ▸ dec_sound P k n A α y hkc hα pad' hfl⟩
    rw [Real.rpow_natCast]
    exact_mod_cast hTq

end RSC
end

section
open RSCapacity.ListDecoding
theorem solution :
    ∃ decoder : Program, FuzzyExtractors.ImprovedJSFull.Deterministic decoder ∧
      (∀ (F : Type) [Field F] [Fintype F] (P : FieldPresentation F)
        (k n A : ℕ) (α y : Fin n → F),
        0 < k → 0 < n → k < ringChar F → A ≤ n + 1 → Function.Injective α →
        Executes decoder (decoderInput P k n A α y)
          (polynomialOutput P k (decodingTarget k A α y))) ∧
      ∀ ε ρ : ℝ, 0 < ε → 0 < ρ →
        ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
        ∀ (F : Type) [Field F] [Fintype F] (P : FieldPresentation F)
          (k n A : ℕ) (α y : Fin n → F),
          N ≤ k → N ≤ n → k < ringChar F → ρ ≤ (k : ℝ) / n →
          A ≤ n + 1 → ((k : ℝ) * (1 + ε) ≤ A ∨ A = n + 1) →
          Function.Injective α →
          ExecutesWithin decoder (decoderInput P k n A α y)
            (((Fintype.card F : ℕ) : ℝ) ^ C)
            (polynomialOutput P k (decodingTarget k A α y)) :=
  RSC.capacity_main
end
