-- Prove2me | solution 1 for PartialHomog.Threshold.removable_gate_replacement
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:36:01.788007+00:00
-- url     : https://prove2.me/submissions/acefb4ab-a6a0-4908-b1d0-b0acf24a803b

import Mathlib
import Definitions.hex_dd.hex_96.Def_PartialHomog_Threshold_Components
import Definitions.hex_4b.hex_1d.Def_PartialHomog_Threshold_Circuit
import Definitions.hex_49.hex_8e.Def_PartialHomog_Threshold_ProductGates

open MvPolynomial

open PartialHomog.Threshold

namespace P2M_8b95ef02

variable {R : Type*} [CommRing R] {N K : ℕ}

lemma value_var (Φ : Circuit R N K) (v : Fin Φ.size) (a : Fin N) (h : Φ.gate v = .var a) :
    Φ.value v = X a := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma value_const (Φ : Circuit R N K) (v : Fin Φ.size) (c : R) (h : Φ.gate v = .const c) :
    Φ.value v = C c := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma value_sum (Φ : Circuit R N K) (v : Fin Φ.size) (terms : List (R × Fin v.val))
    (h : Φ.gate v = .sum terms) :
    Φ.value v = (terms.map fun e => e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩).sum := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma value_prod (Φ : Circuit R N K) (v : Fin Φ.size) (args : List (Fin v.val))
    (hargs : 2 ≤ args.length) (h : Φ.gate v = .prod args hargs) :
    Φ.value v = (args.map fun u => Φ.value ⟨u.val, lt_trans u.isLt v.isLt⟩).prod := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma prodInputs_of_prod (Φ : Circuit R N K) (v : Fin Φ.size) (args : List (Fin v.val))
    (hargs : 2 ≤ args.length) (h : Φ.gate v = .prod args hargs) :
    Φ.prodInputs v = args.map fun u => ⟨u.val, lt_trans u.isLt v.isLt⟩ := by
  unfold Circuit.prodInputs
  rw [h]
  rfl

lemma exists_prod_of_isProdGate (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v) :
    ∃ args : List (Fin v.val), ∃ hargs : 2 ≤ args.length, Φ.gate v = .prod args hargs := by
  unfold Circuit.IsProdGate at hv
  revert hv
  rcases Φ.gate v with a | c | terms | ⟨args, hargs⟩
  · simp [Gate.isProd]
  · simp [Gate.isProd]
  · simp [Gate.isProd]
  · intro _; exact ⟨args, hargs, rfl⟩

lemma value_prod_eq (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v) :
    Φ.value v = ∏ k : Fin (Φ.prodInputs v).length, Φ.value (Φ.prodInputs v)[k] := by
  obtain ⟨args, hargs, hg⟩ := exists_prod_of_isProdGate Φ v hv
  show Φ.value v = ∏ k : Fin (Φ.prodInputs v).length, Φ.value (Φ.prodInputs v)[k.val]
  rw [Fin.prod_univ_fun_getElem (Φ.prodInputs v) Φ.value]
  rw [value_prod Φ v args hargs hg, prodInputs_of_prod Φ v args hargs hg, List.map_map]
  rfl

lemma length_prodInputs (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v) :
    2 ≤ (Φ.prodInputs v).length := by
  obtain ⟨args, hargs, hg⟩ := exists_prod_of_isProdGate Φ v hv
  rw [prodInputs_of_prod Φ v args hargs hg, List.length_map]
  exact hargs

lemma lt_of_mem_prodInputs (Φ : Circuit R N K) (v w : Fin Φ.size) (hw : w ∈ Φ.prodInputs v) :
    w.val < v.val := by
  unfold Circuit.prodInputs at hw
  rw [List.mem_map] at hw
  obtain ⟨u, _, rfl⟩ := hw
  exact u.isLt

lemma isConstPoly_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin N) R)
    (h : ∀ i ∈ s, IsConstPoly (f i)) : IsConstPoly (∏ i ∈ s, f i) := by
  refine Finset.prod_induction f IsConstPoly ?_ ?_ h
  · rintro a b ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c * d, by rw [C_mul]⟩
  · exact ⟨1, by rw [C_1]⟩

lemma exists_smul_of_removable (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsRemovable v) :
    ∃ k : Fin (Φ.prodInputs v).length, ∃ c : R, Φ.value v = c • Φ.value (Φ.prodInputs v)[k] := by
  obtain ⟨hprod, h0 | hpair⟩ := hv
  · have hlen := length_prodInputs Φ v hprod
    refine ⟨⟨0, by omega⟩, 0, ?_⟩
    rw [h0, zero_smul]
  · -- find an index `k` such that every other input is constant
    have hk : ∃ k : Fin (Φ.prodInputs v).length,
        ∀ l, l ≠ k → IsConstPoly (Φ.value (Φ.prodInputs v)[l]) := by
      by_cases hex : ∃ k : Fin (Φ.prodInputs v).length, ¬ IsConstPoly (Φ.value (Φ.prodInputs v)[k])
      · obtain ⟨k, hk⟩ := hex
        refine ⟨k, fun l hl => ?_⟩
        rcases hpair k l (Ne.symm hl) with h | h
        · exact absurd h hk
        · exact h
      · simp only [not_exists, not_not] at hex
        have hlen := length_prodInputs Φ v hprod
        exact ⟨⟨0, by omega⟩, fun l _ => hex l⟩
    obtain ⟨k, hk⟩ := hk
    obtain ⟨c, hc⟩ := isConstPoly_prod (Finset.univ.erase k)
      (fun l => Φ.value (Φ.prodInputs v)[l])
      (fun l hl => hk l (Finset.ne_of_mem_erase hl))
    refine ⟨k, c, ?_⟩
    rw [value_prod_eq Φ v hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hc,
      smul_eq_C_mul, mul_comm]

lemma exists_input_smul (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsRemovable v) :
    ∃ u : Fin v.val, ∃ c : R, Φ.value v = c • Φ.value ⟨u.val, lt_trans u.isLt v.isLt⟩ := by
  obtain ⟨k, c, hc⟩ := exists_smul_of_removable Φ v hv
  have hlt := lt_of_mem_prodInputs Φ v _ (List.getElem_mem k.isLt)
  refine ⟨⟨((Φ.prodInputs v)[k]).val, hlt⟩, c, ?_⟩
  rw [hc]

open Classical in
/-- the replacement gate -/
noncomputable def newGate (Φ : Circuit R N K) (v : Fin Φ.size) : Gate R N v.val :=
  if h : Φ.IsRemovable v then
    .sum [((exists_input_smul Φ v h).choose_spec.choose, (exists_input_smul Φ v h).choose)]
  else Φ.gate v

/-- the new circuit -/
@[reducible] noncomputable def newCircuit (Φ : Circuit R N K) : Circuit R N K where
  size := Φ.size
  gate := newGate Φ
  out := Φ.out

lemma newCircuit_gate_of_not (Φ : Circuit R N K) (v : Fin Φ.size) (h : ¬ Φ.IsRemovable v) :
    (newCircuit Φ).gate v = Φ.gate v := by
  show newGate Φ v = Φ.gate v
  unfold newGate
  rw [dif_neg h]

lemma newCircuit_value (Φ : Circuit R N K) :
    ∀ v : Fin Φ.size, (newCircuit Φ).value v = Φ.value v := by
  intro ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hrem : Φ.IsRemovable ⟨n, hn⟩
    · have hspec := (exists_input_smul Φ ⟨n, hn⟩ hrem).choose_spec.choose_spec
      have hg : (newCircuit Φ).gate ⟨n, hn⟩ = .sum
          [((exists_input_smul Φ ⟨n, hn⟩ hrem).choose_spec.choose,
            (exists_input_smul Φ ⟨n, hn⟩ hrem).choose)] := by
        show newGate Φ ⟨n, hn⟩ = _
        unfold newGate
        rw [dif_pos hrem]
      rw [value_sum (newCircuit Φ) ⟨n, hn⟩ _ hg]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      refine Eq.trans ?_ hspec.symm
      congr 1
      exact ih _ (exists_input_smul Φ ⟨n, hn⟩ hrem).choose.isLt _
    · have hg := newCircuit_gate_of_not Φ ⟨n, hn⟩ hrem
      rcases hΦ : Φ.gate ⟨n, hn⟩ with a | c | terms | ⟨args, hargs⟩
      · rw [value_var _ _ a (hg.trans hΦ), value_var _ _ a hΦ]
      · rw [value_const _ _ c (hg.trans hΦ), value_const _ _ c hΦ]
      · rw [value_sum (newCircuit Φ) ⟨n, hn⟩ terms (hg.trans hΦ), value_sum Φ ⟨n, hn⟩ terms hΦ]
        congr 1
        apply List.map_congr_left
        intro e _
        congr 1
        exact ih _ e.2.isLt _
      · rw [value_prod (newCircuit Φ) ⟨n, hn⟩ args hargs (hg.trans hΦ),
          value_prod Φ ⟨n, hn⟩ args hargs hΦ]
        congr 1
        apply List.map_congr_left
        intro u _
        exact ih _ u.isLt _

lemma newCircuit_isProdGate (Φ : Circuit R N K) (v : Fin Φ.size) :
    (newCircuit Φ).IsProdGate v ↔ (Φ.IsProdGate v ∧ ¬ Φ.IsRemovable v) := by
  by_cases hrem : Φ.IsRemovable v
  · have hg : (newCircuit Φ).gate v = .sum
          [((exists_input_smul Φ v hrem).choose_spec.choose,
            (exists_input_smul Φ v hrem).choose)] := by
      show newGate Φ v = _
      unfold newGate
      rw [dif_pos hrem]
    unfold Circuit.IsProdGate
    rw [hg]
    simp [Gate.isProd, hrem]
  · have hg := newCircuit_gate_of_not Φ v hrem
    unfold Circuit.IsProdGate
    rw [hg]
    simp [hrem]

lemma newCircuit_prodInputs (Φ : Circuit R N K) (v : Fin Φ.size) (h : ¬ Φ.IsRemovable v) :
    (newCircuit Φ).prodInputs v = Φ.prodInputs v := by
  unfold Circuit.prodInputs
  rw [newCircuit_gate_of_not Φ v h]

lemma transfer_pairs {n : ℕ} (l l' : List (Fin n)) (hl : l = l')
    (f g : Fin n → MvPolynomial (Fin N) R) (hfg : ∀ x, f x = g x)
    (h : ∀ i j : Fin l.length, i ≠ j → IsConstPoly (f l[i]) ∨ IsConstPoly (f l[j])) :
    ∀ i j : Fin l'.length, i ≠ j → IsConstPoly (g l'[i]) ∨ IsConstPoly (g l'[j]) := by
  subst hl
  intro i j hij
  rw [← hfg, ← hfg]
  exact h i j hij

lemma newCircuit_not_removable (Φ : Circuit R N K) (v : Fin Φ.size) :
    ¬ (newCircuit Φ).IsRemovable v := by
  intro hrem
  have hprod : (newCircuit Φ).IsProdGate v := hrem.1
  rw [newCircuit_isProdGate] at hprod
  obtain ⟨hprodΦ, hnot⟩ := hprod
  apply hnot
  have hval := newCircuit_value Φ
  have hpi := newCircuit_prodInputs Φ v hnot
  unfold Circuit.IsRemovable at hrem
  obtain ⟨_, hrem⟩ := hrem
  refine ⟨hprodΦ, ?_⟩
  rcases hrem with h0 | hpair
  · left
    rw [← hval]
    exact h0
  · right
    exact transfer_pairs _ _ hpi _ _ hval hpair

end P2M_8b95ef02

open P2M_8b95ef02 in
theorem solution {R : Type*} [CommRing R] {N K : ℕ} (Φ : Circuit R N K) :
    ∃ Ψ : Circuit R N K, ∃ h : Ψ.size = Φ.size,
      (∀ t : Fin Ψ.size, Ψ.value t = Φ.value (Fin.cast h t)) ∧
      (∀ s : Fin K, Fin.cast h (Ψ.out s) = Φ.out s) ∧
      (∀ t : Fin Ψ.size,
        Ψ.IsProdGate t ↔ (Φ.IsProdGate (Fin.cast h t) ∧ ¬ Φ.IsRemovable (Fin.cast h t))) ∧
      ∀ t : Fin Ψ.size, ¬ Ψ.IsRemovable t := by
  refine ⟨newCircuit Φ, rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    exact newCircuit_value Φ t
  · intro s
    rfl
  · intro t
    exact newCircuit_isProdGate Φ t
  · intro t
    exact newCircuit_not_removable Φ t

