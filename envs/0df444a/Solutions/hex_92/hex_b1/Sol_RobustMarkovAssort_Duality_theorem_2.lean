-- Prove2me | solution 1 for RobustMarkovAssort.Duality.theorem_2
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:38:07.288246+00:00
-- url     : https://prove2.me/submissions/cf60c3b7-309e-4a83-8606-b63c86424497

import Definitions.hex_35.hex_71.Def_RobustMarkovAssort_Duality_GeneralPrograms

open RobustMarkovAssort.Duality

universe u

private def openRowsModel : GeneralModel 2 (ULift.{u} ℝ) where
  r := fun _ => 0
  r_nonneg := fun _ => le_rfl
  U := {p | 0 ≤ p.down ∧ p.down < 1}
  U_nonempty := ⟨⟨0⟩, by constructor <;> norm_num⟩
  lam := fun _ _ => 1
  A := fun p i j => if i = 0 then (if j = 0 then 1 else -p.down)
    else if j = 0 then 0 else 1
  b := fun _ _ => 0

private theorem open_rows_zero_U : (⟨0⟩ : ULift.{u} ℝ) ∈ openRowsModel.{u}.U := by
  constructor <;> norm_num

@[simp] private theorem open_rows_obj (p : ULift.{u} ℝ) (v : Vec 2) :
    ∑ i, openRowsModel.{u}.lam p i * v i = v 0 + v 1 := by
  simp [openRowsModel, Fin.sum_univ_two]

@[simp] private theorem open_rows_row0 (p : ULift.{u} ℝ) (v : Vec 2) :
    rowExpression openRowsModel.{u} p v 0 = p.down * v 1 := by
  have hs : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [rowExpression, hs, openRowsModel]

@[simp] private theorem open_rows_row1 (p : ULift.{u} ℝ) (v : Vec 2) :
    rowExpression openRowsModel.{u} p v 1 = 0 := by
  have hs : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [rowExpression, hs, openRowsModel]

private theorem open_rows_A3 : Assumption3 openRowsModel.{u} := by
  intro p hp i
  norm_num [openRowsModel]

private theorem open_rows_A4 : Assumption4 openRowsModel.{u} := by
  intro p hp
  have hp0 : 0 ≤ p.down := hp.1
  have hp1 : p.down < 1 := hp.2
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [openRowsModel]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [openRowsModel]
  · intro i
    fin_cases i <;> simp [openRowsModel, Fin.sum_univ_two] <;> linarith

private theorem open_rows_weight (v : Vec 2) :
    WeightMin openRowsModel.{u} v (v 0 + v 1) := by
  constructor
  · exact ⟨⟨0⟩, open_rows_zero_U.{u}, open_rows_obj.{u} _ _⟩
  · rintro z ⟨p, hp, rfl⟩
    change v 0 + v 1 ≤ ∑ i, openRowsModel.{u}.lam p i * v i
    rw [open_rows_obj.{u}]

private theorem open_rows_row_zero (i : Fin 2) :
    RowMin openRowsModel.{u} (0 : Vec 2) i 0 := by
  constructor
  · refine ⟨⟨0⟩, open_rows_zero_U.{u}, ?_⟩
    fin_cases i <;> simp
  · rintro z ⟨p, hp, rfl⟩
    fin_cases i <;> simp

private theorem open_rows_dual_zero (p : ULift.{u} ℝ) :
    DualFeasible openRowsModel.{u} p (0 : Vec 2) := by
  constructor
  · intro i
    exact le_rfl
  · intro i
    simp [openRowsModel]

private theorem open_rows_sep_dual_zero :
    SeparatedDual openRowsModel.{u} (0 : Vec 2) :=
  ⟨fun _ => le_rfl, fun i => ⟨0, open_rows_row_zero.{u} i, le_rfl⟩⟩

private theorem open_rows_balance_zero (p : ULift.{u} ℝ) (S : Assortment 2) :
    Balance openRowsModel.{u}.r (openRowsModel.{u}.A p) (openRowsModel.{u}.b p) S (0 : Vec 2) := by
  constructor
  · intro i hi
    rfl
  · intro i hi
    simp [openRowsModel]

private theorem open_rows_sep_balance_zero (S : Assortment 2) :
    SeparatedBalance openRowsModel.{u} S (0 : Vec 2) :=
  ⟨fun _ _ => rfl, fun i _ => open_rows_row_zero.{u} i⟩

private theorem open_rows_balance_eq_zero (p : ULift.{u} ℝ) (S : Assortment 2)
    (v : Vec 2) (hv : Balance openRowsModel.{u}.r (openRowsModel.{u}.A p) (openRowsModel.{u}.b p) S v) :
    v = 0 := by
  have h1 : v 1 = 0 := by
    by_cases hi : (1 : Fin 2) ∈ S
    · exact hv.1 1 hi
    · simpa [openRowsModel, Fin.sum_univ_two] using hv.2 1 hi
  have h0 : v 0 = 0 := by
    by_cases hi : (0 : Fin 2) ∈ S
    · exact hv.1 0 hi
    · simpa [openRowsModel, Fin.sum_univ_two, h1] using hv.2 0 hi
  funext i
  fin_cases i
  · exact h0
  · exact h1

private theorem open_rows_sep_balance_eq_zero (S : Assortment 2) (v : Vec 2)
    (hv : SeparatedBalance openRowsModel.{u} S v) : v = 0 := by
  have h1 : v 1 = 0 := by
    by_cases hi : (1 : Fin 2) ∈ S
    · exact hv.1 1 hi
    · obtain ⟨p, hp, hpv⟩ := (hv.2 1 hi).1
      simpa only [open_rows_row1.{u}] using hpv.symm
  have h0 : v 0 = 0 := by
    by_cases hi : (0 : Fin 2) ∈ S
    · exact hv.1 0 hi
    · obtain ⟨p, hp, hpv⟩ := (hv.2 0 hi).1
      simpa only [open_rows_row0.{u}, h1, mul_zero] using hpv.symm
  funext i
  fin_cases i
  · exact h0
  · exact h1

private theorem open_rows_A5 : Assumption5 openRowsModel.{u} := by
  refine ⟨fun v _ => ⟨v 0 + v 1, open_rows_weight.{u} v⟩, 0, ?_, ?_⟩
  · constructor
    · exact ⟨⟨0⟩, open_rows_zero_U.{u}, 0, open_rows_dual_zero.{u} _, by simp⟩
    · rintro z ⟨p, hp, v, hv, rfl⟩
      rw [open_rows_obj.{u}]
      exact add_nonneg (hv.1 0) (hv.1 1)
  · constructor
    · exact ⟨0, open_rows_sep_dual_zero.{u}, by simpa using open_rows_weight.{u} (0 : Vec 2)⟩
    · rintro z ⟨v, hv, hz⟩
      obtain ⟨p, hp, hpz⟩ := hz.1
      have heq : v 0 + v 1 = z := by simpa only [open_rows_obj.{u}] using hpz
      rw [← heq]
      exact add_nonneg (hv.1 0) (hv.1 1)

private theorem open_rows_A6 : Assumption6 openRowsModel.{u} := by
  intro S
  refine ⟨fun v _ => ⟨v 0 + v 1, open_rows_weight.{u} v⟩, 0, ?_, ?_⟩
  · constructor
    · exact ⟨⟨0⟩, open_rows_zero_U.{u}, 0, open_rows_balance_zero.{u} _ S, by simp⟩
    · rintro z ⟨p, hp, v, hv, rfl⟩
      rw [open_rows_balance_eq_zero.{u} p S v hv]
      simp
  · constructor
    · exact ⟨0, open_rows_sep_balance_zero.{u} S, by simpa using open_rows_weight.{u} (0 : Vec 2)⟩
    · rintro z ⟨v, hv, hz⟩
      have heq : v = 0 := open_rows_sep_balance_eq_zero.{u} S v hv
      subst v
      obtain ⟨p, hp, hpz⟩ := hz.1
      simpa using hpz.le

private def openRowsBad : Vec 2 := fun i => if i = 0 then 0 else -1

private theorem open_rows_no_min (z : ℝ) :
    ¬ RowMin openRowsModel.{u} openRowsBad 0 z := by
  rintro ⟨⟨p, hp, hpz⟩, hleast⟩
  have hp0 : 0 ≤ p.down := hp.1
  have hp1 : p.down < 1 := hp.2
  let q : ULift.{u} ℝ := ⟨(p.down + 1) / 2⟩
  have hq : q ∈ openRowsModel.{u}.U := by
    constructor <;> dsimp [q] <;> linarith
  have hbound := hleast (show rowExpression openRowsModel.{u} q openRowsBad 0 ∈
      (fun a => rowExpression openRowsModel.{u} a openRowsBad 0) '' openRowsModel.{u}.U from
    ⟨q, hq, rfl⟩)
  have hz : -p.down = z := by simpa [openRowsBad] using hpz
  have hbound' : z ≤ -((p.down + 1) / 2) := by simpa [q, openRowsBad] using hbound
  linarith

private theorem open_rows_no_selector (m : Vec 2 → Vec 2) :
    ¬ (∀ v i, RowMin openRowsModel.{u} v i (m v i)) := by
  intro hm
  exact open_rows_no_min.{u} _ (hm openRowsBad 0)

/-- The full counterexample is proved at every universe level. -/
private theorem disproof_all_universes : ¬ (∀ {n : ℕ} {α : Type u} (G : GeneralModel n α),
    Assumption3 G → Assumption4 G → Assumption5 G → Assumption6 G →
    ∃ m : Vec n → Vec n, (∀ v i, RowMin G v i (m v i)) ∧
      ∃ v : Vec n, fixedMap G.r m v = v ∧
        (∀ w, fixedMap G.r m w = w → w = v) ∧
        ∃ z : ℝ, MaxMin G.U (revenue G) z ∧ MinMax G.U (revenue G) z ∧
          MinValue G.U (revenue G (tightSet G.r v)) z) := by
  intro h
  obtain ⟨m, hm, _⟩ := h openRowsModel.{u} open_rows_A3.{u} open_rows_A4.{u} open_rows_A5.{u} open_rows_A6.{u}
  exact open_rows_no_selector.{u} m hm

/-- Explicit universe-0 interface for the verifier; n, the scenario type, the model,
and all assumptions remain under the negation of the universal statement. -/
theorem solution : ¬ (∀ {n : ℕ} {α : Type 0} (G : GeneralModel n α),
    Assumption3 G → Assumption4 G → Assumption5 G → Assumption6 G →
    ∃ m : Vec n → Vec n, (∀ v i, RowMin G v i (m v i)) ∧
      ∃ v : Vec n, fixedMap G.r m v = v ∧
        (∀ w, fixedMap G.r m w = w → w = v) ∧
        ∃ z : ℝ, MaxMin G.U (revenue G) z ∧ MinMax G.U (revenue G) z ∧
          MinValue G.U (revenue G (tightSet G.r v)) z)  := by
  exact disproof_all_universes.{0}
