-- Prove2me | solution 1 for ChoresWMMS.identical_costs_wmms_fair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:59:38.619762+00:00
-- url     : https://prove2.me/submissions/550cfb11-c34c-42e6-ae76-55d15acc2ca8

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hpos : ∀ j, 0 < I.w j)
    (hid : ∀ i j e, I.v i e = I.v j e) :
    (∀ i (B : M → N), IsWMMSDefining I i B → IsApproxWMMS I 1 B) ∧
      ∃ A : M → N, IsApproxWMMS I 1 A := by
  have hcost : ∀ i j S, I.cost i S = I.cost j S := by
    intro i j S; unfold Instance.cost; exact Finset.sum_congr rfl (fun e _ => hid i j e)
  have hU : ∀ i j (A : M → N), unfairness I i A = unfairness I j A := by
    intro i j A; unfold unfairness; simp_rw [hcost i j]
  have hratio : ∀ i j, WMMS I i / I.w i = WMMS I j / I.w j := by
    intro i j; unfold WMMS
    have := hpos i; have := hpos j
    simp_rw [hU i j]; field_simp
  have part1 : ∀ i (B : M → N), IsWMMSDefining I i B → IsApproxWMMS I 1 B := by
    intro i B hB j
    have h := hB j
    rw [hcost i j, hratio i j, div_le_div_iff_of_pos_right (hpos j)] at h
    linarith
  refine ⟨part1, ?_⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
    (fun A => unfairness I i A)
  refine ⟨B, part1 i B ?_⟩
  intro j
  have h1 : WMMS I i / I.w i = unfairness I i B := by
    unfold WMMS; rw [hB]; have := hpos i; field_simp
  rw [h1]
  exact Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (mem_univ j)
