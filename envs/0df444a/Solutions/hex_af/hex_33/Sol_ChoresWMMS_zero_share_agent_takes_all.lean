-- Prove2me | solution 1 for ChoresWMMS.zero_share_agent_takes_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:53:27.23411+00:00
-- url     : https://prove2.me/submissions/ec19caeb-9b9e-48d8-b34c-93bc23b59157

import Theorems.hex_4c.hex_5f.Thm_ChoresWMMS_wmms_zero_iff

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) (h0 : WMMS I i = 0) :
    IsApproxWMMS I 1 (fun _ => i) := by
  have hW : ∀ j, 0 ≤ WMMS I j := by
    intro j
    unfold WMMS
    apply mul_nonneg (hI.1 j).le
    apply le_inf'
    intro B _
    apply le_trans _ (le_sup' (fun k => I.cost j (bundle B k) / I.w k) (mem_univ j))
    exact div_nonneg (sum_nonneg (fun e _ => hI.2 j e)) (hI.1 j).le
  have hz := ChoresWMMS.wmms_zero_iff I hI.1 i (hI.2 i)
  have hcost : I.cost i univ = 0 := hz.1.mp h0
  intro j
  by_cases hj : j = i
  · subst hj
    have hb : bundle (fun _ : M => j) j = univ := by
      ext e; simp [bundle]
    rw [hb, hcost, one_mul]
    exact hW j
  · have hb : bundle (fun _ : M => i) j = ∅ := by
      ext e; simp [bundle, Ne.symm hj]
    rw [hb]
    simp only [Instance.cost, sum_empty, one_mul]
    exact hW j
