-- Prove2me | solution 1 for ChoresWMMS.instance_equiv_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:06:49.846428+00:00
-- url     : https://prove2.me/submissions/234bfc7f-6f23-429a-8f5a-5d179945feae

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

namespace EQV

lemma sup'_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) (g : β → ℝ) :
    (univ : Finset α).sup' univ_nonempty (fun a => g (e a)) =
      (univ : Finset β).sup' univ_nonempty g := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a _ => Finset.le_sup' g (mem_univ (e a))
  · refine Finset.sup'_le _ _ fun b _ => ?_
    rw [show g b = (fun a => g (e a)) (e.symm b) by simp]
    exact Finset.le_sup' (fun a => g (e a)) (mem_univ (e.symm b))

lemma inf'_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) (g : β → ℝ) :
    (univ : Finset α).inf' univ_nonempty (fun a => g (e a)) =
      (univ : Finset β).inf' univ_nonempty g := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun b _ => ?_
    rw [show g b = (fun a => g (e a)) (e.symm b) by simp]
    exact Finset.inf'_le (fun a => g (e a)) (mem_univ (e.symm b))
  · exact Finset.le_inf' _ _ fun a _ => Finset.inf'_le g (mem_univ (e a))

end EQV

theorem solution {N M N' M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype N'] [DecidableEq N'] [Nonempty N'] [Fintype M'] [DecidableEq M']
    (I : Instance N M) (e : N' ≃ N) (f : M' ≃ M) :
    (∀ i, WMMS (⟨fun j => I.w (e j), fun j x => I.v (e j) (f x)⟩ : Instance N' M') i
        = WMMS I (e i)) ∧
      ∀ (α : ℝ) (A : M' → N'),
        IsApproxWMMS (⟨fun j => I.w (e j), fun j x => I.v (e j) (f x)⟩ : Instance N' M') α A ↔
          IsApproxWMMS I α (fun y => e (A (f.symm y))) := by
  set I' : Instance N' M' := ⟨fun j => I.w (e j), fun j x => I.v (e j) (f x)⟩ with hI'
  -- the transported allocation
  have hcost : ∀ (A : M' → N') (i j : N'),
      I'.cost i (bundle A j) = I.cost (e i) (bundle (fun y => e (A (f.symm y))) (e j)) := by
    intro A i j
    unfold Instance.cost bundle
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Equiv.sum_comp f]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hI', e.injective.eq_iff]
  have hunf : ∀ (A : M' → N') (i : N'),
      unfairness I' i A = unfairness I (e i) (fun y => e (A (f.symm y))) := by
    intro A i
    unfold unfairness
    simp_rw [hcost]
    exact EQV.sup'_equiv e
      (fun j => I.cost (e i) (bundle (fun y => e (A (f.symm y))) j) / I.w j)
  -- allocations correspond
  let T : (M' → N') ≃ (M → N) :=
    { toFun := fun A y => e (A (f.symm y))
      invFun := fun B x => e.symm (B (f x))
      left_inv := fun A => by funext x; simp
      right_inv := fun B => by funext y; simp }
  have hW : ∀ i, WMMS I' i = WMMS I (e i) := by
    intro i
    unfold WMMS
    simp_rw [hunf]
    congr 1
    exact EQV.inf'_equiv T (fun B => unfairness I (e i) B)
  refine ⟨hW, fun α A => ?_⟩
  constructor
  · intro h j
    have := h (e.symm j)
    rw [hcost, hW] at this
    simpa using this
  · intro h i
    have := h (e i)
    rw [hcost, hW]
    exact this
