-- Prove2me | solution 1 for ssc_d1_packing_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.077552+00:00
-- url     : https://prove2.me/submissions/27d0d70e-9ba9-4975-ba91-649fa92bcb52

import Definitions.hex_29.hex_28.Def_SscPacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
private theorem scoreAverage {α : Type} [DecidableEq α] {k : ℕ} (f : α → Option (Fin k))
    (v x y : α) (fresh : f v = none) :
    Finset.univ.sum (fun c : Fin k => Ssc.D1.agreeScore (Function.update f v (some c)) x y) =
      k*Ssc.D1.agreeScore f x y := by
  by_cases xy : x=y
  · subst y
    simp [Ssc.D1.agreeScore, nsmul_eq_mul]
  by_cases xv : x=v
  · subst x
    cases h : f y <;> simp [Ssc.D1.agreeScore, xy, fresh, h, Function.update_of_ne (Ne.symm xy)]
  by_cases yv : y=v
  · subst y
    cases h : f x <;> simp [Ssc.D1.agreeScore, xy, fresh, h]
  simp [Ssc.D1.agreeScore, Function.update_of_ne xv, Function.update_of_ne yv, nsmul_eq_mul]

private theorem best_le {k : ℕ} (cost : Fin k → ℕ) (zero : Fin k) (cs : List (Fin k)) :
    cost (Ssc.D1.bestLabel cost zero cs) ≤ cost zero ∧
      ∀ c ∈ cs, cost (Ssc.D1.bestLabel cost zero cs) ≤ cost c := by
  induction cs with
  | nil => simp [Ssc.D1.bestLabel]
  | cons c cs ih =>
    by_cases le : cost c ≤ cost (Ssc.D1.bestLabel cost zero cs)
    · simp only [Ssc.D1.bestLabel, if_pos le, List.mem_cons]
      exact ⟨le.trans ih.1, fun d h => h.elim (fun eq => eq ▸ Nat.le_refl _) (fun hd => le.trans (ih.2 d hd))⟩
    · simp only [Ssc.D1.bestLabel, if_neg le, List.mem_cons]
      exact ⟨ih.1, fun d h => h.elim (fun eq => eq ▸ Nat.le_of_not_ge le) (ih.2 d)⟩

private theorem fillScore {α : Type} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (cost : (α → Option (Fin k)) → ℕ)
    (avg : ∀ f v, f v = none → Finset.univ.sum (fun c => cost (Function.update f v (some c))) =
       k*cost f) (vs : List α) (f : α → Option (Fin k)) :
    cost (Ssc.D1.fillLabels hk cost vs f) ≤ cost f ∧
      ∀ x, x ∈ vs ∨ (f x).isSome → ((Ssc.D1.fillLabels hk cost vs f) x).isSome := by
  induction vs generalizing f with
  | nil => simp [Ssc.D1.fillLabels]
  | cons v vs ih =>
    by_cases old : (f v).isSome
    · rw [Ssc.D1.fillLabels, if_pos old]
      refine ⟨(ih f).1, ?_⟩
      intro x hx
      apply (ih f).2
      rcases hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | h
        · exact Or.inr old
        · exact Or.inl h
      · exact Or.inr hx
    · have fresh : f v = none := by cases h : f v <;> simp_all
      let next := fun c => Function.update f v (some c)
      let best := Ssc.D1.bestLabel (fun c => cost (next c)) ⟨0,hk⟩ (List.finRange k)
      have lower : cost (next best) ≤ cost f := by
        let : Inhabited (Fin k) := ⟨⟨0,hk⟩⟩
        by_contra! big
        have all (c : Fin k) : cost f < cost (next c) :=
          big.trans_le ((best_le (fun a => cost (next a)) ⟨0,hk⟩ (List.finRange k)).2 c (List.mem_finRange _))
        have strict := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin k)) (fun c _ => all c)
        have eq : Finset.univ.sum (fun c => cost (next c)) = k*cost f := avg f v fresh
        rw [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at strict
        exact (Nat.lt_irrefl _) strict
      rw [Ssc.D1.fillLabels, if_neg old]
      refine ⟨(ih (next best)).1.trans lower, ?_⟩
      intro x hx
      apply (ih (next best)).2
      by_cases same : x=v
      · subst x
        exact Or.inr (by simp [next])
      · rcases hx with hx | hx
        · exact Or.inl ((List.mem_cons.mp hx).resolve_left same)
        · exact Or.inr (by simpa [next, Function.update_of_ne same] using hx)

private theorem leftAverage {l r e k : ℕ} (ends : Fin e → Fin l × Fin r)
    (L : Fin l → Option (Fin k)) (R : Fin r → Option (Fin k)) (v : Fin l) (fresh : L v = none) :
    Finset.univ.sum (fun c => Ssc.D1.score ends (Function.update L v (some c)) R) =
      k*Ssc.D1.score ends L R := by
  unfold Ssc.D1.score
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, scoreAverage L v _ _ fresh, Nat.mul_assoc]

private theorem rightAverage {l r e k : ℕ} (ends : Fin e → Fin l × Fin r)
    (L : Fin l → Option (Fin k)) (R : Fin r → Option (Fin k)) (v : Fin r) (fresh : R v = none) :
    Finset.univ.sum (fun c => Ssc.D1.score ends L (Function.update R v (some c))) =
      k*Ssc.D1.score ends L R := by
  unfold Ssc.D1.score
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, scoreAverage R v _ _ fresh]
  ring

theorem solution {l r e : ℕ} (ends : Fin e → Fin l × Fin r) (k : ℕ) (hk : 0 < k) :
    (k*k)*Ssc.D1.collisions ends (Ssc.D1.greedyColoring ends k hk) ≤
      Ssc.D1.score ends (fun _ => none : Fin l → Option (Fin k)) (fun _ => none : Fin r → Option (Fin k)) := by
  classical
  let R₀ : Fin r → Option (Fin k) := fun _ => none
  let L₀ : Fin l → Option (Fin k) := fun _ => none
  let L := Ssc.D1.fillLabels hk (fun f => Ssc.D1.score ends f R₀) (List.finRange l) L₀
  let R := Ssc.D1.fillLabels hk (fun f => Ssc.D1.score ends L f) (List.finRange r) R₀
  have left := fillScore hk (fun f => Ssc.D1.score ends f R₀)
    (fun f v hv => leftAverage ends f R₀ v hv) (List.finRange l) L₀
  have right := fillScore hk (fun f => Ssc.D1.score ends L f)
    (fun f v hv => rightAverage ends L f v hv) (List.finRange r) R₀
  have bounded : Ssc.D1.score ends L R ≤ Ssc.D1.score ends L₀ R₀ := right.1.trans left.1
  let f := Ssc.D1.greedyColoring ends k hk
  have completeLeft (v : Fin l) : L v = some (f.1 v) := by
    have sv : (L v).isSome := left.2 v (Or.inl (List.mem_finRange _))
    change L v = some ((L v).getD _)
    cases h : L v <;> simp_all
  have completeRight (v : Fin r) : R v = some (f.2 v) := by
    have sv : (R v).isSome := right.2 v (Or.inl (List.mem_finRange _))
    change R v = some ((R v).getD _)
    cases h : R v <;> simp_all
  have leftScore (x y : Fin l) : Ssc.D1.agreeScore L x y = if f.1 x=f.1 y then k else 0 := by
    by_cases eq : x=y <;> simp [Ssc.D1.agreeScore, completeLeft, eq]
  have rightScore (x y : Fin r) : Ssc.D1.agreeScore R x y = if f.2 x=f.2 y then k else 0 := by
    by_cases eq : x=y <;> simp [Ssc.D1.agreeScore, completeRight, eq]
  change (k*k)*Ssc.D1.collisions ends f ≤ _
  refine le_trans ?_ bounded
  unfold Ssc.D1.collisions Ssc.D1.score
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [leftScore, rightScore]
  by_cases h : f.1 (ends i).1 = f.1 (ends j).1 <;> by_cases hr : f.2 (ends i).2 = f.2 (ends j).2 <;>
    simp [Ssc.D1.edgeColor, h, hr]
