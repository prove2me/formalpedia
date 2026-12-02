-- Prove2me | solution 1 for OverlapRouting.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @ywei
-- created : 2026-12-02T11:53:56.743561+00:00
-- url     : https://prove2.me/submissions/ffde6e76-2ce9-4ced-b10b-15812e641a00

import Definitions.hex_0b.hex_97.Def_OverlapRouting_ZAO

open scoped BigOperators

namespace OverlapRouting

private def splitUnits {α : Type*} {q : ℕ} (phase : Fin (q + 1)) :
    List α → List α × List (List α)
  | [] => ([], [])
  | a :: tail =>
      let next := splitUnits (finRotate (q + 1) phase) tail
      if phase = Fin.last q then ([a], next.1 :: next.2)
      else (a :: next.1, next.2)

private theorem splitUnits_flatten {α : Type*} {q : ℕ} (l : List α) (phase : Fin (q + 1)) :
    let p := splitUnits phase l
    p.1 ++ p.2.flatten = l := by
  induction l generalizing phase with
  | nil => rfl
  | cons a l ih =>
    have h := ih (finRotate (q + 1) phase)
    dsimp only at h ⊢
    rw [splitUnits]
    split <;> exact congrArg (List.cons a) h

private theorem splitUnits_head {α : Type*} {q : ℕ} (phase : Fin (q + 1))
    (a : α) (l : List α) : ∃ tail, (splitUnits phase (a :: l)).1 = a :: tail := by
  rw [splitUnits]
  split
  · exact ⟨[], rfl⟩
  · exact ⟨_, rfl⟩

private theorem splitUnits_capacity {α : Type*} {q : ℕ} (l : List α) (phase : Fin (q + 1)) :
    let p := splitUnits phase l
    p.1.length ≤ q + 1 - phase.val ∧ ∀ t ∈ p.2, t.length ≤ q + 1 := by
  induction l generalizing phase with
  | nil => simp [splitUnits]
  | cons a tail ih =>
    let next := finRotate (q + 1) phase
    obtain ⟨hFirst, hOthers⟩ := ih next
    have hPhase := phase.isLt
    dsimp only
    rw [splitUnits]
    split
    · constructor
      · simp only [List.length_singleton]
        omega
      · intro t ht
        rcases List.mem_cons.mp ht with he | hm
        · subst t
          exact hFirst.trans (Nat.sub_le _ _)
        · exact hOthers t hm
    · rename_i hCut
      have hlt : phase.val < q := by
        have hne : phase.val ≠ q := fun h => hCut (Fin.ext h)
        omega
      have hNext : next.val = phase.val + 1 := by
        unfold next
        exact congrArg Fin.val (finRotate_of_lt hlt)
      constructor
      · change (splitUnits next tail).1.length + 1 ≤ _
        omega
      · exact hOthers

private def unitStops {N : ℕ} (l : List (Fin N)) : List (Fin N × ℝ) :=
  l.map (fun i => (i, 1))

private def unitTrips {N q : ℕ} (phase : Fin (q + 1)) (l : List (Fin N)) :
    List (List (Fin N × ℝ)) :=
  let p := splitUnits phase l
  (p.1 :: p.2).map unitStops

private theorem sum_unitAmounts {N : ℕ} (l : List (Fin N)) :
    ((unitStops l).map Prod.snd).sum = (l.length : ℝ) := by
  induction l with
  | nil => simp [unitStops]
  | cons a l ih =>
    simp only [unitStops, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    rw [ih, add_comm]

private theorem unitAmounts_at {N : ℕ} (l : List (Fin N)) (i : Fin N) :
    (((unitStops l).filter (fun s => s.1 = i)).map Prod.snd).sum =
      (l.map (fun j => if j = i then (1 : ℝ) else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (((((a, (1 : ℝ)) :: unitStops l).filter (fun s => s.1 = i)).map Prod.snd).sum) =
      ((a :: l).map (fun j => if j = i then (1 : ℝ) else 0)).sum
    by_cases h : a = i <;> simp [h, ih]

private theorem sum_flatten_map {α : Type*} (f : α → ℝ) (L : List (List α)) :
    (L.map fun l => (l.map f).sum).sum = (L.flatten.map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private theorem unitTrips_feasible {N q : ℕ} (phase : Fin (q + 1)) (l : List (Fin N))
    (dem : Fin N → ℝ) (hDem : ∀ i, (l.map (fun j => if j = i then (1 : ℝ) else 0)).sum = dem i) :
    IsSplitDeliverySolution (q+1) dem (unitTrips phase l) := by
  let p := splitUnits phase l
  obtain ⟨hFirst, hOthers⟩ := splitUnits_capacity l phase
  refine ⟨?_, ?_, ?_⟩
  · intro t ht s hs
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    exact zero_le_one
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    rw [sum_unitAmounts]
    exact_mod_cast (show u.length ≤ q + 1 by
      rcases List.mem_cons.mp hu with he | hm
      · subst u
        exact hFirst.trans (Nat.sub_le _ _)
      · exact hOthers u hm)
  · intro i
    let f := fun j : Fin N => if j = i then (1 : ℝ) else 0
    change (((p.1 :: p.2).map unitStops).map
      (fun t => ((t.filter (fun s => s.1 = i)).map Prod.snd).sum)).sum = _
    simp only [List.map_map, Function.comp_def, unitAmounts_at]
    rw [sum_flatten_map]
    have h : (p.1 :: p.2).flatten = l := splitUnits_flatten l phase
    rw [h]
    exact hDem i

private noncomputable def unitTour {N : ℕ} (x₀ : Point) (x : Fin N → Point) (l : List (Fin N)) : ℝ :=
  tripLength x₀ x (unitStops l)

private theorem unitTour_nil {N : ℕ} (x₀ : Point) (x : Fin N → Point) : unitTour x₀ x [] = 0 := by
  simp [unitTour, tripLength, unitStops, walkLength]

private theorem unitTour_single {N : ℕ} (x₀ : Point) (x : Fin N → Point) (a : Fin N) :
    unitTour x₀ x [a] = 2 * dist x₀ (x a) := by
  simp [unitTour, tripLength, unitStops, walkLength, dist_comm (x a) x₀]
  ring

private theorem unitTour_cons_cons {N : ℕ} (x₀ : Point) (x : Fin N → Point)
    (a b : Fin N) (l : List (Fin N)) :
    unitTour x₀ x (a :: b :: l) =
      unitTour x₀ x (b :: l) + (dist x₀ (x a) + dist (x a) (x b) - dist x₀ (x b)) := by
  simp only [unitTour, tripLength, unitStops, List.map_cons, List.cons_append, walkLength]
  ring

private noncomputable def partitionCost {N q : ℕ} (x₀ : Point) (x : Fin N → Point)
    (phase : Fin (q + 1)) (l : List (Fin N)) : ℝ :=
  let p := splitUnits phase l
  unitTour x₀ x p.1 + (p.2.map (unitTour x₀ x)).sum

private theorem unitTrips_cost {N q : ℕ} (x₀ : Point) (x : Fin N → Point)
    (phase : Fin (q + 1)) (l : List (Fin N)) :
    solutionLength x₀ x (unitTrips phase l) = partitionCost x₀ x phase l := by
  simp [solutionLength, unitTrips, partitionCost, List.map_map, Function.comp_def, unitTour]
  rfl

private theorem partitionCost_cons_cons {N q : ℕ} (x₀ : Point) (x : Fin N → Point)
    (phase : Fin (q + 1)) (a b : Fin N) (l : List (Fin N)) :
    partitionCost x₀ x phase (a :: b :: l) =
      partitionCost x₀ x (finRotate (q+1) phase) (b :: l) +
        if phase = Fin.last q then 2 * dist x₀ (x a)
        else dist x₀ (x a) + dist (x a) (x b) - dist x₀ (x b) := by
  let p := splitUnits (finRotate (q+1) phase) (b :: l)
  obtain ⟨tail, he⟩ := splitUnits_head (finRotate (q+1) phase) b l
  change p.1 = b :: tail at he
  unfold partitionCost
  dsimp only
  rw [splitUnits]
  change unitTour x₀ x (if phase = Fin.last q then ([a], p.1 :: p.2) else (a :: p.1, p.2)).1 +
      (((if phase = Fin.last q then ([a], p.1 :: p.2) else (a :: p.1, p.2)).2).map
        (unitTour x₀ x)).sum =
    unitTour x₀ x p.1 + (p.2.map (unitTour x₀ x)).sum + _
  by_cases h : phase = Fin.last q
  · simp only [if_pos h, List.map_cons, List.sum_cons, unitTour_single]
    ring
  · simp only [if_neg h, he, unitTour_cons_cons]
    ring

private theorem sum_parts_single_choice (q : ℕ) (u v : ℝ) :
    (∑ i : Fin (q + 1), if i = Fin.last q then u else v) = u + (q : ℝ) * v := by
  have he (i : Fin (q+1)) :
      (if i = Fin.last q then u else v) = v + (if i = Fin.last q then u - v else 0) := by
    split <;> simp_all
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem partitionCost_sum {N : ℕ} (q : ℕ) (x₀ : Point) (x : Fin N → Point) (l : List (Fin N)) :
    (∑ i : Fin (q+1), partitionCost x₀ x i l) =
      2 * (l.map (fun a => dist x₀ (x a))).sum + (q : ℝ) * unitTour x₀ x l := by
  induction l with
  | nil => simp [partitionCost, splitUnits, unitTour_nil]
  | cons a l ih =>
    cases l with
    | nil =>
      have h (i : Fin (q+1)) : partitionCost x₀ x i [a] = 2 * dist x₀ (x a) := by
        by_cases hi : i = Fin.last q <;>
          simp [partitionCost, splitUnits, hi, unitTour_nil, unitTour_single]
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, unitTour_single]
      ring
    | cons b l =>
      simp_rw [partitionCost_cons_cons x₀ x _ a b l]
      rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate (q+1))
        (fun i => partitionCost x₀ x i (b :: l)), ih, sum_parts_single_choice]
      simp only [unitTour_cons_cons x₀ x a b l, List.map_cons, List.sum_cons]
      ring

private def demandUnits {N : ℕ} (dem : Fin N → ℕ) (l : List (Fin N)) : List (Fin N) :=
  l.flatMap (fun i => List.replicate (dem i) i)

private theorem demandUnits_weight {N : ℕ} (dem : Fin N → ℕ) (f : Fin N → ℝ) (l : List (Fin N)) :
    ((demandUnits dem l).map f).sum = (l.map (fun a => (dem a : ℝ) * f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [demandUnits, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at ih ⊢
    rw [ih]

private noncomputable def pathFrom (p : Point) : List Point → ℝ
  | [] => 0
  | a :: l => dist p a + pathFrom a l

private theorem walkLength_cons_pathFrom (p : Point) (l : List Point) :
    walkLength (p :: l) = pathFrom p l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp only [walkLength, pathFrom, ih]

private theorem pathFrom_detour (p q : Point) (l : List Point) :
    pathFrom p l ≤ dist p q + pathFrom q l := by
  cases l with
  | nil => simpa only [pathFrom, add_zero] using (dist_nonneg : 0 ≤ dist p q)
  | cons a l =>
    simp only [pathFrom, ← add_assoc]
    exact add_le_add_left (dist_triangle p q a) _

private theorem pathFrom_replicate (p : Point) (n : ℕ) (l : List Point) :
    pathFrom p (List.replicate n p ++ l) = pathFrom p l := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pathFrom, ih]

private theorem pathFrom_demandUnits_le {N : ℕ} (x : Fin N → Point) (dem : Fin N → ℕ)
    (l : List (Fin N)) (p : Point) :
    pathFrom p ((demandUnits dem l).map x) ≤ pathFrom p (l.map x) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    change pathFrom p ((List.replicate (dem a) a ++ demandUnits dem l).map x) ≤
      dist p (x a) + pathFrom (x a) (l.map x)
    rw [List.map_append, List.map_replicate]
    cases h : dem a with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      exact (ih p).trans (pathFrom_detour p (x a) (l.map x))
    | succ n =>
      rw [List.replicate_succ, List.cons_append, pathFrom, pathFrom_replicate]
      exact add_le_add_right (ih (x a)) _

private theorem walkLength_le_pathFrom (p : Point) (l : List Point) : walkLength l ≤ pathFrom p l := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [walkLength_cons_pathFrom, pathFrom]
    exact le_add_of_nonneg_left dist_nonneg

private theorem walkLength_demandUnits_le {N : ℕ} (x : Fin N → Point) (dem : Fin N → ℕ)
    (l : List (Fin N)) :
    walkLength ((demandUnits dem l).map x) ≤ walkLength (l.map x) := by
  cases l with
  | nil => rfl
  | cons a l =>
    refine (walkLength_le_pathFrom (x a) _).trans ((pathFrom_demandUnits_le x dem (a :: l) (x a)).trans_eq ?_)
    simp [pathFrom, walkLength_cons_pathFrom]

private theorem pathFrom_return_le (x₀ a : Point) (c : ℝ) (l : List Point)
    (ha : dist a x₀ ≤ c) (hl : ∀ p ∈ l, dist p x₀ ≤ c) :
    pathFrom a (l ++ [x₀]) ≤ pathFrom a l + c := by
  induction l generalizing a with
  | nil => simpa only [List.nil_append, pathFrom, add_zero, zero_add] using ha
  | cons p l ih =>
    simp only [List.cons_append, pathFrom, add_assoc]
    exact add_le_add_right (ih p (hl p (by simp)) (fun b hb => hl b (by simp [hb]))) _

private theorem unitTour_le_open_add {N : ℕ} (x₀ : Point) (x : Fin N → Point) (c : ℝ)
    (hc : 0 ≤ c) (hb : ∀ i, dist x₀ (x i) ≤ c) (l : List (Fin N)) :
    unitTour x₀ x l ≤ walkLength (l.map x) + 2 * c := by
  cases l with
  | nil => simpa [unitTour_nil, walkLength] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc)
  | cons a l =>
    have h : pathFrom (x a) (l.map x ++ [x₀]) ≤ pathFrom (x a) (l.map x) + c := by
      apply pathFrom_return_le
      · rw [dist_comm]
        exact hb a
      · intro p hp
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        rw [dist_comm]
        exact hb i
    change unitTour x₀ x (a :: l) ≤ walkLength (x a :: l.map x) + _
    have he : unitTour x₀ x (a :: l) = dist x₀ (x a) + pathFrom (x a) (l.map x ++ [x₀]) := by
      unfold unitTour tripLength unitStops
      simp only [List.cons_append, List.map_map, List.map_cons, Function.comp_def,
        walkLength_cons_pathFrom, pathFrom]
    rw [he, walkLength_cons_pathFrom]
    linarith only [h, hb a]

private theorem walkLength_finRange_succ {n : ℕ} (x : Fin (n+1) → Point) :
    walkLength ((List.finRange (n+1)).map x) =
      ∑ i : Fin n, dist (x i.castSucc) (x i.succ) := by
  induction n with
  | zero => simp [List.finRange_succ, walkLength]
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map]
    let y : Fin (n+1) → Point := x ∘ Fin.succ
    change walkLength (x 0 :: (List.finRange (n+1)).map y) = _
    have h : (List.finRange (n+1)).map y =
        y 0 :: (List.finRange n).map (y ∘ Fin.succ) := by
      rw [List.finRange_succ, List.map_cons, List.map_map]
    calc
      _ = dist (x 0) (y 0) + walkLength ((List.finRange (n+1)).map y) := by
        rw [h]
        rfl
      _ = _ := by
        rw [ih, Fin.sum_univ_succ]
        rfl

private theorem walkLength_finRange_le_closedTour {N : ℕ} (x : Fin N → Point) :
    walkLength ((List.finRange N).map x) ≤ closedTourLength x := by
  cases N with
  | zero => simp [closedTourLength, walkLength]
  | succ n =>
    rw [walkLength_finRange_succ, closedTourLength, Fin.sum_univ_castSucc]
    have h (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp only [h]
    exact le_add_of_nonneg_right dist_nonneg

private theorem unitDemand_order_sum {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : Fin N → ℝ) :
    (((List.finRange N).map σ).map f).sum = ∑ i, f i := by
  rw [(σ.map_finRange_perm.map f).sum_eq, ← List.ofFn_eq_map, List.sum_ofFn]

private theorem tspOpt_attained {N : ℕ} (x : Fin N → Point) :
    ∃ σ : Equiv.Perm (Fin N), tspOpt x = closedTourLength (x ∘ σ) := by
  let cost := fun σ : Equiv.Perm (Fin N) => closedTourLength (x ∘ σ)
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  refine ⟨σ, ?_⟩
  change (⨅ τ, cost τ) = cost σ
  exact le_antisymm (ciInf_le (Set.finite_range cost).bddBelow σ)
    (le_ciInf fun τ => hσ τ (Finset.mem_univ _))

private theorem splitDelivery_nonneg {N : ℕ} (x₀ : Point) (x : Fin N → Point)
    (sol : List (List (Fin N × ℝ))) : 0 ≤ solutionLength x₀ x sol := by
  have hp (p : Point) (l : List Point) : 0 ≤ pathFrom p l := by
    induction l generalizing p with
    | nil => exact le_rfl
    | cons a l ih => exact add_nonneg dist_nonneg (ih a)
  unfold solutionLength
  apply List.sum_nonneg
  intro c hc
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
  change 0 ≤ walkLength (x₀ :: (t.map fun s => x s.1) ++ [x₀])
  rw [List.cons_append, walkLength_cons_pathFrom]
  exact hp _ _

private theorem deterministic_bound {N : ℕ} (hN : 0 < N) (q : ℕ) (x₀ : Point)
    (x : Fin N → Point) (dem : Fin N → ℕ) (cmax : ℝ) (hcmax : ∀ i, dist x₀ (x i) ≤ cmax)
    (σ : Equiv.Perm (Fin N)) :
    vrpOpt x₀ x (q+1) (fun i => (dem i : ℝ)) ≤
      2 / ((q + 1 : ℕ) : ℝ) * (∑ i, (dem i : ℝ) * dist x₀ (x i)) +
      (1 - 1 / ((q + 1 : ℕ) : ℝ)) * (closedTourLength (x ∘ σ) + 2 * cmax) := by
  classical
  let l := (List.finRange N).map σ
  let u := demandUnits dem l
  let C := closedTourLength (x ∘ σ) + 2 * cmax
  let W := ∑ i, (dem i : ℝ) * dist x₀ (x i)
  let Q := ((q + 1 : ℕ) : ℝ)
  have hQ : 0 < Q := by unfold Q; positivity
  have hc : 0 ≤ cmax := dist_nonneg.trans (hcmax ⟨0, hN⟩)
  have hDem (i : Fin N) : (u.map (fun j => if j = i then (1 : ℝ) else 0)).sum = (dem i : ℝ) := by
    rw [show u = demandUnits dem l from rfl, demandUnits_weight]
    unfold l
    rw [unitDemand_order_sum]
    simp_rw [mul_ite, mul_one, mul_zero]
    simp
  have hCost (i : Fin (q+1)) :
      vrpOpt x₀ x (q+1) (fun i => (dem i : ℝ)) ≤ partitionCost x₀ x i u := by
    unfold vrpOpt
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      exact splitDelivery_nonneg x₀ x s
    · exact ⟨unitTrips i u, unitTrips_feasible i u _ hDem, unitTrips_cost x₀ x i u⟩
  have hu : unitTour x₀ x u ≤ C := by
    apply (unitTour_le_open_add x₀ x cmax hc hcmax u).trans
    apply add_le_add_left
    apply (walkLength_demandUnits_le x dem l).trans
    unfold l
    rw [List.map_map]
    exact walkLength_finRange_le_closedTour (x ∘ σ)
  have hWeight : (u.map (fun a => dist x₀ (x a))).sum = W := by
    unfold u l W
    rw [demandUnits_weight, unitDemand_order_sum]
  apply le_of_mul_le_mul_left _ hQ
  calc
    Q * vrpOpt x₀ x (q+1) (fun i => (dem i : ℝ)) ≤ ∑ i : Fin (q+1), partitionCost x₀ x i u := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Q] using
        (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (q+1)))) => hCost i))
    _ = 2 * W + (q : ℝ) * unitTour x₀ x u := by rw [partitionCost_sum, hWeight]
    _ ≤ 2 * W + (q : ℝ) * C := add_le_add_right (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) _
    _ = Q * (2 / Q * W + (1 - 1 / Q) * C) := by
      have hcast : Q = (q : ℝ) + 1 := by unfold Q; push_cast; rfl
      rw [hcast]
      field_simp [show (q : ℝ) + 1 ≠ 0 by positivity]
      ring

private theorem finite_sum_prod {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (g : ι → κ → ℝ) :
    (∑ d : ι → κ, ∏ i, g i (d i)) = ∏ i, ∑ k, g i k := by
  classical
  simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset κ) g)

private theorem total_probability (D : DemandLaw) (N : ℕ) :
    ∑ d : Fin N → Fin (D.u + 1), D.prob d = 1 := by
  unfold DemandLaw.prob
  rw [finite_sum_prod (fun _ : Fin N => D.p)]
  simp [D.sum_eq_one]

private theorem mean_at (D : DemandLaw) {N : ℕ} (i : Fin N) :
    (∑ d : Fin N → Fin (D.u + 1), D.prob d * ((d i : ℕ) : ℝ)) = D.mean := by
  let g := fun (j : Fin N) (k : Fin (D.u+1)) =>
    (if j = i then ((k : ℕ) : ℝ) else 1) * D.p k
  have hp (d : Fin N → Fin (D.u+1)) : (∏ j, g j (d j)) = D.prob d * ((d i : ℕ) : ℝ) := by
    unfold g DemandLaw.prob
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
    exact mul_comm _ _
  simp_rw [← hp]
  rw [finite_sum_prod]
  have hg (j : Fin N) : (∑ k, g j k) = if j = i then D.mean else 1 := by
    by_cases h : j = i <;> simp [g, h, DemandLaw.mean, D.sum_eq_one]
  simp_rw [hg]
  simp

private theorem mean_weighted (D : DemandLaw) {N : ℕ} (f : Fin N → ℝ) :
    (∑ d : Fin N → Fin (D.u+1), D.prob d * ∑ i, ((d i : ℕ) : ℝ) * f i) =
      D.mean * ∑ i, f i := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, mean_at]

end OverlapRouting

open OverlapRouting

theorem solution (Q : ℕ) (hQ : 1 ≤ Q) (D : DemandLaw) (x₀ : Point) {N : ℕ} (hN : 0 < N)
    (x : Fin N → Point) (cmax : ℝ) (hcmax : ∀ i, dist x₀ (x i) ≤ cmax) :
    Zstar Q D x₀ x ≤
      2 * D.mean / Q * ∑ i, dist x₀ (x i) + (1 - 1 / (Q : ℝ)) * (tspOpt x + 2 * cmax) := by
  classical
  obtain ⟨σ, hσ⟩ := tspOpt_attained x
  rw [hσ]
  let C := (1 - 1 / (Q : ℝ)) * (closedTourLength (x ∘ σ) + 2 * cmax)
  let w := fun i : Fin N => dist x₀ (x i)
  let W := fun d : Fin N → Fin (D.u+1) => ∑ i, ((d i : ℕ) : ℝ) * w i
  have hBound (d : Fin N → Fin (D.u+1)) :
      vrpOpt x₀ x Q (fun i => ((d i : ℕ) : ℝ)) ≤ 2 / (Q : ℝ) * W d + C := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Q ≠ 0)
    exact deterministic_bound hN q x₀ x (fun i => (d i : ℕ)) cmax hcmax σ
  unfold Zstar DemandLaw.expect
  calc
    _ ≤ ∑ d : Fin N → Fin (D.u+1), D.prob d * (2 / (Q : ℝ) * W d + C) := by
      exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hBound d)
        (Finset.prod_nonneg fun i _ => D.nonneg (d i))
    _ = (2 / (Q : ℝ)) * (∑ d : Fin N → Fin (D.u+1), D.prob d * W d) +
        (∑ d : Fin N → Fin (D.u+1), D.prob d) * C := by
      simp_rw [mul_add, mul_left_comm _ (2 / (Q : ℝ))]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      unfold W
      rw [mean_weighted, total_probability, one_mul]
      change _ = 2 * D.mean / (Q : ℝ) * ∑ i, w i + C
      ring
