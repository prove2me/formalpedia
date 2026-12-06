-- Prove2me | solution 1 for PvsNP.periodic_traffic_has_exact_lifted_maxplus_readout
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T22:15:40.960783+00:00
-- url     : https://prove2.me/submissions/3c8378e0-369d-4e13-a792-62585f2c5803

import Mathlib

set_option autoImplicit false

namespace PvsNPPeriodicSpatialMaxPlus

abbrev IntegerRow := ℤ → ℤ

def flux (capacity row : IntegerRow) (position : ℤ) : ℤ :=
  min (row position) (capacity position - row (position + 1))

def update (capacity row : IntegerRow) (position : ℤ) : ℤ :=
  row position + flux capacity row (position - 1) - flux capacity row position

def Admissible (capacity row : IntegerRow) : Prop :=
  ∀ position, 0 ≤ row position ∧ row position ≤ capacity (position - 1)

def slope (height : IntegerRow) (position : ℤ) : ℤ :=
  height position - height (position - 1)

def heightUpdate (capacity height : IntegerRow) (position : ℤ) : ℤ :=
  max (height (position - 1)) (height (position + 1) - capacity position)

theorem heightUpdate_eq_sub_flux (capacity height : IntegerRow) (position : ℤ) :
    heightUpdate capacity height position =
      height position - flux capacity (slope height) position := by
  simp only [heightUpdate, flux, slope, add_sub_cancel_right, max_def, min_def]
  split <;> split <;> omega

def limitedFlux (capacity rate row : IntegerRow) (position : ℤ) : ℤ :=
  min (flux capacity row position) (rate position)

def limitedUpdate (capacity rate row : IntegerRow) (position : ℤ) : ℤ :=
  row position + limitedFlux capacity rate row (position - 1) -
    limitedFlux capacity rate row position

def limitedHeightUpdate (capacity rate height : IntegerRow) (position : ℤ) : ℤ :=
  max (heightUpdate capacity height position) (height position - rate position)

theorem limitedHeightUpdate_eq_sub_flux (capacity rate height : IntegerRow) (position : ℤ) :
    limitedHeightUpdate capacity rate height position =
      height position - limitedFlux capacity rate (slope height) position := by
  simp only [limitedHeightUpdate, limitedFlux, heightUpdate_eq_sub_flux, max_def, min_def]
  split <;> split <;> omega

theorem slope_limitedHeightUpdate (capacity rate height : IntegerRow) :
    slope (limitedHeightUpdate capacity rate height) = limitedUpdate capacity rate (slope height) := by
  funext position
  change limitedHeightUpdate capacity rate height position -
    limitedHeightUpdate capacity rate height (position - 1) = limitedUpdate capacity rate (slope height) position
  rw [limitedHeightUpdate_eq_sub_flux, limitedHeightUpdate_eq_sub_flux]
  change _ = height position - height (position - 1) +
    limitedFlux capacity rate (slope height) (position - 1) -
      limitedFlux capacity rate (slope height) position
  ring

theorem limitedUpdate_admissible {capacity rate row : IntegerRow}
    (admissible : Admissible capacity row) (nonnegativeRate : ∀ position, 0 ≤ rate position) :
    Admissible capacity (limitedUpdate capacity rate row) := by
  have flowBounds (position : ℤ) :
      0 ≤ limitedFlux capacity rate row position ∧
        limitedFlux capacity rate row position ≤ row position ∧
        limitedFlux capacity rate row position ≤ capacity position - row (position + 1) := by
    have nextBound : row (position + 1) ≤ capacity position := by
      simpa using (admissible (position + 1)).2
    unfold limitedFlux flux
    exact ⟨le_min (le_min (admissible position).1 (sub_nonneg.mpr nextBound))
        (nonnegativeRate position),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _)⟩
  intro position
  obtain ⟨flowNonnegative, flowUpper, _⟩ := flowBounds position
  obtain ⟨leftNonnegative, _, leftUpper⟩ := flowBounds (position - 1)
  rw [sub_add_cancel] at leftUpper
  unfold limitedUpdate
  omega

section Stencil

variable {Branch : Type*}
variable (seed : IntegerRow) (available : ℕ → ℤ → Finset Branch)
variable (nonempty : ∀ time position, (available time position).Nonempty)
variable (displacement : Branch → ℤ) (cost : ℕ → ℤ → Branch → ℤ)

def heightAt : ℕ → ℤ → ℤ
  | 0, position => seed position
  | time + 1, position =>
    (available time position).sup' (nonempty time position) fun branch =>
      heightAt time (position + displacement branch) + cost time position branch

def validRoute : ℤ → List Branch → Prop
  | _, [] => True
  | position, branch :: tail =>
    branch ∈ available tail.length position ∧ validRoute (position + displacement branch) tail

def routeScore : ℤ → List Branch → ℤ
  | position, [] => seed position
  | position, branch :: tail =>
    routeScore (position + displacement branch) tail + cost tail.length position branch

theorem routeScore_le_heightAt {position : ℤ} {route : List Branch}
    (valid : validRoute available displacement position route) :
    routeScore seed displacement cost position route ≤
      heightAt seed available nonempty displacement cost route.length position := by
  induction route generalizing position with
  | nil => exact le_rfl
  | cons branch tail ih =>
    rcases valid with ⟨availableHere, validTail⟩
    simp only [routeScore, List.length_cons, heightAt]
    exact Finset.le_sup'_of_le _ availableHere (add_le_add_left (ih validTail) _)

theorem heightAt_has_attaining_route (time : ℕ) (position : ℤ) :
    ∃ route : List Branch, route.length = time ∧ validRoute available displacement position route ∧
      routeScore seed displacement cost position route =
        heightAt seed available nonempty displacement cost time position := by
  induction time generalizing position with
  | zero => exact ⟨[], rfl, trivial, rfl⟩
  | succ time ih =>
    obtain ⟨branch, availableHere, value⟩ := Finset.exists_mem_eq_sup' (nonempty time position)
      (fun branch => heightAt seed available nonempty displacement cost time
        (position + displacement branch) + cost time position branch)
    obtain ⟨tail, length, valid, score⟩ := ih (position + displacement branch)
    refine ⟨branch :: tail, by simp [length], ?_, ?_⟩
    · exact ⟨by simpa [length] using availableHere, valid⟩
    · simpa [routeScore, length, heightAt, score] using value.symm

end Stencil

section PeriodicTraffic

variable {p q : ℕ}

def branchShift (branch : Fin 3) : ℤ :=
  if branch = 0 then -1 else if branch = 1 then 0 else 1

def branchCost (capacity : ZMod p → ℤ) (rate : ZMod q → ZMod p → ℤ)
    (phase : ZMod q) (residue : ZMod p) (branch : Fin 3) : ℤ :=
  if branch = 0 then 0 else if branch = 1 then -rate phase residue else -capacity residue

def advance (capacity : ZMod p → ℤ) (rate : ZMod q → ZMod p → ℤ)
    (state : (ZMod q × ZMod p) × ℤ × ℤ) (branch : Fin 3) :
    (ZMod q × ZMod p) × ℤ × ℤ :=
  let phase := state.1.1 - 1
  let residue := state.1.2
  let jump := branchShift branch
  ((phase, residue + (jump : ZMod p)), state.2.1 + jump,
    state.2.2 + branchCost capacity rate phase residue branch)

def trafficHeight (capacity : ZMod p → ℤ) (rate : ZMod q → ZMod p → ℤ)
    (seed : IntegerRow) : ℕ → IntegerRow :=
  heightAt seed (fun _ _ => Finset.univ) (fun _ _ => Finset.univ_nonempty)
    branchShift (fun time position => branchCost capacity rate (time : ZMod q) (position : ZMod p))

theorem trafficHeight_succ (capacity : ZMod p → ℤ) (rate : ZMod q → ZMod p → ℤ)
    (seed : IntegerRow) (time : ℕ) :
    trafficHeight capacity rate seed (time + 1) =
      limitedHeightUpdate (fun i => capacity (i : ZMod p))
        (fun i => rate (time : ZMod q) (i : ZMod p)) (trafficHeight capacity rate seed time) := by
  funext position
  let value := fun branch : Fin 3 =>
    trafficHeight capacity rate seed time (position + branchShift branch) +
      branchCost capacity rate (time : ZMod q) (position : ZMod p) branch
  change Finset.univ.sup' Finset.univ_nonempty value = _
  have left : value 0 = trafficHeight capacity rate seed time (position - 1) := by
    simp [value, branchShift, branchCost, sub_eq_add_neg]
  have stay : value 1 = trafficHeight capacity rate seed time position -
      rate (time : ZMod q) (position : ZMod p) := by
    simp [value, branchShift, branchCost, sub_eq_add_neg]
  have right : value 2 = trafficHeight capacity rate seed time (position + 1) -
      capacity (position : ZMod p) := by
    simp [value, branchShift, branchCost, sub_eq_add_neg]
  have lower (branch : Fin 3) : value branch ≤ Finset.univ.sup' Finset.univ_nonempty value :=
    Finset.le_sup' value (Finset.mem_univ branch)
  rw [limitedHeightUpdate, heightUpdate, ← left, ← stay, ← right]
  apply le_antisymm
  · apply Finset.sup'_le
    intro branch _
    fin_cases branch
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact max_le (max_le (lower 0) (lower 2)) (lower 1)

theorem folded_route_score (capacity : ZMod p → ℤ) (rate : ZMod q → ZMod p → ℤ)
    (seed : IntegerRow) (route : List (Fin 3)) (position accumulated : ℤ) :
    let finish := route.foldl (advance capacity rate)
      (((route.length : ZMod q), (position : ZMod p)), position, accumulated)
    seed finish.2.1 + finish.2.2 =
      routeScore seed branchShift
        (fun time i => branchCost capacity rate (time : ZMod q) (i : ZMod p)) position route + accumulated := by
  induction route generalizing position accumulated with
  | nil => rfl
  | cons branch tail ih =>
    have phase : ((tail.length + 1 : ℕ) : ZMod q) - 1 = (tail.length : ZMod q) := by
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have address : (position : ZMod p) + (branchShift branch : ZMod p) =
        ((position + branchShift branch : ℤ) : ZMod p) := (Int.cast_add _ _).symm
    simp only [List.foldl_cons, List.length_cons, advance, phase, address, routeScore]
    rw [ih]
    ring

end PeriodicTraffic

end PvsNPPeriodicSpatialMaxPlus

open PvsNPPeriodicSpatialMaxPlus

theorem solution
    (p q : ℕ) [NeZero p] [NeZero q] (capacity : ZMod p → ℤ)
    (rate : ZMod q → ZMod p → ℤ) (seed : ℤ → ℤ) (traffic : ℕ → ℤ → ℤ)
    (initial : ∀ i, traffic 0 i = seed i - seed (i - 1))
    (initialBounds : ∀ i, 0 ≤ traffic 0 i ∧ traffic 0 i ≤ capacity ((i - 1 : ℤ) : ZMod p))
    (rateNonnegative : ∀ phase residue, 0 ≤ rate phase residue)
    (step : ∀ t i,
      let transfer := fun j : ℤ =>
        min (min (traffic t j) (capacity (j : ZMod p) - traffic t (j + 1)))
          (rate (t : ZMod q) (j : ZMod p))
      traffic (t + 1) i = traffic t i + transfer (i - 1) - transfer i)
    (time : ℕ) :
    let shift := fun branch : Fin 3 => if branch = 0 then (-1 : ℤ) else if branch = 1 then 0 else 1
    let advance := fun (state : (ZMod q × ZMod p) × ℤ × ℤ) (branch : Fin 3) =>
      let phase := state.1.1 - 1
      let residue := state.1.2
      let jump := shift branch
      let reward := if branch = 0 then 0 else if branch = 1 then -rate phase residue else -capacity residue
      ((phase, residue + (jump : ZMod p)), state.2.1 + jump, state.2.2 + reward)
    let score := fun (i : ℤ) (route : List (Fin 3)) =>
      let finish := route.foldl advance (((time : ZMod q), (i : ZMod p)), i, 0)
      seed finish.2.1 + finish.2.2
    ∃ height : ℤ → ℤ, ∀ i : ℤ,
      traffic time i = height i - height (i - 1) ∧
      (0 ≤ traffic time i ∧ traffic time i ≤ capacity ((i - 1 : ℤ) : ZMod p)) ∧
      (∀ route : List (Fin 3), route.length = time → score i route ≤ height i) ∧
      (∃ route : List (Fin 3), route.length = time ∧ score i route = height i) := by
  let height := trafficHeight capacity rate seed
  have simulation (t : ℕ) : traffic t = slope (height t) ∧
      Admissible (fun i => capacity (i : ZMod p)) (traffic t) := by
    induction t with
    | zero => exact ⟨funext initial, initialBounds⟩
    | succ t ih =>
      have next : traffic (t + 1) = limitedUpdate (fun i => capacity (i : ZMod p))
          (fun i => rate (t : ZMod q) (i : ZMod p)) (traffic t) := funext (step t)
      constructor
      · rw [next, ih.1]
        change _ = slope (trafficHeight capacity rate seed (t + 1))
        rw [trafficHeight_succ, slope_limitedHeightUpdate]
      · rw [next]
        exact limitedUpdate_admissible ih.2 (fun i => rateNonnegative (t : ZMod q) (i : ZMod p))
  dsimp only
  refine ⟨height time, fun i => ⟨congrFun (simulation time).1 i, (simulation time).2 i, ?_, ?_⟩⟩
  · intro route length
    have scoreEq := folded_route_score capacity rate seed route i 0
    have scoreLe := routeScore_le_heightAt seed (fun _ _ => Finset.univ)
      (fun _ _ => Finset.univ_nonempty) branchShift
        (fun t j => branchCost capacity rate (t : ZMod q) (j : ZMod p))
        (position := i) (route := route) (by
          clear length scoreEq
          induction route generalizing i with
          | nil => trivial
          | cons branch tail ih => exact ⟨Finset.mem_univ branch, ih _⟩)
    rw [length] at scoreEq scoreLe
    change seed ((route.foldl (advance capacity rate) (((time : ZMod q), (i : ZMod p)), i, 0)).2.1) +
      ((route.foldl (advance capacity rate) (((time : ZMod q), (i : ZMod p)), i, 0)).2.2) ≤ _
    rw [scoreEq, add_zero]
    exact scoreLe
  · obtain ⟨route, length, _, value⟩ :=
      heightAt_has_attaining_route seed (fun _ _ => Finset.univ)
        (fun _ _ => Finset.univ_nonempty) branchShift
        (fun t j => branchCost capacity rate (t : ZMod q) (j : ZMod p)) time i
    refine ⟨route, length, ?_⟩
    have scoreEq := folded_route_score capacity rate seed route i 0
    rw [length] at scoreEq
    change seed ((route.foldl (advance capacity rate) (((time : ZMod q), (i : ZMod p)), i, 0)).2.1) +
      ((route.foldl (advance capacity rate) (((time : ZMod q), (i : ZMod p)), i, 0)).2.2) = _
    rw [scoreEq, add_zero]
    exact value

#print axioms solution
