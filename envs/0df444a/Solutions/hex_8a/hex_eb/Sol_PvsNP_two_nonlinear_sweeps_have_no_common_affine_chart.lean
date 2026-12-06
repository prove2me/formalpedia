-- Prove2me | solution 1 for PvsNP.two_nonlinear_sweeps_have_no_common_affine_chart
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:04.362428+00:00
-- url     : https://prove2.me/submissions/b1af1666-5ad7-4a06-963f-828dc0b538ad

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.TwoPhasePolynomialGauge

def evolve {S : Type*} (step : ℕ → S → S) (start : S) : ℕ → S
  | 0 => start
  | n + 1 => step n (evolve step start n)

/-- A checked time-indexed change of coordinates preserves every physical
endpoint, with the terminal encoding taken at the actual phase. -/
theorem evolve_in_moving_coordinates {S P : Type*}
    (logical : ℕ → S → S) (encode : ℕ → S → P) (decode : ℕ → P → S)
    (inverse : ∀ n, Function.LeftInverse (decode n) (encode n))
    (start : S) (n : ℕ) :
    evolve (fun t p => encode (t + 1) (logical t (decode t p))) (encode 0 start) n =
      encode n (evolve logical start n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evolve, ih]
    rw [inverse n]

abbrev Configuration (R : Type*) := (ℤ → R) × (ℤ → R)

def hidden {R : Type*} [CommRing R] (u : Configuration R) : Configuration R :=
  (fun a => u.1 a + u.1 (a - 1) + 2 * u.2 a * u.2 (a - 1),
   fun a => u.2 a + u.1 a)

def gauge {R : Type*} [CommRing R] (u : Configuration R) : Configuration R :=
  (u.1, fun a => u.2 a + u.1 a * u.1 (a - 1))

def ungauge {R : Type*} [CommRing R] (u : Configuration R) : Configuration R :=
  (u.1, fun a => u.2 a - u.1 a * u.1 (a - 1))

@[simp] theorem ungauge_gauge {R : Type*} [CommRing R] (u : Configuration R) :
    ungauge (gauge u) = u := by
  apply Prod.ext
  · rfl
  · funext a
    simp [ungauge, gauge]

@[simp] theorem gauge_ungauge {R : Type*} [CommRing R] (u : Configuration R) :
    gauge (ungauge u) = u := by
  apply Prod.ext
  · rfl
  · funext a
    simp [ungauge, gauge]

def encodePhase {R : Type*} [CommRing R] (n : ℕ) (u : Configuration R) :
    Configuration R :=
  if n % 2 = 0 then u else gauge u

def decodePhase {R : Type*} [CommRing R] (n : ℕ) (u : Configuration R) :
    Configuration R :=
  if n % 2 = 0 then u else ungauge u

def physicalEven {R : Type*} [CommRing R] (u : Configuration R) : Configuration R :=
  gauge (hidden u)

def physicalOdd {R : Type*} [CommRing R] (u : Configuration R) : Configuration R :=
  hidden (ungauge u)

def physical {R : Type*} [CommRing R] (t : ℕ) (u : Configuration R) :
    Configuration R :=
  if t % 2 = 0 then physicalEven u else physicalOdd u

theorem physical_conjugacy {R : Type*} [CommRing R] (n : ℕ) (u : Configuration R) :
    physical n u = encodePhase (n + 1) (hidden (decodePhase n u)) := by
  by_cases e : n % 2 = 0
  · have next : (n + 1) % 2 ≠ 0 := by omega
    simp [physical, physicalEven, encodePhase, decodePhase, e, next]
  · have next : (n + 1) % 2 = 0 := by omega
    simp [physical, physicalOdd, encodePhase, decodePhase, e, next]

/-- Individual phase rules are nonlinear over the residue field, yet all
phases share this exact endpoint formula. -/
theorem physical_endpoint {R : Type*} [CommRing R] (u : Configuration R) (n : ℕ) :
    evolve physical u n = encodePhase n (evolve (fun _ => hidden) u n) := by
  have inverse (t : ℕ) : Function.LeftInverse
      (decodePhase (R := R) t) (encodePhase t) := by
    intro x
    by_cases e : t % 2 = 0 <;> simp [decodePhase, encodePhase, e]
  have phases : physical (R := R) = fun t u => encodePhase (t + 1) (hidden (decodePhase t u)) := by
    funext t x
    exact physical_conjugacy t x
  rw [phases]
  exact evolve_in_moving_coordinates (fun _ => hidden) encodePhase decodePhase inverse u n

def mapConfiguration {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (u : Configuration R) : Configuration T :=
  (fun a => f (u.1 a), fun a => f (u.2 a))

theorem map_hidden {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (u : Configuration R) :
    mapConfiguration f (hidden u) = hidden (mapConfiguration f u) := by
  have two : f (2 : R) = (2 : T) := map_ofNat f 2
  apply Prod.ext
  · funext a
    simp [mapConfiguration, hidden, two]
  · funext a
    simp [mapConfiguration, hidden]

theorem map_gauge {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (u : Configuration R) :
    mapConfiguration f (gauge u) = gauge (mapConfiguration f u) := by
  apply Prod.ext
  · rfl
  · funext a
    simp [mapConfiguration, gauge]

theorem map_ungauge {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (u : Configuration R) :
    mapConfiguration f (ungauge u) = ungauge (mapConfiguration f u) := by
  apply Prod.ext
  · rfl
  · funext a
    simp [mapConfiguration, ungauge]

theorem map_physicalEven {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (u : Configuration R) :
    mapConfiguration f (physicalEven u) = physicalEven (mapConfiguration f u) := by
  simp only [physicalEven, map_gauge, map_hidden]

theorem map_physicalOdd {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (u : Configuration R) :
    mapConfiguration f (physicalOdd u) = physicalOdd (mapConfiguration f u) := by
  simp only [physicalOdd, map_ungauge, map_hidden]

def twoInputs (other : ℤ) (x y : ZMod 2) : Configuration (ZMod 2) :=
  (fun a => if a = 0 then x else if a = other then y else 0, fun _ => 0)

/-- The mixed difference survives reduction modulo 2 in the even phase. -/
theorem even_mixed_difference :
    (physicalEven (twoInputs (-2) 1 1)).2 0 -
      (physicalEven (twoInputs (-2) 1 0)).2 0 -
      (physicalEven (twoInputs (-2) 0 1)).2 0 +
      (physicalEven (twoInputs (-2) 0 0)).2 0 = 1 := by
  decide

/-- The odd phase also contains a nonzero binary interaction, at the
adjacent pair of input sites. -/
theorem odd_mixed_difference :
    (physicalOdd (twoInputs (-1) 1 1)).2 0 -
      (physicalOdd (twoInputs (-1) 1 0)).2 0 -
      (physicalOdd (twoInputs (-1) 0 1)).2 0 +
      (physicalOdd (twoInputs (-1) 0 0)).2 0 = 1 := by
  decide

abbrev CircleRail := Fin 5 → ZMod 2
abbrev CircleConfiguration := CircleRail × CircleRail

/-- The reduced physical phases on a five-cell circular tape. -/
def circleStep (odd : Bool) (u : CircleConfiguration) : CircleConfiguration :=
  let nextX : CircleRail := fun a => u.1 a + u.1 (a - 1)
  (nextX, fun a => u.2 a + (u.1 a +
    if odd then u.1 a * u.1 (a - 1) else nextX a * nextX (a - 1)))

def circleRun : List Bool → CircleConfiguration → CircleConfiguration
  | [], u => u
  | odd :: steps, u => circleRun steps (circleStep odd u)

theorem circleRun_separates_y (steps : List Bool) (x y : CircleRail) :
    circleRun steps (x, y) =
      ((circleRun steps (x, 0)).1, y + (circleRun steps (x, 0)).2) := by
  induction steps generalizing x y with
  | nil => simp [circleRun]
  | cons odd steps ih =>
    simp only [circleRun]
    rw [ih (circleStep odd (x, y)).1 (circleStep odd (x, y)).2,
        ih (circleStep odd (x, 0)).1 (circleStep odd (x, 0)).2]
    apply Prod.ext
    · rfl
    · funext a
      simp [circleStep, add_assoc]

def circleWord : List Bool := List.replicate 12 false ++ List.replicate 3 true

def circleFixedXs : Finset CircleRail :=
  Finset.univ.filter fun x => circleRun circleWord (x, 0) = (x, 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem circleFixedXs_card : circleFixedXs.card = 6 := by
  decide

theorem circle_fixed_iff (x y : CircleRail) :
    circleRun circleWord (x, y) = (x, y) ↔
      circleRun circleWord (x, 0) = (x, 0) := by
  rw [circleRun_separates_y circleWord x y, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy⟩
    exact Prod.ext hx (by simpa using add_left_cancel (hy.trans (add_zero y).symm))
  · intro h
    exact ⟨congrArg Prod.fst h, by rw [congrArg Prod.snd h, add_zero]⟩

theorem circle_fixed_card :
    ((Finset.univ : Finset CircleConfiguration).filter
      fun u => circleRun circleWord u = u).card = 192 := by
  have equal : ((Finset.univ : Finset CircleConfiguration).filter
      fun u => circleRun circleWord u = u) = circleFixedXs ×ˢ (Finset.univ : Finset CircleRail) := by
    ext u
    rcases u with ⟨x,y⟩
    simp [circleFixedXs, circle_fixed_iff]
  rw [equal, Finset.card_product, circleFixedXs_card]
  decide

/-- Whenever an affine self-map has a fixed point, its fixed states
are a translate of the kernel of its linear part minus the identity. -/
theorem affine_fixed_card_dvd {M : Type*} [AddCommGroup M]
    (linear : M →+ M) (offset anchor : M) (fixed : linear anchor + offset = anchor) :
    Nat.card {x // linear x + offset = x} ∣ Nat.card M := by
  let op := linear - AddMonoidHom.id M
  let e : {x // linear x + offset = x} ≃ op.ker :=
    { toFun := fun x => ⟨x.1 - anchor, by
        have atX := eq_sub_of_add_eq x.2
        have atAnchor := eq_sub_of_add_eq fixed
        change linear (x.1 - anchor) - (x.1 - anchor) = 0
        rw [map_sub, atX, atAnchor]
        abel⟩
      invFun := fun z => ⟨z.1 + anchor, by
        have valid := z.2
        change linear z.1 - z.1 = 0 at valid
        rw [map_add, sub_eq_zero.mp valid, add_assoc, fixed]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.1 anchor)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right z.1 anchor) }
  rw [Nat.card_congr e]
  exact AddSubgroup.card_addSubgroup_dvd_card _

private theorem word_affine_in_chart {M : Type*} [AddCommGroup M]
    (chart : CircleConfiguration ≃ M) (linear : Bool → M →+ M) (offset : Bool → M)
    (physical : ∀ odd u, chart (circleStep odd u) = linear odd (chart u) + offset odd)
    (steps : List Bool) :
    ∃ wordLinear : M →+ M, ∃ wordOffset : M,
      ∀ u, chart (circleRun steps u) = wordLinear (chart u) + wordOffset := by
  induction steps with
  | nil => exact ⟨AddMonoidHom.id M, 0, fun u => (add_zero (chart u)).symm⟩
  | cons odd steps ih =>
    obtain ⟨wordLinear, wordOffset, operation⟩ := ih
    refine ⟨wordLinear.comp (linear odd), wordLinear (offset odd) + wordOffset, fun u => ?_⟩
    simp only [circleRun, operation, physical, map_add, AddMonoidHom.comp_apply, add_assoc]

/-- The two phases admit no common bijective affine chart, even into
an arbitrary additive commutative group with the same configuration count. -/
theorem no_common_affine_chart {M : Type*} [AddCommGroup M]
    (chart : CircleConfiguration ≃ M) (linear : Bool → M →+ M) (offset : Bool → M) :
    ¬ ∀ odd u, chart (circleStep odd u) = linear odd (chart u) + offset odd := by
  intro both
  obtain ⟨wordLinear, wordOffset, operation⟩ :=
    word_affine_in_chart chart linear offset both circleWord
  let zero : CircleConfiguration := (0, 0)
  have zero_fixed : circleRun circleWord zero = zero := by
    decide
  have anchored : wordLinear (chart zero) + wordOffset = chart zero := by
    rw [← operation, zero_fixed]
  have divides := affine_fixed_card_dvd wordLinear wordOffset (chart zero) anchored
  let fixes : {u // circleRun circleWord u = u} ≃ {x // wordLinear x + wordOffset = x} :=
    chart.subtypeEquiv fun u => by rw [← operation, Equiv.apply_eq_iff_eq]
  rw [← Nat.card_congr fixes, ← Nat.card_congr chart] at divides
  have cardBase : Nat.card CircleConfiguration = 1024 := by
    rw [Nat.card_eq_fintype_card]
    norm_num [CircleConfiguration, CircleRail, Fintype.card_fun]
  have cardFixes : Nat.card {u // circleRun circleWord u = u} = 192 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact circle_fixed_card
  rw [cardBase, cardFixes] at divides
  exact (by decide : ¬ 192 ∣ 1024) divides


end PvsNP.TwoPhasePolynomialGauge

theorem solution {M : Type} [AddCommGroup M] 
    (chart : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) ≃ M)
    (linear : Bool → M →+ M) (offset : Bool → M) :
    let step := fun (odd : Bool) (u : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) =>
      let nextX : Fin 5 → ZMod 2 := fun a => u.1 a + u.1 (a - 1)
      (nextX, fun a => u.2 a + (u.1 a +
        if odd then u.1 a * u.1 (a - 1) else nextX a * nextX (a - 1)))
    ¬ ∀ odd u, chart (step odd u) = linear odd (chart u) + offset odd := by
  exact PvsNP.TwoPhasePolynomialGauge.no_common_affine_chart chart linear offset
