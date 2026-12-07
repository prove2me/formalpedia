-- Prove2me | solution 1 for P05A_ExtraCoordinateParity
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T17:08:54.032538+00:00
-- url     : https://prove2.me/submissions/1aead22d-9a58-4119-89f2-fe8643a000ce

import Definitions.hex_6a.hex_9b.Def_P05A_ParityOnUniformSupport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace P05UniformSupport

lemma bitValue_not (b : Bool) : bitValue (!b) = bitValue b + 1 := by
  cases b
  · norm_num [bitValue]
  · norm_num [bitValue]
    rw [← ZMod.natCast_self 2]
    norm_num

lemma parity_flipAt {k : ℕ} (x : BitString k) (i : Fin k) :
    parity (flipAt x i) = parity x + 1 := by
  classical
  unfold parity flipAt
  have hi : i ∈ Finset.univ := Finset.mem_univ i
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin k => bitValue (Function.update x i (!x i) j)) hi]
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin k => bitValue (x j)) hi]
  rw [Function.update_self, bitValue_not]
  calc
    bitValue (x i) + 1 +
        (∑ j ∈ Finset.univ.erase i, bitValue (Function.update x i (!x i) j)) =
      bitValue (x i) + 1 + (∑ j ∈ Finset.univ.erase i, bitValue (x j)) := by
        apply congrArg (fun z : ZMod 2 => bitValue (x i) + 1 + z)
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := by
          intro h
          subst j
          exact (Finset.mem_erase.mp hj).1 rfl
        rw [Function.update_of_ne hji]
    _ = bitValue (x i) + (∑ j ∈ Finset.univ.erase i, bitValue (x j)) + 1 := by
        ring

theorem uniform_image_support_surjective
    {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (p : α → ℝ) (f : α → β) (hu : UniformImage p f) :
    Function.Surjective (fun x : {x // p x ≠ 0} => f x.1) := by
  classical
  intro y
  by_contra hnot
  have hzero : push p f y = 0 := by
    unfold push
    apply Finset.sum_eq_zero
    intro z hz
    have hpz : p z.1 = 0 := by
      by_contra hpz
      exact hnot ⟨⟨z.1, hpz⟩, z.2⟩
    exact hpz
  have hcardpos : (0 : ℝ) < Fintype.card β := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty β›
  have hpos : (0 : ℝ) < 1 / (Fintype.card β : ℝ) :=
    div_pos zero_lt_one hcardpos
  rw [hu y] at hzero
  exact (ne_of_gt hpos) hzero

theorem uniform_image_support_bijective
    {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (p : α → ℝ) (f : α → β) (hu : UniformImage p f)
    (heq : (supportPoints p).card = Fintype.card β) :
    Function.Bijective (fun x : {x // p x ≠ 0} => f x.1) := by
  classical
  let S := {x // p x ≠ 0}
  let fS : S → β := fun x => f x.1
  have hsurj := uniform_image_support_surjective p f hu
  have hcardS : Fintype.card S = Fintype.card β := by
    have hcard' : Fintype.card S = (supportPoints p).card := by
      simpa [S, supportPoints] using
        (Fintype.card_subtype (fun x => p x ≠ 0))
    exact hcard'.trans heq
  let e : β ≃ S := Fintype.equivOfCardEq hcardS.symm
  let g : β → β := fun y => fS (e y)
  have hgsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨e.symm x, by simpa [g] using hx⟩
  have hginj : Function.Injective g := Finite.injective_iff_surjective.mpr hgsurj
  constructor
  · intro a b hab
    exact e.symm.injective (hginj (by simpa [g] using hab))
  · exact hsurj

theorem k_uniform_support_lower_bound {N k : ℕ} (p : BitString N → ℝ)
    (_hp : IsPMF p) (hkN : k ≤ N) (hu : KUniform (N := N) (k := k) p) :
    Fintype.card (BitString k) ≤ (supportPoints p).card := by
  classical
  let e : Fin k → Fin N := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkN⟩
  have he : Function.Injective e := by
    intro a b hab
    have hval : a.val = b.val := congrArg (fun z : Fin N => z.val) hab
    exact Fin.ext hval
  have hsurj :
      Function.Surjective
        (fun x : {x // p x ≠ 0} => fun i => x.1 (e i)) :=
    uniform_image_support_surjective p (fun x i => x (e i)) (hu e he)
  have hcard := Fintype.card_le_of_surjective
    (fun x : {x // p x ≠ 0} => fun i => x.1 (e i)) hsurj
  have hs : Fintype.card {x // p x ≠ 0} = (supportPoints p).card := by
    simpa [supportPoints] using
      (Fintype.card_subtype (fun x => p x ≠ 0))
  simpa [hs] using hcard

theorem k_uniform_support_power_lower_bound {N k : ℕ} (p : BitString N → ℝ)
    (hp : IsPMF p) (hkN : k ≤ N) (hu : KUniform (N := N) (k := k) p) :
    2 ^ k ≤ (supportPoints p).card := by
  simpa [Fintype.card_fun] using k_uniform_support_lower_bound p hp hkN hu
def replaceCoordinate {N k : ℕ} (e : Fin k → Fin N) (j : Fin N) (i : Fin k) :
    Fin k → Fin N := fun r => if r = i then j else e r

theorem replaceCoordinate_injective {N k : ℕ} (e : Fin k → Fin N)
    (he : Function.Injective e) (j : Fin N) (hj : ∀ r, e r ≠ j) (i : Fin k) :
    Function.Injective (replaceCoordinate e j i) := by
  intro a b hab
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · exact hb.symm
    · have hval := hab
      simp [replaceCoordinate, hb] at hval
      exact False.elim ((hj b) hval.symm)
  · by_cases hb : b = i
    · subst b
      have hval := hab
      simp [replaceCoordinate, ha] at hval
      exact False.elim ((hj a) hval)
    · have hval := hab
      simp [replaceCoordinate, ha, hb] at hval
      exact he hval

/-- Any extra coordinate, viewed through a bijective `k`-coordinate
projection, changes on every single-coordinate flip. -/
theorem extra_coordinate_flip {N k : ℕ} (p : BitString N → ℝ)
    (hu : KUniform (N := N) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k))
    (e : Fin k → Fin N) (he : Function.Injective e)
    (j : Fin N) (hj : ∀ r, e r ≠ j) :
    ∃ f : BitString k → Bool,
      (∀ x : {x // p x ≠ 0}, f (fun r => x.1 (e r)) = x.1 j) ∧
      (∀ y i, f (flipAt y i) = !f y) := by
  classical
  let S := {x // p x ≠ 0}
  let proj : S → BitString k := fun x r => x.1 (e r)
  have hb0 : Function.Bijective proj := by
    exact uniform_image_support_bijective p (fun x r => x (e r)) (hu e he) heq
  let E : S ≃ BitString k := Equiv.ofBijective proj hb0
  let f : BitString k → Bool := fun y => (E.symm y).1 j
  refine ⟨f, ?_, ?_⟩
  · intro x
    change (E.symm (proj x)).1 j = x.1 j
    rw [← (show E x = proj x from rfl), E.symm_apply_apply]
  · intro y i
    let e' := replaceCoordinate e j i
    have he' : Function.Injective e' :=
      replaceCoordinate_injective e he j hj i
    have hb' : Function.Bijective (fun x : S => fun r => x.1 (e' r)) :=
      uniform_image_support_bijective p (fun x r => x (e' r)) (hu e' he') heq
    let x : S := E.symm y
    let y' := flipAt y i
    let x' : S := E.symm y'
    have hne : (E.symm y).1 j ≠ (E.symm y').1 j := by
      intro hs
      have hproj : proj x = y := E.apply_symm_apply y
      have hproj' : proj x' = y' := E.apply_symm_apply y'
      have hxproj : ∀ r, x.1 (e r) = y r := by
        intro r
        simpa [proj] using congrFun hproj r
      have hxproj' : ∀ r, x'.1 (e r) = y' r := by
        intro r
        simpa [proj] using congrFun hproj' r
      have halt : (fun r => x.1 (e' r)) = (fun r => x'.1 (e' r)) := by
        funext r
        by_cases hri : r = i
        · subst r
          simpa [e', replaceCoordinate, x, x'] using hs
        · calc
            x.1 (e' r) = x.1 (e r) := by simp [e', replaceCoordinate, hri]
            _ = y r := hxproj r
            _ = y' r := by simp [y', flipAt, hri]
            _ = x'.1 (e r) := (hxproj' r).symm
            _ = x'.1 (e' r) := by simp [e', replaceCoordinate, hri]
      have hxx' := hb'.1 halt
      have hyy' : y = y' := by
        simpa [x, x'] using congrArg E hxx'
      have hbit := congrFun hyy' i
      have hflip : y i = !y i := by simpa [y', flipAt] using hbit
      exact (Bool.self_ne_not (y i)) hflip
    have hne' : f y' ≠ f y := by
      intro h
      exact hne h.symm
    exact Bool.eq_not_iff.mpr hne'

/-- A Boolean function that changes value under every coordinate flip is
parity plus a constant. -/
theorem flip_characterization {k : ℕ} (f : BitString k → Bool)
    (hflip : ∀ x i, f (flipAt x i) = !f x) :
    ∀ x, bitValue (f x) = parity x + bitValue (f (allFalse k)) := by
  classical
  let invariant (x : BitString k) : ZMod 2 := bitValue (f x) - parity x
  have hstep : ∀ x i, invariant (flipAt x i) = invariant x := by
    intro x i
    simp only [invariant, hflip, bitValue_not, parity_flipAt]
    ring
  let encode (s : Finset (Fin k)) : BitString k := fun i => decide (i ∈ s)
  let support (x : BitString k) : Finset (Fin k) :=
    Finset.univ.filter (fun i => x i = true)
  have hencode : ∀ x, encode (support x) = x := by
    intro x
    funext i
    simp [encode, support]
  have hconst : ∀ s : Finset (Fin k), invariant (encode s) = invariant (allFalse k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => change invariant (fun _ => false) = invariant (fun _ => false); rfl
    | @insert a s has ih =>
      have hflipEncode : encode (insert a s) = flipAt (encode s) a := by
        funext i
        by_cases hia : i = a
        · subst i
          simp [encode, flipAt, has]
        · simp [encode, flipAt, hia, has]
      rw [hflipEncode, hstep, ih]
  intro x
  have hx := hconst (support x)
  rw [hencode x] at hx
  dsimp [invariant] at hx
  have h := (sub_eq_iff_eq_add).mp hx
  simpa [parity, allFalse, bitValue, add_comm] using h

theorem extra_coordinate_parity {N k : ℕ} (p : BitString N → ℝ)
    (hu : KUniform (N := N) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k))
    (e : Fin k → Fin N) (he : Function.Injective e)
    (j : Fin N) (hj : ∀ r, e r ≠ j) :
    ∃ f : BitString k → Bool,
      (∀ x : {x // p x ≠ 0}, f (fun r => x.1 (e r)) = x.1 j) ∧
      (∀ y, bitValue (f y) = parity y + bitValue (f (allFalse k))) := by
  obtain ⟨f, hcoord, hflip⟩ :=
    extra_coordinate_flip p hu heq e he j hj
  exact ⟨f, hcoord, flip_characterization f hflip⟩


end P05UniformSupport

theorem solution {N k : ℕ} (_hk : 2 ≤ k) (_hN : k ≤ N)
    (p : P05UniformSupport.BitString N → ℝ) (_hp : P05UniformSupport.IsPMF p)
    (hu : P05UniformSupport.KUniform (N := N) (k := k) p)
    (heq : (P05UniformSupport.supportPoints p).card =
      Fintype.card (P05UniformSupport.BitString k))
    (e : Fin k → Fin N) (he : Function.Injective e)
    (j : Fin N) (hj : ∀ r, e r ≠ j) :
    ∃ f : P05UniformSupport.BitString k → Bool,
      (∀ x : {x // p x ≠ 0}, f (fun r => x.1 (e r)) = x.1 j) ∧
      (∀ y, P05UniformSupport.bitValue (f y) =
        P05UniformSupport.parity y +
          P05UniformSupport.bitValue (f (P05UniformSupport.allFalse k))) :=
  P05UniformSupport.extra_coordinate_parity p hu heq e he j hj

