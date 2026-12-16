-- Prove2me | solution 1 for P05ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:04:07.029969+00:00
-- url     : https://prove2.me/submissions/2f58be01-59dd-468f-8d8f-850f604837b2

import Definitions.hex_2b.hex_dc.Def_P05AResult
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace P05AStructure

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








end P05AStructure

namespace P05AFull
open P05AStructure

/-- The reusable parity description of one extra coordinate in an equality-case
support. -/
theorem extra_coordinate_is_parity {N k : ℕ} (p : BitString N → ℝ)
    (hu : KUniform (N := N) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k))
    (e : Fin k → Fin N) (he : Function.Injective e)
    (j : Fin N) (hj : ∀ r, e r ≠ j) :
    ∃ f : BitString k → Bool,
      (∀ x : {x // p x ≠ 0}, f (fun r => x.1 (e r)) = x.1 j) ∧
      (∀ y, bitValue (f y) = parity y + bitValue (f (allFalse k))) :=
  extra_coordinate_parity p hu heq e he j hj

/-- In the equality case, any fixed choice of `k` coordinates together with
one extra coordinate determines all support points. -/
theorem support_projection_bijective {N k : ℕ} (p : BitString N → ℝ)
    (hu : KUniform (N := N) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k))
    (e : Fin k → Fin N) (he : Function.Injective e) :
    Function.Bijective
      (fun x : {x // p x ≠ 0} => fun r => x.1 (e r)) :=
  uniform_image_support_bijective p (fun x r => x (e r)) (hu e he) heq

/-- Every point of the support has the mass of one uniform projection fiber. -/
theorem support_point_weight {N k : ℕ} (p : BitString N → ℝ)
    (f : BitString N → BitString k) (hu : UniformImage p f)
    (heq : (supportPoints p).card = Fintype.card (BitString k))
    (x : {x // p x ≠ 0}) :
    p x.1 = 1 / (Fintype.card (BitString k) : ℝ) := by
  classical
  letI : DecidablePred (fun z : BitString N => f z = f x.1) :=
    fun z => Classical.propDecidable (f z = f x.1)
  have hbij := uniform_image_support_bijective p f hu heq
  rw [← hu (f x.1)]
  unfold push
  symm
  apply Fintype.sum_eq_single (⟨x.1, rfl⟩ : {z // f z = f x.1})
  intro z hne
  by_contra hpz
  have hxs : (⟨z.1, hpz⟩ : {w // p w ≠ 0}) = x :=
    hbij.1 (z.2.trans rfl)
  have hval : z.1 = x.1 := congrArg Subtype.val hxs
  have hzeq : z = ⟨x.1, rfl⟩ := Subtype.ext hval
  exact hne hzeq

/-- Every support point in a `k`-uniform distribution attaining the bound
has mass `2⁻ᵏ`. -/
theorem k_uniform_support_point_weight {N k : ℕ} (p : BitString N → ℝ)
    (hu : KUniform (N := N) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k))
    (e : Fin k → Fin N) (he : Function.Injective e)
    (x : {x // p x ≠ 0}) :
    p x.1 = 1 / (2 ^ k : ℝ) := by
  have hw := support_point_weight p (fun z r => z (e r)) (hu e he) heq x
  simpa [Fintype.card_fun] using hw

/-- When there are exactly `k` coordinates, equality forces the uniform
distribution on the whole cube. -/
theorem equality_N_eq_k_uniform {k : ℕ} (p : BitString k → ℝ)
    (hu : KUniform (N := k) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k)) :
    ∀ y, p y = 1 / (2 ^ k : ℝ) := by
  have hsurj :
      Function.Surjective (fun x : {x // p x ≠ 0} => fun i => x.1 i) :=
    uniform_image_support_surjective p (fun x i => x i) (hu id (by
      intro a b h
      exact h))
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  have hxy : x.1 = y := by
    funext i
    exact congrFun hx i
  have hw := k_uniform_support_point_weight p hu heq id (by
    intro a b h
    exact h) x
  rw [← hxy]
  exact hw

/-- For `N = k + 1`, equality-case support is exactly the graph of an
extra-coordinate parity function, equivalently one parity class. -/
theorem equality_N_eq_k_add_one_parity_class {k : ℕ} (hk : 2 ≤ k)
    (p : BitString (k + 1) → ℝ)
    (hu : KUniform (N := k + 1) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k)) :
    ∃ c : ZMod 2, ∀ x : BitString (k + 1),
      (p x ≠ 0 ↔
        bitValue (x ⟨k, Nat.lt_succ_self k⟩) =
          parity (fun r => x ⟨r.val, lt_trans r.isLt (Nat.lt_succ_self k)⟩) + c) := by
  classical
  let e : Fin k → Fin (k + 1) :=
    fun r => ⟨r.val, lt_trans r.isLt (Nat.lt_succ_self k)⟩
  have he : Function.Injective e := by
    intro a b hab
    have hv : (e a).val = (e b).val :=
      congrArg (fun z : Fin (k + 1) => z.val) hab
    apply Fin.ext
    simpa [e] using hv
  let j : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hj : ∀ r, e r ≠ j := by
    intro r h
    have hv := congrArg Fin.val h
    simp [e, j] at hv
    omega
  obtain ⟨f, hcoord, hparity⟩ :=
    extra_coordinate_is_parity p hu heq e he j hj
  let proj (x : BitString (k + 1)) : BitString k := fun r => x (e r)
  let c : ZMod 2 := bitValue (f (allFalse k))
  refine ⟨c, ?_⟩
  intro x
  constructor
  · intro hx
    have hcx := hcoord ⟨x, hx⟩
    have hcx' : f (proj x) = x j := by simpa [proj] using hcx
    calc
      bitValue (x j) = bitValue (f (proj x)) := by rw [hcx']
      _ = parity (proj x) + c := hparity _
  · intro hx
    have hsurj :
        Function.Surjective (fun z : {z // p z ≠ 0} => proj z.1) :=
      uniform_image_support_surjective p (fun z r => z (e r)) (hu e he)
    obtain ⟨z, hz⟩ := hsurj (proj x)
    have hz' : proj z.1 = proj x := by simpa using hz
    have hcoordz : f (proj z.1) = z.1 j := by
      simpa [proj] using hcoord z
    have hzbit : bitValue (z.1 j) = parity (proj x) + c := by
      calc
        bitValue (z.1 j) = bitValue (f (proj z.1)) := by rw [hcoordz]
        _ = parity (proj z.1) + c := hparity _
        _ = parity (proj x) + c := by rw [hz']
    have hbit : z.1 j = x j := by
      have hv : bitValue (z.1 j) = bitValue (x j) :=
        hzbit.trans hx.symm
      cases hzj : z.1 j <;> cases hxj : x j <;>
        simp [bitValue, hzj, hxj] at hv ⊢
    have hzx : z.1 = x := by
      funext i
      by_cases hi : i.val < k
      · let r : Fin k := ⟨i.val, hi⟩
        have hidx : e r = i := by
          apply Fin.ext
          rfl
        have hp := congrFun hz r
        change z.1 (e r) = x (e r) at hp
        simpa [hidx] using hp
      · have hi' : i.val = k := by omega
        have hidx : i = j := Fin.ext hi'
        simpa [hidx] using hbit
    have hsupport : p x ≠ 0 := by
      simpa [hzx] using z.2
    exact hsupport


/-- Two extra coordinates in an equality case have constant XOR on the
support, since both are parity plus a constant over the same base projection. -/
theorem extra_coordinate_xor_constant {N k : ℕ} (p : BitString N → ℝ)
    (e : Fin k → Fin N) (j ℓ : Fin N)
    (f g : BitString k → Bool)
    (hfj : ∀ x : {x // p x ≠ 0}, f (fun r => x.1 (e r)) = x.1 j)
    (hgl : ∀ x : {x // p x ≠ 0}, g (fun r => x.1 (e r)) = x.1 ℓ)
    (hfp : ∀ y, bitValue (f y) = parity y + bitValue (f (allFalse k)))
    (hgp : ∀ y, bitValue (g y) = parity y + bitValue (g (allFalse k)))
    (x : {x // p x ≠ 0}) :
    bitValue (x.1 j) + bitValue (x.1 ℓ) =
      bitValue (f (allFalse k)) + bitValue (g (allFalse k)) := by
  calc
    bitValue (x.1 j) + bitValue (x.1 ℓ) =
        bitValue (f (fun r => x.1 (e r))) +
          bitValue (g (fun r => x.1 (e r))) := by rw [hfj x, hgl x]
    _ = bitValue (f (allFalse k)) + bitValue (g (allFalse k)) := by
      rw [hfp, hgp]
      let y := fun r => x.1 (e r)
      have hy : parity y + parity y = 0 := by
        have hchar : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [← two_mul, hchar]
        simp
      calc
        parity y + bitValue (f (allFalse k)) +
            (parity y + bitValue (g (allFalse k))) =
            (parity y + parity y) +
              (bitValue (f (allFalse k)) + bitValue (g (allFalse k))) := by
                ac_rfl
        _ = bitValue (f (allFalse k)) + bitValue (g (allFalse k)) := by
          rw [hy, zero_add]


/-- Two distinct coordinates outside a chosen `k`-set cannot coexist in an
equality-case support when `k ≥ 2`. -/
theorem no_two_extra_coordinates {N k : ℕ} (hk : 2 ≤ k)
    (p : BitString N → ℝ)
    (hu : KUniform (N := N) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k))
    (e : Fin k → Fin N) (he : Function.Injective e)
    (j ℓ : Fin N) (hne : j ≠ ℓ)
    (hj : ∀ r, e r ≠ j) (hℓ : ∀ r, e r ≠ ℓ) : False := by
  classical
  obtain ⟨f, hfj, hfp⟩ := extra_coordinate_is_parity p hu heq e he j hj
  obtain ⟨g, hgl, hgp⟩ := extra_coordinate_is_parity p hu heq e he ℓ hℓ
  let i0 : Fin k := ⟨0, Nat.zero_lt_two.trans_le hk⟩
  let i1 : Fin k := ⟨1, Nat.lt_of_lt_of_le (by decide) hk⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [i0, i1] at hv
  let e0 : Fin k → Fin N := replaceCoordinate e j i0
  have he0 : Function.Injective e0 :=
    replaceCoordinate_injective e he j hj i0
  have hℓ0 : ∀ r, e0 r ≠ ℓ := by
    intro r
    by_cases hr : r = i0
    · subst r
      simp [e0, replaceCoordinate, hne]
    · simp [e0, replaceCoordinate, hr, hℓ r]
  let e1 : Fin k → Fin N := replaceCoordinate e0 ℓ i1
  have he1 : Function.Injective e1 :=
    replaceCoordinate_injective e0 he0 ℓ hℓ0 i1
  have he1i0 : e1 i0 = j := by
    simp [e1, replaceCoordinate, e0, h01]
  have he1i1 : e1 i1 = ℓ := by
    simp [e1, replaceCoordinate]
  have hsurj :
      Function.Surjective (fun x : {x // p x ≠ 0} => fun r => x.1 (e1 r)) :=
    uniform_image_support_surjective p (fun x r => x (e1 r)) (hu e1 he1)
  let y0 : BitString k := allFalse k
  let y1 : BitString k := Function.update (allFalse k) i1 true
  obtain ⟨x0, hx0⟩ := hsurj y0
  obtain ⟨x1, hx1⟩ := hsurj y1
  have hx0j : x0.1 j = false := by
    have hp := congrFun hx0 i0
    change x0.1 (e1 i0) = y0 i0 at hp
    rw [he1i0] at hp
    simpa [y0, allFalse] using hp
  have hx0ℓ : x0.1 ℓ = false := by
    have hp := congrFun hx0 i1
    change x0.1 (e1 i1) = y0 i1 at hp
    rw [he1i1] at hp
    simpa [y0, allFalse] using hp
  have hx1j : x1.1 j = false := by
    have hp := congrFun hx1 i0
    change x1.1 (e1 i0) = y1 i0 at hp
    rw [he1i0] at hp
    simpa [y1, allFalse, Function.update, h01] using hp
  have hx1ℓ : x1.1 ℓ = true := by
    have hp := congrFun hx1 i1
    change x1.1 (e1 i1) = y1 i1 at hp
    rw [he1i1] at hp
    simpa [y1, Function.update] using hp
  have hxor0 := extra_coordinate_xor_constant p e j ℓ f g hfj hgl hfp hgp x0
  have hxor1 := extra_coordinate_xor_constant p e j ℓ f g hfj hgl hfp hgp x1
  simp [hx0j, hx0ℓ, bitValue] at hxor0
  simp [hx1j, hx1ℓ, bitValue] at hxor1
  rw [← hxor0] at hxor1
  norm_num at hxor1

/-- Equality in the support bound forces `N ≤ k + 1`. -/
theorem equality_dimension_bound {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N)
    (p : BitString N → ℝ)
    (hu : KUniform (N := N) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k)) :
    N ≤ k + 1 := by
  by_contra hbound
  have hkn : k + 2 ≤ N := by omega
  let e : Fin k → Fin N := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkN⟩
  have he : Function.Injective e := by
    intro a b hab
    have hv : (e a).val = (e b).val :=
      congrArg (fun z : Fin N => z.val) hab
    apply Fin.ext
    simpa [e] using hv
  let j : Fin N := ⟨k, by omega⟩
  let ℓ : Fin N := ⟨k + 1, by omega⟩
  have hne : j ≠ ℓ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [j, ℓ] at hv
  have hj : ∀ r, e r ≠ j := by
    intro r h
    have hv := congrArg Fin.val h
    simp [e, j] at hv
    omega
  have hℓ : ∀ r, e r ≠ ℓ := by
    intro r h
    have hv := congrArg Fin.val h
    simp [e, ℓ] at hv
    omega
  exact (no_two_extra_coordinates hk p hu heq e he j ℓ hne hj hℓ).elim
/-- The preceding support classification and atom-mass result determine the
entire distribution in the `k+1` equality case. -/
theorem equality_N_eq_k_add_one_distribution {k : ℕ} (hk : 2 ≤ k)
    (p : BitString (k + 1) → ℝ)
    (hu : KUniform (N := k + 1) (k := k) p)
    (heq : (supportPoints p).card = Fintype.card (BitString k)) :
    ∃ c : ZMod 2, ∀ x : BitString (k + 1),
      p x =
        if bitValue (x ⟨k, Nat.lt_succ_self k⟩) =
            parity (fun r => x ⟨r.val, lt_trans r.isLt (Nat.lt_succ_self k)⟩) + c
        then 1 / (2 ^ k : ℝ) else 0 := by
  obtain ⟨c, hclass⟩ :=
    equality_N_eq_k_add_one_parity_class hk p hu heq
  let e : Fin k → Fin (k + 1) :=
    fun r => ⟨r.val, lt_trans r.isLt (Nat.lt_succ_self k)⟩
  have he : Function.Injective e := by
    intro a b hab
    have hv : (e a).val = (e b).val :=
      congrArg (fun z : Fin (k + 1) => z.val) hab
    apply Fin.ext
    simpa [e] using hv
  refine ⟨c, ?_⟩
  intro x
  by_cases hp : p x ≠ 0
  · have hgraph := (hclass x).mp hp
    have hw := k_uniform_support_point_weight p hu heq e he ⟨x, hp⟩
    simp [hgraph, hw]
  · have hgraph :
        ¬ (bitValue (x ⟨k, Nat.lt_succ_self k⟩) =
          parity (fun r => x ⟨r.val, lt_trans r.isLt (Nat.lt_succ_self k)⟩) + c) := by
      intro hg
      exact hp ((hclass x).mpr hg)
    have hz : p x = 0 := by
      exact not_ne_iff.mp hp
    simp [hgraph, hz]



private theorem classify : Classification := by
  intro N k hk hn p hp hu
  refine ⟨k_uniform_support_power_lower_bound p hp hn hu,?_⟩
  intro eq
  have c : (supportPoints p).card = Fintype.card (BitString k) := by simpa [Fintype.card_fun] using eq
  refine ⟨equality_dimension_bound hk hn p hu c,?_,?_,?_,?_⟩
  · intro x hx
    exact k_uniform_support_point_weight p hu c (Fin.castLEEmb hn) (Fin.castLEEmb hn).injective ⟨x,hx⟩
  · intro h;subst N;exact equality_N_eq_k_uniform p hu c
  · intro e he j hj
    obtain ⟨f,hf,ff⟩ := extra_coordinate_is_parity p hu c e he j hj
    refine ⟨bitValue (f (allFalse k)),fun x hx => ?_⟩
    exact (congrArg bitValue (hf ⟨x,hx⟩).symm).trans (ff _)
  · intro h;subst N;exact equality_N_eq_k_add_one_distribution hk p hu c

open Finset
variable {g k : ℕ}
private def toggle (t : Board g k) : Board g k ≃ Board g k where
  toFun x := fun j => x j ^^ t j
  invFun x := fun j => x j ^^ t j
  left_inv x := by funext j;simp
  right_inv x := by funext j;simp
private theorem translated (t x : Board g k) : syndrome (toggle t x) = syndrome x + syndrome t := by
  have b (u v : Bool) : bitValue (u ^^ v) = bitValue u + bitValue v := by
    cases v
    · simp [bitValue]
    · simp [bitValue_not,show bitValue true = 1 from rfl]
  funext i;unfold syndrome parity
  simp only [toggle,Equiv.coe_fn_mk,b,sum_add_distrib,Pi.add_apply]
private theorem neg2 (x : ZMod 2) : x + x = 0 := by
  exact (show ∀ b : ZMod 2, b + b = 0 by decide) x

private theorem onto (g k) (b : Syndrome g) : ∃ x : Board g k, syndrome x=b := by
  have ex (i : Fin g) : ∃ z, bitValue z=b i := by
    have two : ∀ y : ZMod 2, ∃ z, bitValue z=y := by decide
    exact two _
  choose f hf using ex
  refine ⟨fun z => if z.2=0 then f z.1 else false,?_⟩
  funext i;unfold syndrome parity;rw [sum_eq_single 0]
  · simpa using hf i
  · intro j _ hj;simp [hj,bitValue]
  · simp

private theorem equalMass {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (p : A → ℝ) (hp : IsPMF p) (f : A → B)
    (h : ∀ y z, ∃ e : A ≃ A, (∀ x, f x=y ↔ f (e x)=z) ∧ (∀ x, p x=p (e x))) : UniformImage p f := by
  classical
  intro y
  have eq (z) : push p f z = push p f y := by
    obtain ⟨e,b,m⟩ := h z y
    exact Fintype.sum_equiv (Equiv.subtypeEquiv e b) (fun x => p x.1) (fun x => p x.1) (fun x => m _)
  have a : ∑ z, push p f z = 1 := (Fintype.sum_fiberwise f p).trans hp.2
  calc
    _ = 1 / (Fintype.card B : ℝ) := by
      apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card B:ℝ) ≠ 0)).mpr
      rw [←a];rw [mul_comm,←nsmul_eq_mul,←card_univ,←sum_const];exact sum_congr rfl (fun z _ => (eq z).symm)
private theorem uniform (g k) : IsPMF (flat g k) := by
  constructor
  · intro;unfold flat;positivity
  · simp only [flat,sum_const,card_univ,nsmul_eq_mul];have h : (Fintype.card (Board g k):ℝ) ≠ 0 := by positivity
    field_simp
private theorem mass0 (g k) : push (flat g k) syndrome 0 = 1/(2^g:ℝ) := by
  have eq : UniformImage (flat g k) syndrome := by
    apply equalMass _ (uniform _ _)
    intro a b;obtain ⟨t,ht⟩ := onto g k (b-a)
    refine ⟨toggle t,?_,fun _ => rfl⟩
    intro x;rw [translated,ht,add_comm,←eq_sub_iff_add_eq']
    simp
  simpa [Syndrome,Fintype.card_fun,ZMod.card] using eq 0
private theorem pmf (g k) : IsPMF (blocks g k) := by
  classical
  refine ⟨fun x => ?_,?_⟩
  · unfold blocks;split;exact mul_nonneg (by positivity) ((uniform g k).1 _);exact le_rfl
  · rw [←Fintype.sum_subtype_add_sum_subtype (fun x : Board g k => syndrome x = 0)]
    have h : (∑ x : {x : Board g k // syndrome x = 0}, flat g k x.val) = 1 / (2^g:ℝ) := by
      have aux := mass0 g k
      unfold push at aux
      refine Eq.trans ?_ aux
      apply sum_congr _ (fun _ _ => rfl)
      exact congrArg (@Finset.univ {x : Board g k // syndrome x = 0}) (Subsingleton.elim _ _)
    have pos : (∑ x : {x : Board g k // syndrome x = 0}, blocks g k x.val) =
        (2:ℝ)^g * (∑ x : {x : Board g k // syndrome x = 0}, flat g k x.val) := by
      rw [mul_sum];exact sum_congr rfl (fun x _ => if_pos x.property)
    have zero : (∑ x : {x : Board g k // ¬ syndrome x = 0}, blocks g k x.val) = 0 :=
      sum_eq_zero (fun x _ => if_neg x.property)
    rw [pos,zero,add_zero,h];field_simp

private theorem extend {s : ℕ} (hs : s ≤ k) (e : Fin s → Place g k) (he : Function.Injective e)
    (z : BitString s) : ∃ t : Board g k, syndrome t = 0 ∧ ∀ r, t (e r) = z r := by
  classical
  have missing (i : Fin g) : ∃ j : Fin (k+1), ∀ r, e r ≠ (i,j) := by
    by_contra! no
    choose f hf using no
    have inj : Function.Injective f := fun a b eq => (Prod.mk.inj ((hf a).symm.trans ((congrArg e eq).trans (hf b)))).2
    have h := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at h;omega
  choose j hj using missing
  let x := Function.extend e z (fun _ => false)
  let p : Board g k := fun u => if u.2 = j u.1 then decide (syndrome x u.1=1) else false
  have corr : syndrome p = syndrome x := by
    funext i;change ∑ r, bitValue (p (i,r)) = syndrome x i
    rw [sum_eq_single (j i)]
    · have digit : ∀ b : ZMod 2, bitValue (decide (b=1)) = b := by decide
      simp [p,digit]
    · intro r _ hr;simp [p,hr,bitValue]
    · simp
  refine ⟨toggle p x,?_,?_⟩
  · rw [translated,corr];funext i;apply neg2
  · intro r
    have h : (e r).2 ≠ j (e r).1 := fun eq => hj (e r).1 r (Prod.ext rfl eq)
    change (x (e r) ^^ p (e r)) = z r
    simp [x,p,h,he.extend_apply]
private theorem marginals {s : ℕ} (hs : s≤k) (e : Fin s → Place g k) (he : Function.Injective e) :
    UniformImage (blocks g k) (fun x i => x (e i)) := by
  apply equalMass _ (pmf _ _);intro a b
  obtain ⟨t,h,z⟩ := extend hs e he (fun r => a r ^^ b r)
  refine ⟨toggle t,?_,fun x => by simp [blocks,translated,h,flat]⟩
  intro x;constructor
  · intro e';funext r;change (x (e r) ^^ t (e r)) = b r
    rw [z,show x (e r)=a r from congrFun e' r];simp
  · intro e';funext r
    have f : (x (e r) ^^ t (e r)) = b r := congrFun e' r
    rw [z] at f
    change x (e r) = a r
    exact (show ∀ u v w : Bool, (u ^^ (v ^^ w)) = w → u = v by decide) _ _ _ f

private theorem distance (g k) : (1/2 : ℝ) * (∑ x : Board g k, |blocks g k x - flat g k x|) = 1 - 1/(2^g:ℝ) := by
  have l : 1 ≤ (2:ℝ)^g := one_le_pow₀ (by norm_num)
  have diff (x : Board g k) : |blocks g k x - flat g k x| =
      blocks g k x + flat g k x - (2/2^g) * blocks g k x := by
    have h := (uniform g k).1 x
    unfold blocks;split
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_mul_of_one_le_left h l)),←mul_assoc,div_mul_cancel₀ _ (by positivity)];ring
    · simp [abs_of_nonneg h]
  simp_rw [diff];rw [sum_sub_distrib,sum_add_distrib,←mul_sum,(pmf g k).2,(uniform g k).2];ring
end P05AFull

theorem solution : P05AStructure.Classification ∧ P05AStructure.BlockTV := by
  exact ⟨P05AFull.classify,fun g k => ⟨P05AFull.pmf _ _,fun _ h _ e => P05AFull.marginals h _ e,P05AFull.distance _ _⟩⟩
