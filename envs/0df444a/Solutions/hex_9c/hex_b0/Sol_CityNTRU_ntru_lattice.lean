-- Prove2me | solution 1 for CityNTRU.ntru_lattice
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:56.533067+00:00
-- url     : https://prove2.me/submissions/3b061450-e425-4e13-923c-0ac13809d81d

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRUSol
open CityNTRU
set_option linter.unusedSectionVars false

section
variable {N : ℕ} [NeZero N]

theorem conv_comm {α : Type*} [CommSemiring α] (a b : ZMod N → α) : conv a b = conv b a := by
  funext k
  unfold conv
  refine Fintype.sum_equiv (Equiv.subLeft k) _ _ (fun i => ?_)
  simp [mul_comm]

theorem conv_assoc {α : Type*} [CommSemiring α] (a b c : ZMod N → α) :
    conv (conv a b) c = conv a (conv b c) := by
  funext k
  unfold conv
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ (fun i => ?_)
  have h : k - j - (i - j) = k - i := by ring
  simp [h, mul_assoc]

theorem one_conv {α : Type*} [CommSemiring α] (a : ZMod N → α) : conv one a = a := by
  funext k
  simp [conv, one]

theorem conv_add {α : Type*} [CommSemiring α] (a b c : ZMod N → α) :
    conv a (b + c) = conv a b + conv a c := by
  funext k
  simp [conv, mul_add, Finset.sum_add_distrib]

theorem add_conv {α : Type*} [CommSemiring α] (a b c : ZMod N → α) :
    conv (a + b) c = conv a c + conv b c := by
  rw [conv_comm, conv_add, conv_comm c a, conv_comm c b]

theorem conv_smul {α : Type*} [CommSemiring α] (t : α) (a b : ZMod N → α) :
    conv a (t • b) = t • conv a b := by
  funext k
  simp [conv, Finset.mul_sum, mul_left_comm]

theorem smul_conv {α : Type*} [CommSemiring α] (t : α) (a b : ZMod N → α) :
    conv (t • a) b = t • conv a b := by
  rw [conv_comm, conv_smul, conv_comm]

theorem rot_conv {α : Type*} [CommSemiring α] (a b : ZMod N → α) :
    conv (rot a) b = rot (conv a b) := by
  funext k
  unfold conv rot
  refine Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun i => ?_)
  have h : k - 1 - (i - 1) = k - i := by ring
  simp [h]

theorem ev1_conv {α : Type*} [CommSemiring α] (a b : ZMod N → α) :
    ev1 (conv a b) = ev1 a * ev1 b := by
  unfold ev1 conv
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun k => by simp)

theorem ev1_add {α : Type*} [CommSemiring α] (a b : ZMod N → α) :
    ev1 (a + b) = ev1 a + ev1 b := by
  simp [ev1, Finset.sum_add_distrib]

theorem ev1_smul {α : Type*} [CommSemiring α] (t : α) (a : ZMod N → α) :
    ev1 (t • a) = t * ev1 a := by
  simp [ev1, Finset.mul_sum]

theorem red_conv (q : ℕ) (u v : ZMod N → ℤ) :
    red q (conv u v) = conv (red q u) (red q v) := by
  funext k
  simp [red, conv]

theorem red_one (q : ℕ) : red q (one : ZMod N → ℤ) = one := by
  funext k
  by_cases h : k = 0 <;> simp [red, one, h]

theorem red_add (q : ℕ) (u v : ZMod N → ℤ) : red q (u + v) = red q u + red q v := by
  funext k
  simp [red]

theorem red_smul (q : ℕ) (t : ℤ) (u : ZMod N → ℤ) :
    red q (t • u) = (t : ZMod q) • red q u := by
  funext k
  simp [red]

theorem zero_conv {α : Type*} [CommSemiring α] (a : ZMod N → α) : conv 0 a = 0 := by
  funext k
  simp [conv]

theorem red_zero (q : ℕ) : red q (0 : ZMod N → ℤ) = 0 := by
  funext k
  simp [red]

theorem red_self_smul (p : ℕ) (u : ZMod N → ℤ) : red p ((p : ℤ) • u) = 0 := by
  funext k
  simp [red]

theorem ev1_red (q : ℕ) (u : ZMod N → ℤ) : ev1 (red q u) = ((ev1 u : ℤ) : ZMod q) := by
  simp [ev1, red]

theorem red_lift {q : ℕ} [NeZero q] (y : ZMod N → ZMod q) : red q (lift y) = y := by
  funext k
  simp [red, lift]

theorem natAbs_le_normInf (a : ZMod N → ℤ) (i : ZMod N) : (a i).natAbs ≤ normInf a :=
  Finset.le_sup (f := fun i => (a i).natAbs) (Finset.mem_univ i)

theorem normInf_le {a : ZMod N → ℤ} {B : ℕ} (h : ∀ i, (a i).natAbs ≤ B) : normInf a ≤ B :=
  Finset.sup_le fun i _ => h i

theorem lift_red {q : ℕ} [NeZero q] (x : ZMod N → ℤ) (h : 2 * normInf x < q) :
    lift (red q x) = x := by
  funext i
  simp only [lift, red]
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  have h1 := natAbs_le_normInf x i
  have h2 : ((x i).natAbs : ℤ) = |x i| := Int.natCast_natAbs (x i)
  have h3 : (2 * ((x i).natAbs : ℤ)) < q := by exact_mod_cast (by omega : 2 * (x i).natAbs < q)
  rw [h2] at h3
  have h4 := abs_le.mp (le_refl |x i|)
  constructor <;> [skip; apply le_of_lt] <;> linarith [h4.1, h4.2]

theorem normInf_conv_le (a b : ZMod N → ℤ) : normInf (conv a b) ≤ normOne a * normInf b := by
  refine normInf_le fun k => ?_
  unfold conv normOne
  rw [Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (natAbs_le_normInf b _)

theorem normOne_le (a : ZMod N → ℤ) : normOne a ≤ N * normInf a := by
  unfold normOne
  refine (Finset.sum_le_card_nsmul _ _ (normInf a) fun i _ => natAbs_le_normInf a i).trans ?_
  simp [ZMod.card]

theorem normInf_add_le (a b : ZMod N → ℤ) : normInf (a + b) ≤ normInf a + normInf b :=
  normInf_le fun i => (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (natAbs_le_normInf a i) (natAbs_le_normInf b i))

theorem normInf_smul_le (p : ℕ) (a : ZMod N → ℤ) : normInf ((p : ℤ) • a) ≤ p * normInf a :=
  normInf_le fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (natAbs_le_normInf a i)

/-- The key equation `f * h = p g (mod q)` for an NTRU public key. -/
theorem key_eq (p q : ℕ) (f g : ZMod N → ℤ) (fq : ZMod N → ZMod q)
    (hfq : conv fq (red q f) = one) :
    red q ((p : ℤ) • g) = conv (red q f) (pubKey p q fq g) := by
  unfold pubKey
  rw [conv_smul, ← conv_assoc, conv_comm (red q f) fq, hfq, one_conv, red_smul]
  simp

/-- `f * (r * h + m) = p (r * g) + f * m (mod q)` whenever `f * h = p g (mod q)`. -/
theorem mask_eq (p q : ℕ) (h : ZMod N → ZMod q) (f g r m : ZMod N → ℤ)
    (hL : red q ((p : ℤ) • g) = conv (red q f) h) :
    conv (red q f) (enc q h r m) = red q ((p : ℤ) • conv r g + conv f m) := by
  unfold enc
  rw [conv_add, ← conv_assoc, conv_comm (red q f) (red q r), conv_assoc, ← hL, ← red_conv,
    ← red_conv, ← red_add, conv_smul]

/-- Decryption with any `f` satisfying the key equation. -/
theorem dec_core (p q : ℕ) [NeZero p] [NeZero q] (h : ZMod N → ZMod q) (f g r m : ZMod N → ℤ)
    (fp : ZMod N → ZMod p)
    (hL : red q ((p : ℤ) • g) = conv (red q f) h)
    (hfp : conv fp (red p f) = one)
    (hsmall : 2 * normInf ((p : ℤ) • conv r g + conv f m) < q) :
    dec p q f fp (enc q h r m) = red p m := by
  unfold dec decA
  rw [mask_eq p q h f g r m hL, lift_red _ hsmall, red_add, red_self_smul, zero_add, red_conv,
    ← conv_assoc, hfp, one_conv]

end

end CityNTRUSol

open CityNTRU in
/-- **The NTRU lattice (CS97).** `L_h = {(u, v) : v ≡ u*h mod q}` is a subgroup of `ℤ^{2N}`
of index `q^N`; it is closed under the rotation `(u, v) ↦ (x·u, x·v)`; for every integer lift
`H` of `h` it is generated by the rows of `[[I, H], [0, qI]]`, i.e.
`(u, v) ∈ L_h ↔ v = u*H + q·t` for some `t`, and that basis matrix has determinant `q^N`;
and for the NTRU public key `h = p·fq * g` it contains the short vector `(f, p·g)`. -/
theorem solution (N p q : ℕ) [NeZero N] [NeZero q] (h : ZMod N → ZMod q) :
    (∃ L : AddSubgroup ((ZMod N → ℤ) × (ZMod N → ℤ)),
      (L : Set ((ZMod N → ℤ) × (ZMod N → ℤ))) = latticeSet q h ∧ L.index = q ^ N) ∧
    (∀ u v : ZMod N → ℤ, (u, v) ∈ latticeSet q h → (rot u, rot v) ∈ latticeSet q h) ∧
    (∀ H : ZMod N → ℤ, red q H = h →
      (∀ u v : ZMod N → ℤ, (u, v) ∈ latticeSet q h ↔
        ∃ t : ZMod N → ℤ, v = conv u H + (q : ℤ) • t) ∧
      (Matrix.fromBlocks (1 : Matrix (ZMod N) (ZMod N) ℤ) (Matrix.of fun i j => H (j - i))
        0 ((q : ℤ) • (1 : Matrix (ZMod N) (ZMod N) ℤ))).det = (q : ℤ) ^ N) ∧
    (∀ (f g : ZMod N → ℤ) (fq : ZMod N → ZMod q), conv fq (red q f) = one →
      (f, (p : ℤ) • g) ∈ latticeSet q (pubKey p q fq g)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let φ : ((ZMod N → ℤ) × (ZMod N → ℤ)) →+ (ZMod N → ZMod q) :=
      { toFun := fun w => red q w.2 - conv (red q w.1) h
        map_zero' := by simp [CityNTRUSol.red_zero, CityNTRUSol.zero_conv]
        map_add' := fun x y => by
          simp only [Prod.snd_add, Prod.fst_add, CityNTRUSol.red_add, CityNTRUSol.add_conv]
          abel }
    refine ⟨φ.ker, ?_, ?_⟩
    · ext w
      simp [φ, latticeSet, AddMonoidHom.mem_ker, sub_eq_zero]
    · rw [AddSubgroup.index_ker]
      have hs : Function.Surjective φ := fun y =>
        ⟨(0, lift y), by simp [φ, CityNTRUSol.red_lift, CityNTRUSol.red_zero, CityNTRUSol.zero_conv]⟩
      rw [AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top, Nat.card_eq_fintype_card,
        Fintype.card_fun, ZMod.card, ZMod.card]
  · intro u v huv
    have huv' : red q v = conv (red q u) h := huv
    have h1 : red q (rot v) = rot (red q v) := rfl
    have h2 : red q (rot u) = rot (red q u) := rfl
    show red q (rot v) = conv (red q (rot u)) h
    rw [h1, h2, CityNTRUSol.rot_conv, ← huv']
  · intro H hH
    refine ⟨fun u v => ?_, ?_⟩
    · show red q v = conv (red q u) h ↔ _
      rw [← hH, ← CityNTRUSol.red_conv]
      constructor
      · intro e
        have hex : ∀ i, ∃ t : ℤ, v i = conv u H i + (q : ℤ) * t := fun i => by
          have hi := congrFun e i
          simp only [red] at hi
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
          obtain ⟨c, hc⟩ := hi
          exact ⟨-c, by linarith⟩
        choose t ht using hex
        exact ⟨t, funext fun i => by simp [ht i]⟩
      · rintro ⟨t, rfl⟩
        funext i
        simp [red]
    · rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_smul, Matrix.det_one,
        mul_one, ZMod.card]
  · intro f g fq hfq
    exact CityNTRUSol.key_eq p q f g fq hfq
