-- Prove2me | solution 1 for PrimeGap186.trial_flat_radix_schedule
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:31:36.428801+00:00
-- url     : https://prove2.me/submissions/85e2a65f-a7b1-4580-b2b8-8115bc6828e6

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_08.hex_e9.Thm_PrimeGap186_trial_in_place_butterfly_stage
open MeasureTheory Set PrimeGap186
namespace PrimeGap186.Loop
variable {R : Type} [CommRing R]
def stage (H d : ℕ) (op : ℕ → R → R → R × R) (a : ℕ → R) : ℕ → R :=
  (List.range (H/2)).foldl (fun (z : ℕ → R) (k : ℕ) =>
    let p := 2*d*(k/d)+k%d
    let v := op (k%d) (z p) (z (p+d))
    fun i => if i = p then v.1 else if i = p+d then v.2 else z i) a
def down (H : ℕ) (tw : ℕ → R) : ℕ → (ℕ → R) → ℕ → R :=
  Nat.rec (motive := fun _ => (ℕ → R) → ℕ → R) (fun a => a)
    (fun n recu a => recu (stage H (2^n)
      (fun j l r => (l+r,(l-r)*tw (j*(H/(2*2^n))))) a))
def up (H : ℕ) (tw : ℕ → R) : ℕ → (ℕ → R) → ℕ → R :=
  Nat.rec (motive := fun _ => (ℕ → R) → ℕ → R) (fun a => a)
    (fun n recu a => stage H (2^n)
      (fun j l r => (l+r*tw (j*(H/(2*2^n))),l-r*tw (j*(H/(2*2^n))))) (recu a))
def fw : ℕ → R → (ℕ → R) → ℕ → R :=
  Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
    (fun n recu x a i => if i < 2^n then
      recu (x^2) (fun j => a j + a (2^n+j)) i else
      recu (x^2) (fun j => (a j - a (2^n+j))*x^j) (i-2^n))
def bw : ℕ → R → (ℕ → R) → ℕ → R :=
  Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
    (fun n recu x a i =>
      let j := if i < 2^n then i else i-2^n
      let l := recu (x^2) a j
      let r := recu (x^2) (fun k => a (2^n+k)) j * x^j
      if i < 2^n then l+r else l-r)
lemma one (H d b s : ℕ) (hd : 0 < d) (hs : H = 2*d*s) (hb : b < s)
    (op : ℕ → R → R → R × R) (a : ℕ → R) (j : ℕ) (hj : j < d) :
    let p := 2*d*b+j
    (stage H d op a p,stage H d op a (p+d)) = op j (a p) (a (p+d)) := by
  have hc : d*b+j < H/2 := by
    rw [hs,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have h := Nat.mul_le_mul_left d hb
    rw [Nat.mul_succ] at h
    omega
  exact trial_in_place_butterfly_stage d (H/2) hd op a b j hj hc

set_option maxHeartbeats 2600000 in
lemma blocks (H : ℕ) (x : R) (tw : ℕ → R) (ht : ∀ i < H, tw i = x^i)
    (n s b : ℕ) (hs : H = 2^n*s) (hb : b < s)
    (a v : ℕ → R) (ha : ∀ j < 2^n, a (2^n*b+j) = v j) :
    ∀ i < 2^n, down H tw n a (2^n*b+i) = fw n (x^s) v i ∧
      up H tw n a (2^n*b+i) = bw n (x^s) v i := by
  induction n generalizing s b a v with
  | zero =>
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact ⟨ha 0 hi,ha 0 hi⟩
  | succ n ih =>
    let d := 2^n
    have hd : 0 < d := Nat.two_pow_pos _
    have eq : 2^(n+1) = 2*d := pow_succ' _ _
    rw [eq] at hs ha
    have hnext : H = 2^n*(s*2) := by rw [hs];unfold d;ring
    have hleft : 2*b < s*2 := by omega
    have hright : 2*b+1 < s*2 := by omega
    have hpow : x^(s*2) = (x^s)^2 := pow_mul _ _ _
    have ht' (j : ℕ) (hj : j < d) : tw (j*(H/(2*d))) = (x^s)^j := by
      have hw : H/(2*d) = s := by rw [hs,Nat.mul_div_cancel_left _ (by omega : 0 < 2*d)]
      have hlt : j*s < H := by rw [hs];exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      rw [hw,ht _ hlt, Nat.mul_comm j,pow_mul]
    have el (j : ℕ) : 2^n*(2*b)+j = 2*d*b+j := by unfold d;ring
    have er (j : ℕ) : 2^n*(2*b+1)+j = 2*d*b+j+d := by unfold d;ring
    have al (j : ℕ) (hj : j < d) : a (2*d*b+j) = v j := ha j (by omega)
    have ar (j : ℕ) (hj : j < d) : a (2*d*b+j+d) = v (d+j) := by
      rw [show 2*d*b+j+d = 2*d*b+(d+j) by omega]
      exact ha _ (by omega)
    let f := fun (j : ℕ) (l r : R) => (l+r,(l-r)*tw (j*(H/(2*d))))
    let g := fun (j : ℕ) (l r : R) => (l+r*tw (j*(H/(2*d))),l-r*tw (j*(H/(2*d))))
    let z := stage H d f a
    have az (j : ℕ) (hj : j < d) :
        (z (2*d*b+j),z (2*d*b+j+d)) =
          (v j+v (d+j),(v j-v (d+j))*(x^s)^j) := by
      have h := one H d b s hd hs hb f a j hj
      dsimp only [f] at h
      rw [al j hj,ar j hj,ht' j hj] at h
      exact h
    have fl := ih (s*2) (2*b) hnext hleft z (fun j => v j+v (d+j))
      (fun j hj => by rw [el];exact congrArg Prod.fst (az j hj))
    have fr := ih (s*2) (2*b+1) hnext hright z (fun j => (v j-v (d+j))*(x^s)^j)
      (fun j hj => by rw [er];exact congrArg Prod.snd (az j hj))
    have bl := ih (s*2) (2*b) hnext hleft a v
      (fun j hj => by rw [el];exact al j hj)
    have br := ih (s*2) (2*b+1) hnext hright a (fun j => v (d+j))
      (fun j hj => by rw [er];exact ar j hj)
    have ib (j : ℕ) (hj : j < d) :
        let l := bw n ((x^s)^2) v j
        let r := bw n ((x^s)^2) (fun k => v (d+k)) j * (x^s)^j
        (up H tw (n+1) a (2*d*b+j),up H tw (n+1) a (2*d*b+j+d)) = (l+r,l-r) := by
      have h := one H d b s hd hs hb g (up H tw n a) j hj
      have l := (bl j hj).2
      have r := (br j hj).2
      rw [el,hpow] at l
      rw [er,hpow] at r
      dsimp only [g] at h
      rw [l,r,ht' j hj] at h
      exact h
    intro i hi
    rw [eq] at hi ⊢
    change down H tw n z (2*d*b+i) =
      (if i < d then fw n ((x^s)^2) (fun j => v j+v (d+j)) i else
        fw n ((x^s)^2) (fun j => (v j-v (d+j))*(x^s)^j) (i-d)) ∧
      up H tw (n+1) a (2*d*b+i) =
        (let j := if i < d then i else i-d
         let l := bw n ((x^s)^2) v j
         let r := bw n ((x^s)^2) (fun k => v (d+k)) j * (x^s)^j
         if i < d then l+r else l-r)
    by_cases h : i < d
    · simp only [if_pos h]
      have hfl := (fl i h).1
      rw [el,hpow] at hfl
      exact ⟨hfl,congrArg Prod.fst (ib i h)⟩
    · simp only [if_neg h]
      have hj : i-d < d := by omega
      have hfr := (fr (i-d) hj).1
      rw [er,hpow] at hfr
      rw [show 2*d*b+i = 2*d*b+(i-d)+d by omega]
      exact ⟨hfr,congrArg Prod.snd (ib (i-d) hj)⟩
end PrimeGap186.Loop

open PrimeGap186.Loop
set_option maxHeartbeats 2600000 in
theorem solution {R : Type} [CommRing R] (n : ℕ) (x : R) (tw : ℕ → R) (ht : ∀ i < 2^n, tw i = x^i) (a : ℕ → R) :
    let H := 2^n
    let stage := fun (d : ℕ) (op : ℕ → R → R → R × R) (a : ℕ → R) =>
      (List.range (H/2)).foldl (fun (z : ℕ → R) (k : ℕ) =>
        let p := 2*d*(k/d)+k%d
        let v := op (k%d) (z p) (z (p+d))
        fun i => if i = p then v.1 else if i = p+d then v.2 else z i) a
    let down : ℕ → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => (ℕ → R) → ℕ → R) (fun a => a)
        (fun n recu a => recu (stage (2^n)
          (fun j l r => (l+r,(l-r)*tw (j*(H/(2*2^n))))) a))
    let up : ℕ → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => (ℕ → R) → ℕ → R) (fun a => a)
        (fun n recu a => stage (2^n)
          (fun j l r => (l+r*tw (j*(H/(2*2^n))),l-r*tw (j*(H/(2*2^n))))) (recu a))
    let fw : ℕ → R → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
        (fun n recu x a i => if i < 2^n then
          recu (x^2) (fun j => a j + a (2^n+j)) i else
          recu (x^2) (fun j => (a j - a (2^n+j))*x^j) (i-2^n))
    let bw : ℕ → R → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
        (fun n recu x a i =>
          let j := if i < 2^n then i else i-2^n
          let l := recu (x^2) a j
          let r := recu (x^2) (fun k => a (2^n+k)) j * x^j
          if i < 2^n then l+r else l-r)
    ∀ i < H, down n a i = fw n x a i ∧ up n a i = bw n x a i := by
  intro H D V U F B i hi
  have h := blocks (2^n) x tw ht n 1 0 (by rw [mul_one]) (by decide) a a (by simp) i hi
  simpa only [mul_zero,zero_add,pow_one] using! h
