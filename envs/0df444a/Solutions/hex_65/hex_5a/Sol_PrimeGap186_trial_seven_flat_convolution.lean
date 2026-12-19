-- Prove2me | solution 1 for PrimeGap186.trial_seven_flat_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:34:08.490917+00:00
-- url     : https://prove2.me/submissions/5accd5f2-3331-4590-9f18-d2301586b826

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_b6.hex_3b.Thm_PrimeGap186_trial_flat_weighted_convolution
import Theorems.hex_18.hex_c5.Thm_PrimeGap186_trial_montgomery_twiddle_mask
import Theorems.hex_3f.hex_a7.Thm_PrimeGap186_trial_seven_residue_recovery
open MeasureTheory Set PrimeGap186
private lemma squash (p x n : ℕ) :
    (((fun y : ℕ => y*y%p)^[n] x : ℕ) : ZMod p) = (x : ZMod p)^(2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ZMod.natCast_mod,Nat.cast_mul,ih,pow_succ,pow_mul,sq]
private lemma params (p x u : ℕ)
    (hx : (fun y : ℕ => y*y%p)^[17] x + 1 ≡ 0 [MOD p])
    (hu : u*262144 ≡ 1 [MOD p]) :
    (x : ZMod p)^(2^17 : ℕ) = -1 ∧ (u:ZMod p)*((2*2^17:ℕ):ZMod p) = 1 := by
  constructor
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_zero,squash] at h
    exact eq_neg_of_add_eq_zero_left h
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
    rw [Nat.cast_mul,Nat.cast_one] at h
    exact h

set_option maxHeartbeats 4800000 in
theorem solution (n : ℕ) (hn : n = 17) (m r v : ℕ) (hr : r < 98264) (w : Fin m → ℕ)
    (a b : Fin m → ℕ → ℕ) :
    let mass := ∑ e, w e * (∑ i ∈ Finset.range 98264, a e i) * (∑ j ∈ Finset.range 98264, b e j)
    let V := fun p x s u : ℕ =>
      let tbl : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (2^64%p) (fun _ z => z*x%p)
      let tw := fun i : ℕ => (s : ZMod p) * Nat.cast (tbl i)
      let itw := fun i : ℕ => tw ((2^32-i) &&& (2^18-1))
      let H := 2^(n+1)
      let stage := fun (d : ℕ) (op : ℕ → ZMod p → ZMod p → ZMod p × ZMod p) (a : ℕ → ZMod p) =>
        (List.range (H/2)).foldl (fun (z : ℕ → ZMod p) (k : ℕ) =>
          let p := 2*d*(k/d)+k%d
          let v := op (k%d) (z p) (z (p+d))
          fun i => if i = p then v.1 else if i = p+d then v.2 else z i) a
      let down : ℕ → (ℕ → ZMod p) → ℕ → ZMod p :=
        Nat.rec (motive := fun _ => (ℕ → ZMod p) → ℕ → ZMod p) (fun a => a)
          (fun n recu a => recu (stage (2^n)
            (fun j l r => (l+r,(l-r)*tw (j*(H/(2*2^n))))) a))
      let up : ℕ → (ℕ → ZMod p) → ℕ → ZMod p :=
        Nat.rec (motive := fun _ => (ℕ → ZMod p) → ℕ → ZMod p) (fun a => a)
          (fun n recu a => stage (2^n)
            (fun j l r => (l+r*itw (j*(H/(2*2^n))),l-r*itw (j*(H/(2*2^n))))) (recu a))
      let pad := fun v : ℕ → ℕ => fun j => if j < 98264 then (v j : ZMod p) else 0
      let spec := fun i => ∑ e, (w e : ZMod p) * (down (n+1) (pad (a e)) i * down (n+1) (pad (b e)) i)
      (u : ZMod p) * up (n+1) spec r
    mass < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 → v ≤ mass →
    (v : ZMod 2305843009211596801) = V 2305843009211596801 1847831112329951780 1441151331001171969 2305834213118574601 →
    (v : ZMod 2305843009210023937) = V 2305843009210023937 916529243161027967 1026819031411200003 2305834213117001743 →
    (v : ZMod 2305843009208713217) = V 2305843009208713217 1425140121688322610 984033417611317511 2305834213115691028 →
    (v : ZMod 2305843009202159617) = V 2305843009202159617 2059109982532564674 2161711191012212820 2305834213109137453 →
    (v : ZMod 2305843009200586753) = V 2305843009200586753 2080346631511228614 126079314727538810 2305834213107564595 →
    (v : ZMod 2305843009196916737) = V 2305843009196916737 1462658780448565432 288195191775428864 2305834213103894593 →
    (v : ZMod 2305843009195868161) = V 2305843009195868161 1349052654207561213 144075468214960435 2305834213102846021 →
    v = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by
  intro mass V hm hv h0 h1 h2 h3 h4 h5 h6
  have check (p x y u s : ℕ) (hp : 0 < p) (hs : s*2^64 ≡ 1 [MOD p])
      (hx : (fun z : ℕ => z*z%p)^[17] x + 1 ≡ 0 [MOD p])
      (hy : x*y ≡ 1 [MOD p]) (hu : u*262144 ≡ 1 [MOD p])
      (h : (v : ZMod p) = V p x s u) :
      (v : ZMod p) = ((∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) : ℕ):ZMod p) := by
    obtain ⟨hroot,hlen⟩ := params p x u hx hu
    have hxy := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy
    rw [Nat.cast_mul,Nat.cast_one] at hxy
    have hscale := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hscale
    have hperiod : (x : ZMod p)^(2^18 : ℕ) = 1 := by
      rw [show (2^18 : ℕ) = 2^17*2 by decide,pow_mul,hroot]; simp
    let tbl : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (2^64%p) (fun _ z => z*x%p)
    let tw := fun i : ℕ => (s : ZMod p) * Nat.cast (tbl i)
    let itw := fun i : ℕ => tw ((2^32-i) &&& (2^18-1))
    have hh (i : ℕ) (hi : i < 2^(n+1)) :
        tw i = (x : ZMod p)^i ∧ itw i = (y : ZMod p)^i := by
      rw [hn] at hi
      have ht := trial_montgomery_twiddle_mask p x hp y hperiod hxy i hi
      change (s : ZMod p)*Nat.cast (tbl i) = _ ∧
        (s : ZMod p)*Nat.cast (tbl ((2^32-i) &&& (2^18-1))) = _
      constructor
      · exact (congrArg (fun z => (s : ZMod p)*z) ht.2.1).trans (by rw [←mul_assoc,hscale,one_mul])
      · exact (congrArg (fun z => (s : ZMod p)*z) ht.2.2.2).trans (by rw [←mul_assoc,hscale,one_mul])
    refine h.trans ?_
    conv_rhs => simp only [Nat.cast_sum,Nat.cast_mul]
    exact trial_flat_weighted_convolution n 98264 m r (x:ZMod p) y u (by rw [hn]; exact hroot) hxy (by rw [hn]; exact hlen)
      (by rw [hn]; decide) hr (fun e => (w e:ZMod p)) (fun e j => (a e j:ZMod p)) (fun e j => (b e j:ZMod p))
      tw itw (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)
  apply trial_seven_residue_recovery 98264 m r v hr w a b hm hv
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check 2305843009211596801 1847831112329951780 1786484268264423053 2305834213118574601 1441151331001171969 (by decide) (by decide) (by decide) (by decide) (by decide) h0
  · exact check 2305843009210023937 916529243161027967 1826193703243403133 2305834213117001743 1026819031411200003 (by decide) (by decide) (by decide) (by decide) (by decide) h1
  · exact check 2305843009208713217 1425140121688322610 1567107554112248859 2305834213115691028 984033417611317511 (by decide) (by decide) (by decide) (by decide) (by decide) h2
  · exact check 2305843009202159617 2059109982532564674 423779077655014451 2305834213109137453 2161711191012212820 (by decide) (by decide) (by decide) (by decide) (by decide) h3
  · exact check 2305843009200586753 2080346631511228614 2286446095871989774 2305834213107564595 126079314727538810 (by decide) (by decide) (by decide) (by decide) (by decide) h4
  · exact check 2305843009196916737 1462658780448565432 531884531410357615 2305834213103894593 288195191775428864 (by decide) (by decide) (by decide) (by decide) (by decide) h5
  · exact check 2305843009195868161 1349052654207561213 457228740356758634 2305834213102846021 144075468214960435 (by decide) (by decide) (by decide) (by decide) (by decide) h6
