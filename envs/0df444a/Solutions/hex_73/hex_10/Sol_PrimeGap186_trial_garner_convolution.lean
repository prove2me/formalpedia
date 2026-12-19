-- Prove2me | solution 1 for PrimeGap186.trial_garner_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:45:19.500458+00:00
-- url     : https://prove2.me/submissions/b5adc47a-205e-4d20-9652-31a648e60099

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_17.hex_c4.Thm_PrimeGap186_trial_seven_garner_reconstruction
import Theorems.hex_b6.hex_3b.Thm_PrimeGap186_trial_flat_weighted_convolution
import Theorems.hex_18.hex_c5.Thm_PrimeGap186_trial_montgomery_twiddle_mask
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 2000000 in
private theorem unique186 (N m r v : ℕ) (hr : r < N) (w : Fin m → ℕ)
    (a b : Fin m → ℕ → ℕ) :
    let mass := ∑ e, w e * (∑ i ∈ Finset.range N, a e i) * (∑ j ∈ Finset.range N, b e j)
    let c := ∑ e, w e * ∑ i ∈ Finset.range (r+1), a e i * b e (r-i)
    mass < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 → v < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 →
    (∀ p ∈ ([2305843009211596801,2305843009210023937,2305843009208713217,2305843009202159617,2305843009200586753,2305843009196916737,2305843009195868161] : List ℕ), (v : ZMod p) = (c : ZMod p)) →
    v = c := by
  intro mass c hm hv h
  have hc : c ≤ mass := by
    unfold c mass
    apply Finset.sum_le_sum
    intro e _
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_of_lt hr)) (fun _ _ _ => Nat.zero_le _))
    apply Finset.sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    exact Finset.single_le_sum (f := b e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have h0 : v ≡ c [MOD 2305843009211596801] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009211596801 (by simp))
  have h1 : v ≡ c [MOD 2305843009210023937] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009210023937 (by simp))
  have g1 : v ≡ c [MOD 5316911983126365312211161035202625537] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 2305843009211596801) (n := 2305843009210023937) (by decide)).mp ⟨h0,h1⟩
  have h2 : v ≡ c [MOD 2305843009208713217] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009208713217 (by simp))
  have g2 : v ≡ c [MOD 12259964326869965223246361426623977795898511055673622529] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 5316911983126365312211161035202625537) (n := 2305843009208713217) (by decide)).mp ⟨g1,h2⟩
  have h3 : v ≡ c [MOD 2305843009202159617] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009202159617 (by simp))
  have g3 : v ≡ c [MOD 28269553036180969854849441758602969595093687545469579460084794968465211393] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 12259964326869965223246361426623977795898511055673622529) (n := 2305843009202159617) (by decide)).mp ⟨g2,h3⟩
  have h4 : v ≡ c [MOD 2305843009200586753] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009200586753 (by simp))
  have g4 : v ≡ c [MOD 65185151241703111250933162290202453873707119613988966935748801829407785277651375683780476929] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 28269553036180969854849441758602969595093687545469579460084794968465211393) (n := 2305843009200586753) (by decide)).mp ⟨g3,h4⟩
  have h5 : v ≡ c [MOD 2305843009196916737] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009196916737 (by simp))
  have g5 : v ≡ c [MOD 150306725294124835614881151983407503982610644961646654099983933801454895000552160278949555340631634702162460673] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 65185151241703111250933162290202453873707119613988966935748801829407785277651375683780476929) (n := 2305843009196916737) (by decide)).mp ⟨g4,h5⟩
  have h6 : v ≡ c [MOD 2305843009195868161] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h 2305843009195868161 (by simp))
  have g6 : v ≡ c [MOD 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353] := (Nat.modEq_and_modEq_iff_modEq_mul (m := 150306725294124835614881151983407503982610644961646654099983933801454895000552160278949555340631634702162460673) (n := 2305843009195868161) (by decide)).mp ⟨g5,h6⟩
  exact g6.eq_of_lt_of_lt hv (hc.trans_lt hm)

private lemma squash186 (p x n : ℕ) :
    (((fun y : ℕ => y*y%p)^[n] x : ℕ) : ZMod p) = (x : ZMod p)^(2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ZMod.natCast_mod,Nat.cast_mul,ih,pow_succ,pow_mul,sq]
private lemma params186 (p x u : ℕ)
    (hx : (fun y : ℕ => y*y%p)^[17] x + 1 ≡ 0 [MOD p])
    (hu : u*262144 ≡ 1 [MOD p]) :
    (x : ZMod p)^(2^17 : ℕ) = -1 ∧ (u:ZMod p)*((2*2^17:ℕ):ZMod p) = 1 := by
  constructor
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_zero,squash186] at h
    exact eq_neg_of_add_eq_zero_left h
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
    rw [Nat.cast_mul,Nat.cast_one] at h
    exact h

set_option maxHeartbeats 4200000 in
theorem solution (n : ℕ) (hn : n = 17) (m r : ℕ) (hr : r < 98264) (w : Fin m → ℕ)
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
    let x0 := V 2305843009211596801 1847831112329951780 1441151331001171969 2305834213118574601 
    let x1 := V 2305843009210023937 916529243161027967 1026819031411200003 2305834213117001743 
    let x2 := V 2305843009208713217 1425140121688322610 984033417611317511 2305834213115691028 
    let x3 := V 2305843009202159617 2059109982532564674 2161711191012212820 2305834213109137453 
    let x4 := V 2305843009200586753 2080346631511228614 126079314727538810 2305834213107564595 
    let x5 := V 2305843009196916737 1462658780448565432 288195191775428864 2305834213103894593 
    let x6 := V 2305843009195868161 1349052654207561213 144075468214960435 2305834213102846021 
    let digit := fun (p : ℕ) (x : ZMod p) (L : List (ℕ × ℕ × ℕ)) =>
      (L.foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < p then e.2.1 else e.2.1-p) : ZMod p)) * (e.2.2 : ZMod p)) x).val
    let d0 := digit 2305843009211596801 x0 []
    let d1 := digit 2305843009210023937 x1 [(2305843009211596801,d0,2305841543194520238)]
    let d2 := digit 2305843009208713217 x2 [(2305843009211596801,d0,2305842209563893018), (2305843009210023937,d1,922335444464880849)]
    let d3 := digit 2305843009202159617 x3 [(2305843009211596801,d0,768614092064802590), (2305843009210023937,d1,922336910477763108), (2305843009208713217,d2,1567972894413747653)]
    let d4 := digit 2305843009200586753 x4 [(2305843009211596801,d0,988218223083750938), (2305843009210023937,d1,384306923864180510), (2305843009208713217,d2,1785168497571647094), (2305843009202159617,d3,2305841543185083060)]
    let d5 := digit 2305843009196916737 x5 [(2305843009211596801,d0,1317624419610862740), (2305843009210023937,d1,553402146285399574), (2305843009208713217,d2,1639710388849073632), (2305843009202159617,d3,1383505365713498935), (2305843009200586753,d4,658811660049617486)]
    let d6 := digit 2305843009195868161 x6 [(2305843009211596801,d0,2305842862594317792), (2305843009210023937,d1,1024818952307552106), (2305843009208713217,d2,1223508355979582654), (2305843009202159617,d3,1152921138094058158), (2305843009200586753,d4,768613847726788157), (2305843009196916737,d5,2305840810172612626)]
    let v := (((((((0*2305843009195868161+d6)*2305843009196916737+d5)*2305843009200586753+d4)*2305843009202159617+d3)*2305843009208713217+d2)*2305843009210023937+d1)*2305843009211596801+d0)
    mass < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 → 
    v = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by
  intro mass V x0 x1 x2 x3 x4 x5 x6 digit d0 d1 d2 d3 d4 d5 d6 v hm
  have bound (p : ℕ) [NeZero p] (x : ZMod p) (l : List (ℕ × ℕ × ℕ)) :
      digit p x l < p := ZMod.val_lt _
  have castD (p : ℕ) [NeZero p] (x : ZMod p) (L : List (ℕ × ℕ × ℕ)) :
      (digit p x L : ZMod p) = L.foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < p then e.2.1 else e.2.1-p) : ZMod p)) * (e.2.2 : ZMod p)) x :=
    ZMod.natCast_zmod_val _
  clear_value digit
  have b0 : d0 < 2305843009211596801 := bound _ x0 []
  have b1 : d1 < 2305843009210023937 := bound _ x1 [(2305843009211596801,d0,2305841543194520238)]
  have b2 : d2 < 2305843009208713217 := bound _ x2 [(2305843009211596801,d0,2305842209563893018), (2305843009210023937,d1,922335444464880849)]
  have b3 : d3 < 2305843009202159617 := bound _ x3 [(2305843009211596801,d0,768614092064802590), (2305843009210023937,d1,922336910477763108), (2305843009208713217,d2,1567972894413747653)]
  have b4 : d4 < 2305843009200586753 := bound _ x4 [(2305843009211596801,d0,988218223083750938), (2305843009210023937,d1,384306923864180510), (2305843009208713217,d2,1785168497571647094), (2305843009202159617,d3,2305841543185083060)]
  have b5 : d5 < 2305843009196916737 := bound _ x5 [(2305843009211596801,d0,1317624419610862740), (2305843009210023937,d1,553402146285399574), (2305843009208713217,d2,1639710388849073632), (2305843009202159617,d3,1383505365713498935), (2305843009200586753,d4,658811660049617486)]
  have b6 : d6 < 2305843009195868161 := bound _ x6 [(2305843009211596801,d0,2305842862594317792), (2305843009210023937,d1,1024818952307552106), (2305843009208713217,d2,1223508355979582654), (2305843009202159617,d3,1152921138094058158), (2305843009200586753,d4,768613847726788157), (2305843009196916737,d5,2305840810172612626)]
  have eq0 : (d0 : ZMod 2305843009211596801) = ([] : List (ℕ × ℕ × ℕ)).foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < 2305843009211596801 then e.2.1 else e.2.1-2305843009211596801) : ZMod 2305843009211596801)) * (e.2.2 : ZMod 2305843009211596801)) x0 :=
    castD _ x0 []
  have eq1 : (d1 : ZMod 2305843009210023937) = ([(2305843009211596801,d0,2305841543194520238)] : List (ℕ × ℕ × ℕ)).foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < 2305843009210023937 then e.2.1 else e.2.1-2305843009210023937) : ZMod 2305843009210023937)) * (e.2.2 : ZMod 2305843009210023937)) x1 :=
    castD _ x1 [(2305843009211596801,d0,2305841543194520238)]
  have eq2 : (d2 : ZMod 2305843009208713217) = ([(2305843009211596801,d0,2305842209563893018), (2305843009210023937,d1,922335444464880849)] : List (ℕ × ℕ × ℕ)).foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < 2305843009208713217 then e.2.1 else e.2.1-2305843009208713217) : ZMod 2305843009208713217)) * (e.2.2 : ZMod 2305843009208713217)) x2 :=
    castD _ x2 [(2305843009211596801,d0,2305842209563893018), (2305843009210023937,d1,922335444464880849)]
  have eq3 : (d3 : ZMod 2305843009202159617) = ([(2305843009211596801,d0,768614092064802590), (2305843009210023937,d1,922336910477763108), (2305843009208713217,d2,1567972894413747653)] : List (ℕ × ℕ × ℕ)).foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < 2305843009202159617 then e.2.1 else e.2.1-2305843009202159617) : ZMod 2305843009202159617)) * (e.2.2 : ZMod 2305843009202159617)) x3 :=
    castD _ x3 [(2305843009211596801,d0,768614092064802590), (2305843009210023937,d1,922336910477763108), (2305843009208713217,d2,1567972894413747653)]
  have eq4 : (d4 : ZMod 2305843009200586753) = ([(2305843009211596801,d0,988218223083750938), (2305843009210023937,d1,384306923864180510), (2305843009208713217,d2,1785168497571647094), (2305843009202159617,d3,2305841543185083060)] : List (ℕ × ℕ × ℕ)).foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < 2305843009200586753 then e.2.1 else e.2.1-2305843009200586753) : ZMod 2305843009200586753)) * (e.2.2 : ZMod 2305843009200586753)) x4 :=
    castD _ x4 [(2305843009211596801,d0,988218223083750938), (2305843009210023937,d1,384306923864180510), (2305843009208713217,d2,1785168497571647094), (2305843009202159617,d3,2305841543185083060)]
  have eq5 : (d5 : ZMod 2305843009196916737) = ([(2305843009211596801,d0,1317624419610862740), (2305843009210023937,d1,553402146285399574), (2305843009208713217,d2,1639710388849073632), (2305843009202159617,d3,1383505365713498935), (2305843009200586753,d4,658811660049617486)] : List (ℕ × ℕ × ℕ)).foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < 2305843009196916737 then e.2.1 else e.2.1-2305843009196916737) : ZMod 2305843009196916737)) * (e.2.2 : ZMod 2305843009196916737)) x5 :=
    castD _ x5 [(2305843009211596801,d0,1317624419610862740), (2305843009210023937,d1,553402146285399574), (2305843009208713217,d2,1639710388849073632), (2305843009202159617,d3,1383505365713498935), (2305843009200586753,d4,658811660049617486)]
  have eq6 : (d6 : ZMod 2305843009195868161) = ([(2305843009211596801,d0,2305842862594317792), (2305843009210023937,d1,1024818952307552106), (2305843009208713217,d2,1223508355979582654), (2305843009202159617,d3,1152921138094058158), (2305843009200586753,d4,768613847726788157), (2305843009196916737,d5,2305840810172612626)] : List (ℕ × ℕ × ℕ)).foldl (fun y e =>
        (y - (Nat.cast (if e.2.1 < 2305843009195868161 then e.2.1 else e.2.1-2305843009195868161) : ZMod 2305843009195868161)) * (e.2.2 : ZMod 2305843009195868161)) x6 :=
    castD _ x6 [(2305843009211596801,d0,2305842862594317792), (2305843009210023937,d1,1024818952307552106), (2305843009208713217,d2,1223508355979582654), (2305843009202159617,d3,1152921138094058158), (2305843009200586753,d4,768613847726788157), (2305843009196916737,d5,2305840810172612626)]
  obtain ⟨hv,h0,h1,h2,h3,h4,h5,h6⟩ := trial_seven_garner_reconstruction x0 x1 x2 x3 x4 x5 x6
    d0 d1 d2 d3 d4 d5 d6 b0 eq0 b1 eq1 b2 eq2 b3 eq3 b4 eq4 b5 eq5 b6 eq6
  have check (p x y u s : ℕ) (hp : 0 < p) (hs : s*2^64 ≡ 1 [MOD p])
      (hx : (fun z : ℕ => z*z%p)^[17] x + 1 ≡ 0 [MOD p])
      (hy : x*y ≡ 1 [MOD p]) (hu : u*262144 ≡ 1 [MOD p])
      (h : (v : ZMod p) = V p x s u) :
      (v : ZMod p) = ((∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) : ℕ):ZMod p) := by
    obtain ⟨hroot,hlen⟩ := params186 p x u hx hu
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
  apply unique186 98264 m r v hr w a b hm hv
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
