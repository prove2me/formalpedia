-- Prove2me | solution 1 for collatz_mod6561_no_uniform_smaller_target_meeting
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:17:16.487624+00:00
-- url     : https://prove2.me/submissions/e0175603-21eb-44c7-a08c-e6e1f480c04a

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Theorems.hex_12.hex_49.Thm_collatz_mixed_dyadic_ternary_progressions_reach_target
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

private theorem stepEven (n : ℕ) (h : n % 2 = 0) : collatzStep n = n / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr h)]

private theorem stepOdd (n : ℕ) (h : n % 2 = 1) : collatzStep n = 3*n+1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff, h]; decide)]

private def runShortcut (x : ℕ) : ℕ :=
  if x%2=0 then x/2 else (3*x+1)/2

private theorem ordinary_iterate_shortcut_cases (t x : ℕ) :
    ∃ d : ℕ, d≤t ∧ (collatzStep^[t] x=runShortcut^[d] x ∨
      ((runShortcut^[d] x)%2=1 ∧
        collatzStep^[t] x=collatzStep (runShortcut^[d] x))) := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,Or.inl rfl⟩
  | succ t ih =>
    rcases ih with ⟨d,hdt,hd | ⟨ho,hd⟩⟩
    · by_cases he : (runShortcut^[d] x)%2=0
      · refine ⟨d+1,by omega,Or.inl ?_⟩
        rw [Function.iterate_succ_apply',hd,stepEven _ he,Function.iterate_succ_apply',
          runShortcut,if_pos he]
      · exact ⟨d,by omega,Or.inr ⟨by omega,by rw [Function.iterate_succ_apply',hd]⟩⟩
    · have he : (collatzStep (runShortcut^[d] x))%2=0 := by
        rw [stepOdd _ ho]
        omega
      refine ⟨d+1,by omega,Or.inl ?_⟩
      rw [Function.iterate_succ_apply',hd,stepEven _ he,stepOdd _ ho,
        Function.iterate_succ_apply',runShortcut,if_neg (by omega)]

private theorem shortcut_preimage_cases {a b : ℕ} (h : runShortcut a=b) :
    a=2*b ∨ (b%3=2 ∧ 3*a+1=2*b) := by
  by_cases he : a%2=0
  · rw [runShortcut,if_pos he] at h
    exact Or.inl (by omega)
  · rw [runShortcut,if_neg he] at h
    have hmul : 3*a+1=2*b := by omega
    exact Or.inr ⟨by omega,hmul⟩

private def collatzShortcutAffinePair : ℕ → ℕ → ℕ × ℕ
  | 0, x => (1,x)
  | t+1, x =>
    let p := collatzShortcutAffinePair t (runShortcut x)
    (if x%2=0 then p.1 else 3*p.1,p.2)

private abbrev shortcutMultiplier (t x : ℕ) : ℕ := (collatzShortcutAffinePair t x).1

private theorem shortcutMultiplier_pos (t x : ℕ) : 0<shortcutMultiplier t x := by
  induction t generalizing x with
  | zero => simp [shortcutMultiplier,collatzShortcutAffinePair]
  | succ t ih =>
    simp only [shortcutMultiplier,collatzShortcutAffinePair]
    split
    · exact ih _
    · exact Nat.mul_pos (by decide) (ih _)

private def shortcutOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => (if x%2=0 then 0 else 1)+shortcutOddCount t (runShortcut x)

private theorem shortcutMultiplier_eq_pow_three (t x : ℕ) :
    shortcutMultiplier t x=3^shortcutOddCount t x := by
  induction t generalizing x with
  | zero => simp [shortcutMultiplier,collatzShortcutAffinePair,shortcutOddCount]
  | succ t ih =>
    have he := ih (runShortcut x)
    simp only [shortcutMultiplier,collatzShortcutAffinePair,shortcutOddCount]
    change (if x%2=0 then shortcutMultiplier t (runShortcut x)
      else 3*shortcutMultiplier t (runShortcut x)) =
      3^((if x%2=0 then 0 else 1)+shortcutOddCount t (runShortcut x))
    rw [he]
    by_cases h : x%2=0 <;> simp [h,pow_add]

private def shortcutNumeratorOffset : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => 2*shortcutNumeratorOffset t (runShortcut x) +
      if x%2=0 then 0 else shortcutMultiplier t (runShortcut x)

private theorem shortcut_numerator_identity (t x : ℕ) :
    2^t*runShortcut^[t] x=shortcutMultiplier t x*x+shortcutNumeratorOffset t x := by
  induction t generalizing x with
  | zero => simp [shortcutMultiplier,collatzShortcutAffinePair,shortcutNumeratorOffset]
  | succ t ih =>
    let y := runShortcut x
    let A := shortcutMultiplier t y
    let B := shortcutNumeratorOffset t y
    have he : 2^t*runShortcut^[t] y=A*y+B := ih y
    rw [Function.iterate_succ_apply,pow_succ]
    change (2^t*2)*runShortcut^[t] y=(if x%2=0 then A else 3*A)*x+
      (2*B+(if x%2=0 then 0 else A))
    have hc : (2^t*2)*runShortcut^[t] y=2*(A*y+B) := by
      rw [←he]
      ring
    rw [hc]
    by_cases hx : x%2=0
    · have hy : x=2*y := by dsimp [y]; rw [runShortcut,if_pos hx]; omega
      rw [if_pos hx,if_pos hx,hy]
      ring
    · have hy : 2*y=3*x+1 := by dsimp [y]; rw [runShortcut,if_neg hx]; omega
      rw [if_neg hx,if_neg hx]
      calc
        _ = A*(2*y)+2*B := by ring
        _ = _ := by rw [hy]; ring

private theorem shortcut_numerator_offset_bound (t x : ℕ) :
    shortcutMultiplier t x≤3^t ∧
      shortcutNumeratorOffset t x+2^t≤3^t ∧
      (shortcutMultiplier t x≠3^t → shortcutNumeratorOffset t x+2^t<3^t) ∧
      (shortcutMultiplier t x=3^t → shortcutNumeratorOffset t x+2^t=3^t) := by
  induction t generalizing x with
  | zero => simp [shortcutMultiplier,collatzShortcutAffinePair,shortcutNumeratorOffset]
  | succ t ih =>
    let y := runShortcut x
    let A := shortcutMultiplier t y
    let B := shortcutNumeratorOffset t y
    have h : A≤3^t ∧ B+2^t≤3^t ∧ (A≠3^t → B+2^t<3^t) ∧
        (A=3^t → B+2^t=3^t) := ih y
    change (if x%2=0 then A else 3*A)≤3^(t+1) ∧
      (2*B+(if x%2=0 then 0 else A))+2^(t+1)≤3^(t+1) ∧
      ((if x%2=0 then A else 3*A)≠3^(t+1) →
        (2*B+(if x%2=0 then 0 else A))+2^(t+1)<3^(t+1)) ∧
      ((if x%2=0 then A else 3*A)=3^(t+1) →
        (2*B+(if x%2=0 then 0 else A))+2^(t+1)=3^(t+1))
    have hp : 0<(3:ℕ)^t := Nat.pow_pos (by decide)
    rw [pow_succ (3:ℕ) t,pow_succ (2:ℕ) t]
    by_cases hx : x%2=0
    · simp only [if_pos hx,add_zero]
      exact ⟨by omega,by omega,fun _ => by omega,fun _ => by omega⟩
    · simp only [if_neg hx]
      refine ⟨by omega,by omega,?_,?_⟩
      · intro hne
        have hA : A≠3^t := by omega
        have := h.2.2.1 hA
        omega
      · intro he
        have hA : A=3^t := by omega
        have := h.2.2.2 hA
        omega

private theorem shortcut_all_odd_run (t q : ℕ) (hq : 0<q) :
    runShortcut^[t] (2^t*q-1)=3^t*q-1 := by
  induction t generalizing q with
  | zero => simp
  | succ t ih =>
    have htwo : 2^(t+1)*q=2*(2^t*q) := by rw [pow_succ]; ring
    have hp : 0<2^t*q := Nat.mul_pos (Nat.two_pow_pos t) hq
    have hf : 2^t*(3*q)=3*(2^t*q) := by ring
    have hstep : runShortcut (2^(t+1)*q-1)=2^t*(3*q)-1 := by
      rw [htwo,hf,runShortcut,if_neg (by omega)]
      omega
    rw [Function.iterate_succ_apply,hstep,ih (3*q) (by omega),pow_succ]
    congr 1
    ring

private theorem shortcut_odd_prefix_value (n t : ℕ) (hd : 2^t ∣ n+1) :
    2^t*(runShortcut^[t] n+1)=3^t*(n+1) := by
  obtain ⟨q,hq⟩ := hd
  have hpos : 0<q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hq
    omega
  have hn : n=2^t*q-1 := by omega
  have he : runShortcut^[t] n=3^t*q-1 := by
    rw [hn,shortcut_all_odd_run t q hpos]
  have hp : 0<3^t*q := Nat.mul_pos (Nat.pow_pos (by decide)) hpos
  rw [he,Nat.sub_add_cancel hp,hq]
  ring

private theorem shortcut_odd_count_add (a b k : ℕ) :
    shortcutOddCount (a+b) k=shortcutOddCount a k+shortcutOddCount b (runShortcut^[a] k) := by
  induction a generalizing k with
  | zero => simp [shortcutOddCount]
  | succ a ih =>
    rw [Nat.succ_add,shortcutOddCount,ih,Function.iterate_succ_apply,shortcutOddCount,
      Nat.add_assoc]

private theorem shortcut_odd_count_le (t k : ℕ) : shortcutOddCount t k≤t := by
  induction t generalizing k with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    have hi := ih (runShortcut k)
    rw [shortcutOddCount]
    split <;> omega

private theorem shortcut_multiplier_succ_last (l x : ℕ) :
    shortcutMultiplier (l+1) x = shortcutMultiplier l x *
      (if runShortcut^[l] x % 2 = 0 then 1 else 3) := by
  rw [shortcutMultiplier_eq_pow_three, shortcutMultiplier_eq_pow_three, shortcut_odd_count_add,
    pow_add]
  simp only [shortcutOddCount, add_zero]
  split <;> simp

private theorem shortcut_cycle_one_height (l : ℕ) : runShortcut^[l] 1 ≤ 2 := by
  have hcycle (t : ℕ) : runShortcut^[t] 1 = 1 ∨ runShortcut^[t] 1 = 2 := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h]
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)
  rcases hcycle l with h | h <;> omega

private theorem normalized_ordinary_iterate (t x : ℕ) :
    ∃ a≤t+1, runShortcut (collatzStep^[t] x)=runShortcut^[a] x := by
  rcases ordinary_iterate_shortcut_cases t x with ⟨d,hdt,hd | ⟨ho,hd⟩⟩
  · exact ⟨d+1,by omega,by rw [hd,Function.iterate_succ_apply']⟩
  · have he : (collatzStep (runShortcut^[d] x))%2=0 := by rw [stepOdd _ ho]; omega
    refine ⟨d+1,by omega,?_⟩
    rw [hd,Function.iterate_succ_apply',runShortcut,if_pos he,stepOdd _ ho,
      runShortcut,if_neg (by omega)]

private theorem shortcut_reverse_shadow_split (l k c u R : ℕ)
    (hc : 0 < c) (hdiv : 3 ^ (shortcutOddCount l k + R) ∣ u)
    (h : runShortcut^[l] k = c + u) :
    ∃ d w : ℕ, 0 < d ∧ k = d + w ∧ runShortcut^[l] d = c ∧
      2 ^ l * u = shortcutMultiplier l d * w ∧
      3^R ∣ w := by
  induction l generalizing c u with
  | zero =>
    refine ⟨c,u,hc,?_,?_,?_,by simpa [shortcutOddCount] using hdiv⟩
    · simpa using h
    · simp
    · simp [shortcutMultiplier, collatzShortcutAffinePair]
  | succ l ih =>
    let y := runShortcut^[l] k
    have hy : runShortcut y = c+u := by
      simpa only [Function.iterate_succ_apply'] using h
    have hcount : shortcutOddCount (l+1) k = shortcutOddCount l k +
        (if y%2=0 then 0 else 1) := by
      rw [shortcut_odd_count_add, shortcutOddCount, shortcutOddCount, add_zero]
    rw [hcount] at hdiv
    rcases shortcut_preimage_cases hy with he | ⟨_,ho⟩
    · rw [if_pos (by omega : y%2=0),add_zero] at hdiv
      have hnext : runShortcut^[l] k=2*c+2*u := by
        change y=2*c+2*u
        omega
      obtain ⟨d,w,hd,hkw,hwalk,hweight,hscale⟩ :=
        ih (2*c) (2*u) (by omega) (dvd_mul_of_dvd_right hdiv 2) hnext
      have hwalk' : runShortcut^[l+1] d = c := by
        rw [Function.iterate_succ_apply', hwalk, runShortcut, if_pos (by omega)]
        omega
      have hweight' : 2^(l+1)*u = shortcutMultiplier (l+1) d*w := by
        rw [shortcut_multiplier_succ_last, hwalk, if_pos (by omega), mul_one,
          ←hweight, pow_succ, mul_assoc]
      exact ⟨d,w,hd,hkw,hwalk',hweight',hscale⟩
    · rw [if_neg (by omega : y%2≠0), show shortcutOddCount l k + 1 + R = (shortcutOddCount l k + R) + 1 by omega, pow_succ] at hdiv
      obtain ⟨v,hv⟩ := hdiv
      let p := 3 ^ (shortcutOddCount l k + R)
      have hu : u = 3*(p*v) := by rw [hv]; dsimp [p]; ring
      let c' := (2*c-1)/3
      let u' := 2*(p*v)
      have hc' : 3*c'+1 = 2*c := by dsimp [c']; omega
      have hc'pos : 0<c' := by omega
      have hnext : runShortcut^[l] k=c'+u' := by
        change y=c'+u'
        dsimp [u']
        omega
      have hdiv' : p ∣ u' := ⟨2*v,by dsimp [u']; ring⟩
      obtain ⟨d,w,hd,hkw,hwalk,hweight,hscale⟩ :=
        ih c' u' hc'pos hdiv' hnext
      have hwalk' : runShortcut^[l+1] d = c := by
        rw [Function.iterate_succ_apply', hwalk, runShortcut, if_neg (by omega)]
        omega
      have hweight' : 2^(l+1)*u = shortcutMultiplier (l+1) d*w := by
        rw [shortcut_multiplier_succ_last, hwalk, if_neg (by omega), hu, pow_succ]
        calc
          _ = 3*(2^l*u') := by dsimp [u']; ring
          _ = _ := by rw [hweight]; ring
      exact ⟨d,w,hd,hkw,hwalk',hweight',hscale⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem shadow_interval_missed (l e : ℕ) (hl : 0<l)
    (hlo : 3^e * 182 ≤ runShortcut^[l] 182) :
    3^e * 183 ≤ runShortcut^[l] 182 := by
  by_cases hf : l ≤ 60
  · have hmax : ∀ j : Fin 60, runShortcut^[j.val+1] 182 ≤ 4616 := by decide
    have hj : l-1+1=l := by omega
    have hpos := hmax ⟨l-1, by omega⟩
    change runShortcut^[l-1+1] 182 ≤ 4616 at hpos
    rw [hj] at hpos
    have he : e < 3 := by
      by_contra! hh
      have hm : (27:ℕ) ≤ 3^e := by
        simpa using (Nat.pow_le_pow_right (by decide : 0<3) hh)
      have hs := Nat.mul_le_mul_right 182 hm
      omega
    have htable : ∀ j : Fin 60, ∀ m : Fin 3,
        runShortcut^[j.val+1] 182 < 3^m.val*182 ∨
          3^m.val*183 ≤ runShortcut^[j.val+1] 182 := by decide
    have hrow := htable ⟨l-1,by omega⟩ ⟨e,he⟩
    change runShortcut^[l-1+1] 182 < 3^e*182 ∨
      3^e*183 ≤ runShortcut^[l-1+1] 182 at hrow
    rw [hj] at hrow
    omega
  · have hl' : l-60+60=l := by omega
    have hhit : runShortcut^[60] 182=1 := by decide
    have hh : runShortcut^[l] 182≤2 := by
      rw [←hl',Function.iterate_add_apply,hhit]
      exact shortcut_cycle_one_height _
    have hd : 0 < (3:ℕ)^e := Nat.pow_pos (by decide)
    omega

private theorem shadow_no_shorter_prefix (n a b k : ℕ)
    (hprefix : 2^a ∣ n+1)
    (hmeet : runShortcut^[a] n = runShortcut^[b] k) (hk : k<n) : a < b := by
  by_contra! hab
  have hab' : a-b+b=a := by omega
  have hna := shortcut_odd_prefix_value n a hprefix
  have hb := shortcut_numerator_offset_bound b k
  have hka := shortcut_numerator_identity b k
  have hku : 2^b * (runShortcut^[b] k+1) ≤ 3^b*(k+1) := by nlinarith
  have hpow : (2:ℕ)^(a-b) ≤ 3^(a-b) := Nat.pow_le_pow_left (by decide) _
  have hstrict : 3^a*(k+1) < 3^a*(n+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  have hcross : 2^(a-b) * (2^b * (runShortcut^[b] k+1)) ≤
      3^(a-b) * (3^b*(k+1)) := Nat.mul_le_mul hpow hku
  rw [←mul_assoc,←pow_add,hab',←mul_assoc,←pow_add,hab',←hmeet,hna] at hcross
  omega

private theorem shadow_excludes_target_meeting (n J B a b k : ℕ)
    (hn : 182 < n) (h2 : 2^J ∣ n+1) (h3 : 3^B ∣ n-182)
    (ha : a≤J) (hb : b+8≤B) (hkn : k<n) (hclass : k%6561=0 ∨ 182≤k%6561) :
    runShortcut^[a] n ≠ runShortcut^[b] k := by
  intro hmeet
  have hprefix := (pow_dvd_pow 2 ha).trans h2
  have hab := shadow_no_shorter_prefix n a b k hprefix hmeet hkn
  let l := b-a
  let v := runShortcut^[l] k
  let u := n-182
  let e := a-shortcutOddCount a v
  let D := 3^e
  let A := shortcutMultiplier a v
  have hne : n=182+u := by dsimp [u]; omega
  have hl : 0<l := by dsimp [l]; omega
  have hla : a+l=b := by dsimp [l]; omega
  have hvl : runShortcut^[a] n=runShortcut^[a] v := by
    rw [←Function.iterate_add_apply, hla]
    exact hmeet
  have hD : 0<D := Nat.pow_pos (by decide)
  have hA : 0<A := shortcutMultiplier_pos a v
  have hDA : 3^a = A*D := by
    dsimp [A,D,e]
    rw [shortcutMultiplier_eq_pow_three,←pow_add]
    congr 1
    have hcount := shortcut_odd_count_le a v
    omega
  have hpref := shortcut_odd_prefix_value n a hprefix
  rw [hvl, hDA, hne] at hpref
  have hi := shortcut_numerator_identity a v
  have hbound := (shortcut_numerator_offset_bound a v).2.1
  rw [hDA] at hbound
  change 2^a*runShortcut^[a] v = A*v+shortcutNumeratorOffset a v at hi
  have hx : A*v+(shortcutNumeratorOffset a v+2^a) = A*(D*(182+u+1)) := by
    calc
      _ = 2^a*(runShortcut^[a] v+1) := by rw [mul_add,mul_one,hi]; ring
      _ = _ := by rw [hpref]; ring
  have hlo : D*(182+u)≤v := by
    apply Nat.le_of_mul_le_mul_left (c:=A) _ hA
    nlinarith [Nat.mul_add D (182+u) 1, Nat.mul_add A (D*(182+u)) D]
  have hhi : v<D*(183+u) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    have hpos : 0<shortcutNumeratorOffset a v+2^a := by
      have := Nat.two_pow_pos a
      omega
    have hre : 182+u+1=183+u := by omega
    rw [hre] at hx
    omega
  let c := v-D*u
  have hv : v = c+D*u := by
    rw [Nat.mul_add] at hlo
    dsimp [c]
    omega
  have hclo : D*182≤c := by rw [Nat.mul_add, hv] at hlo; omega
  have hchi : c<D*183 := by rw [Nat.mul_add, hv] at hhi; omega
  have hc : 0<c := (Nat.mul_pos hD (by decide)).trans_le hclo
  have hdiv : 3^(shortcutOddCount l k+8) ∣ D*u := by
    have hcount : shortcutOddCount l k≤l := shortcut_odd_count_le l k
    have hlb : l≤b := by dsimp [l]; omega
    have hbudget : shortcutOddCount l k+8≤B := by omega
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 3 hbudget).trans h3) _
  obtain ⟨d,w,hd,hkw,hwalk,hweight,hmodw⟩ :=
    shortcut_reverse_shadow_split l k c (D*u) 8 hc hdiv hv

  let M := shortcutMultiplier l d
  have hM : 0<M := shortcutMultiplier_pos l d
  have hraw := shortcut_numerator_identity l d
  rw [hwalk] at hraw
  change 2^l*c = M*d+shortcutNumeratorOffset l d at hraw
  have hmul : M*d ≤ 2^l*c := by omega
  have hweight' : 2^l*(D*u)=M*w := hweight
  have hscale : d*(D*u) ≤ c*w := by
    apply Nat.le_of_mul_le_mul_left (c:=M) _ hM
    calc
      M*(d*(D*u)) = (M*d)*(D*u) := by ring
      _ ≤ (2^l*c)*(D*u) := Nat.mul_le_mul_right _ hmul
      _ = c*(2^l*(D*u)) := by ring
      _ = M*(c*w) := by rw [hweight']; ring
  have hu : 0<u := by dsimp [u]; omega
  have hw : 0<w := by
    by_contra! hw
    rw [Nat.eq_zero_of_le_zero hw, mul_zero] at hweight'
    exact (Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos l) (Nat.mul_pos hD hu))) hweight'
  have hratio : d*u < 183*w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    calc
      D*(d*u) = d*(D*u) := by ring
      _ ≤ c*w := hscale
      _ < (D*183)*w := Nat.mul_lt_mul_of_pos_right hchi hw
      _ = D*(183*w) := by ring
  have hsmall : d≤182 := by
    by_contra! hh
    have hwu : w<u := by omega
    have hdu : 183*u≤d*u := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmodw' : w%6561=0 := Nat.mod_eq_zero_of_dvd hmodw
  have hmodd : k%6561=d := by
    rw [hkw, Nat.add_mod, hmodw', add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hd' : d=182 := by rw [hmodd] at hclass; omega
  rw [hd'] at hwalk
  exact (not_le_of_gt hchi) (hwalk ▸ shadow_interval_missed l e hl (hwalk.symm ▸ hclo))

private theorem ordinary_excludes_target_meeting (n J B i t k : ℕ)
    (hn : 182<n) (h2 : 2^J ∣ n+1) (h3 : 3^B ∣ n-182)
    (hi : i+1≤J) (ht : t+9≤B) (hkn : k<n) (hclass : k%6561=0 ∨ 182≤k%6561) :
    collatzStep^[i] n ≠ collatzStep^[t] k := by
  intro he
  obtain ⟨a, ha, hA⟩ := normalized_ordinary_iterate i n
  obtain ⟨b, hb, hB⟩ := normalized_ordinary_iterate t k
  exact shadow_excludes_target_meeting n J B a b k hn h2 h3 (ha.trans hi)
    (by omega) hkn hclass (hA.symm.trans ((congrArg runShortcut he).trans hB))

theorem solution (I T N : ℕ) :
    ∃ n : ℕ, N≤n ∧ 182<n ∧ n%6561=182 ∧
      2^(I+1) ∣ n+1 ∧ 3^(T+9) ∣ n-182 ∧
      (∀ k i t : ℕ, k<n → i≤I → t≤T →
        (k%6561=0 ∨ 182≤k%6561) →
        collatzStep^[i] n ≠ collatzStep^[t] k) ∧
      ∃ t : ℕ, collatzStep^[t] n=1 := by
  let J := I+1
  let B := T+9
  let m := 2^J
  let p := 3^B
  have hm : 0<m := Nat.two_pow_pos _
  have hcop : m.Coprime p :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨seed,hs2,hs3⟩ := Nat.chineseRemainder hcop (m-1) 182
  obtain ⟨n,_,hn,hmod,hreach⟩ :=
    collatz_mixed_dyadic_ternary_progressions_reach_target J B seed (max N 183)
      1 (by decide) (by decide)
  have hn' : 182<n := (show 183≤max N 183 from le_max_right _ _).trans hn
  have hmod2 : n ≡ m-1 [MOD m] := (hmod.of_dvd (dvd_mul_right _ _)).trans hs2
  have hmod3 : n ≡ 182 [MOD p] := (hmod.of_dvd (dvd_mul_left _ _)).trans hs3
  have h2 : 2^J ∣ n+1 := by
    have hh := hmod2.add_right 1
    rw [Nat.sub_add_cancel hm] at hh
    exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have h3 : 3^B ∣ n-182 :=
    (Nat.modEq_iff_dvd' (by omega : 182≤n)).mp hmod3.symm
  have hsmall : n%6561=182 := by
    have hmod' := hmod3.of_dvd (pow_dvd_pow 3 (show 8≤B by dsimp [B]; omega))
    simpa [Nat.ModEq] using hmod'
  refine ⟨n,(le_max_left _ _).trans hn,hn',hsmall,h2,h3,?_,hreach⟩
  intro k i t hk hi ht htarg
  exact ordinary_excludes_target_meeting n J B i t k hn' h2 h3
    (by dsimp [J]; omega) (by dsimp [B]; omega) hk htarg

#print axioms solution
