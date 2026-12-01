-- Prove2me | solution 2 for collatz_residual_fifteen_mod_sixteen_after_variable_dyadic_relay
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-11-30T20:58:01.538572+00:00
-- url     : https://prove2.me/submissions/4658b3ab-80fc-44e5-ac98-83874b9bdb95
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic
import Theorems.hex_eb.hex_ff.Thm_collatz_residual_fifteen_mod_sixteen_after_three_constant_halving_runs

set_option autoImplicit false

private def inverseOdd (a x : ℕ) : ℕ :=
  if (2^a * x) % 3 = 1 then (2^a * x - 1) / 3 else 0

private theorem iterate_double (e x : ℕ) : collatzStep^[e] (2^e * x) = x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    have harg : 2^e * 2 * x = 2 * (2^e * x) := by ac_rfl
    rw [harg, collatzStep, if_pos ⟨2^e * x, by omega⟩]
    have hhalf : 2 * (2^e * x) / 2 = 2^e * x := by omega
    rw [hhalf, ih]

private theorem inverseOdd_zero (a : ℕ) : inverseOdd a 0 = 0 := by simp [inverseOdd]

private theorem inverseOdd_step {a x : ℕ} (ha : 0 < a) (hx : 0 < inverseOdd a x) :
    collatzStep^[a+1] (inverseOdd a x) = x := by
  have hmod : (2^a * x) % 3 = 1 := by
    by_contra hn
    simp [inverseOdd, hn] at hx
  have heq : 3 * inverseOdd a x + 1 = 2^a * x := by
    simp only [inverseOdd, if_pos hmod]
    omega
  have heven : Even (2^a * x) := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    rw [pow_succ]
    exact ⟨2^b*x, by
      have hr : 2^b * 2 * x = 2 * (2^b*x) := by ac_rfl
      omega⟩
  have hodd : ¬ Even (inverseOdd a x) := by
    rintro ⟨u, hu⟩
    obtain ⟨v,hv⟩ := heven
    omega
  rw [Function.iterate_succ_apply, collatzStep, if_neg hodd, heq, iterate_double]

private theorem inverseOdd_run {a : ℕ} (ha : 0 < a) (r x : ℕ)
    (hx : 0 < (inverseOdd a)^[r] x) :
    collatzStep^[r * (a+1)] ((inverseOdd a)^[r] x) = x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at hx ⊢
    have hprev : 0 < (inverseOdd a)^[r] x := by
      by_contra hn
      have hzero : (inverseOdd a)^[r] x = 0 := by omega
      simp [hzero, inverseOdd_zero] at hx
    rw [Nat.succ_mul, Function.iterate_add_apply, inverseOdd_step ha hx, ih hprev]

private theorem inverseOdd_piece {a : ℕ} (ha : 0 < a) (e r x : ℕ)
    (hx : 0 < (inverseOdd a)^[r] (2^e*x)) :
    collatzStep^[e + r*(a+1)] ((inverseOdd a)^[r] (2^e*x)) = x := by
  rw [Function.iterate_add_apply, inverseOdd_run ha r (2^e*x) hx, iterate_double]

private theorem inverseOdd_piece_pos (a : ℕ) (e r x : ℕ)
    (hx : 0 < (inverseOdd a)^[r] (2^e*x)) : 0 < x := by
  by_contra hn
  have hzero : x = 0 := by omega
  subst x
  simp at hx
  have hz : ∀ t : ℕ, (inverseOdd a)^[t] 0 = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, inverseOdd_zero]
  rw [hz r] at hx
  exact (Nat.lt_irrefl 0) hx

private theorem threePiecesMerger (n t a e i b f j c g l : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsmall :
      let y := collatzStep^[t] n
      let x := (inverseOdd a)^[i] (2^e*y)
      let z := (inverseOdd b)^[j] (2^f*x)
      let k := (inverseOdd c)^[l] (2^g*z)
      0 < k ∧ k < n) :
    ∃ k u v : ℕ, 0 < k ∧ k < n ∧ collatzStep^[u] n = collatzStep^[v] k := by
  let y := collatzStep^[t] n
  let x := (inverseOdd a)^[i] (2^e*y)
  let z := (inverseOdd b)^[j] (2^f*x)
  let k := (inverseOdd c)^[l] (2^g*z)
  change 0 < k ∧ k < n at hsmall
  obtain ⟨hk, hkn⟩ := hsmall
  have hz : 0 < z := inverseOdd_piece_pos c g l z hk
  have hx : 0 < x := inverseOdd_piece_pos b f j x hz
  have hzy : collatzStep^[f+j*(b+1)] z = x := inverseOdd_piece hb f j x hz
  have hxy : collatzStep^[e+i*(a+1)] x = y := inverseOdd_piece ha e i y hx
  have hkz : collatzStep^[g+l*(c+1)] k = z := inverseOdd_piece hc g l z hk
  refine ⟨k, t, (e+i*(a+1)) + ((f+j*(b+1)) + (g+l*(c+1))), hk, hkn, ?_⟩
  change y = _
  rw [Function.iterate_add_apply collatzStep (e+i*(a+1)) ((f+j*(b+1))+(g+l*(c+1))) k,
    Function.iterate_add_apply collatzStep (f+j*(b+1)) (g+l*(c+1)) k, hkz, hzy, hxy]

theorem solution (n : ℕ)
    (hlarge : 2310000 ≤ n) (hclass : n % 16 = 15)
    (hmod9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7)
    (hpreimage : ∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n))
    (h81 : n % 81 ≠ 10)
    (h2304 : n % 2304 ≠ 1743 ∧ n % 2304 ≠ 1599)
    (h4608 : n % 4608 ≠ 2847 ∧ n % 4608 ≠ 735 ∧ n % 4608 ≠ 991 ∧
      n % 4608 ≠ 2527 ∧ n % 4608 ≠ 3039 ∧ n % 4608 ≠ 4575)
    (h2187 : n % 2187 ∉ [205, 325, 919, 991, 1000, 1090, 1171, 2170])
    (h19683 : n % 19683 ∉ ([154, 433, 1384, 1663, 2134, 2548, 3268, 3364,
      3970, 4249, 4498, 4816, 5671, 5815, 6382, 6517,
      6805, 7516, 8227, 8650, 9352, 11053, 11197, 12187,
      12898, 13312, 14032, 15013, 15580, 17146, 17281, 18376] : List ℕ))
    (hfirst : let L := (n+1).factorization 2
      let q := (n+1)/2^L
      let P := 3^L*q
      ¬ (P % 4 = 1 ∨
      P % 256 ∈ ([43] : List ℕ) ∨
      P % 512 ∈ ([199, 363] : List ℕ) ∨
      P % 1024 ∈ ([235, 395, 583] : List ℕ) ∨
      P % 2048 ∈ ([263, 795, 839, 1163, 1175, 1515] : List ℕ) ∨
      P % 4096 ∈ ([523, 631, 775, 1003, 1675, 1687, 1895, 2331, 2351, 2375] : List ℕ) ∨
      P % 8192 ∈ ([1051, 1263, 1547, 3079, 3355, 3375, 3399, 3787, 3847, 3991, 4699, 4747, 4759, 5207, 6123, 7015, 7799] : List ℕ) ∨
      (P % 4 = 3 ∧ ∃ s : ℕ, 2 ≤ s ∧ 2^s ∣ 3*P-1 ∧ 3*3^L+2^s ≤ 2^(L+s))))
    (hsecond : let L := (n+1).factorization 2
      let q := (n+1)/2^L
      let X := (3^L*q-1)/2
      let H := (X+1).factorization 2
      let Q := (X+1)/2^H
      let W := 3^H*Q
      ¬ ((L ≤ 4 ∧ 3 ≤ H ∧
        (W % 256 ∈ ([43] : List ℕ) ∨
        W % 512 ∈ ([199, 363] : List ℕ) ∨
        W % 1024 ∈ ([235, 395, 583] : List ℕ) ∨
        W % 2048 ∈ ([263, 795, 839, 1163, 1175, 1515] : List ℕ) ∨
        W % 4096 ∈ ([523, 631, 775, 1003, 1675, 1687, 1895, 2331, 2351, 2375] : List ℕ) ∨
        W % 8192 ∈ ([1051, 1263, 1547, 3079, 3355, 3375, 3399, 3787, 3847, 3991, 4699, 4747, 4759, 5207, 6123, 7015, 7799] : List ℕ))) ∨
      (L ≤ 7 ∧ 5 ≤ H ∧
        (W % 16384 ∈ ([303, 2731, 6371] : List ℕ) ∨
        W % 32768 ∈ ([12715, 18659, 20783, 23211] : List ℕ) ∨
        W % 65536 ∈ ([1131, 8419, 15019, 25259, 26851, 30339, 37291, 39215, 45359, 47275, 60263] : List ℕ))) ∨
      (L ≤ 12 ∧ 7 ≤ H ∧
        (W % 262144 ∈ ([4551, 43691, 198427, 208743] : List ℕ))) ∨
      (∃ s : ℕ, 2^s ∣ W-1 ∧ W ≤ 2^s*(n))))
    (hexit : let L := (n+1).factorization 2
      let q := (n+1)/2^L
      let X := (3^L*q-1)/2
      let H := (X+1).factorization 2
      let Q := (X+1)/2^H
      let W := 3^H*Q
      ¬ (∃ s r : ℕ, 1 ≤ s ∧ r ≤ H ∧ 2^s ∣ W-1 ∧
        2^(s-1)%3^r=1 ∧ 2^r*(W+2^(s-1)-1) ≤ 3^r*2^(s-1)*n))
    (hmacro : ¬ (let runEnd : ℕ → ℕ := fun x =>
        let r := (x+1).factorization 2
        3^r*((x+1)/2^r)-1
      let jump : ℕ → ℕ := fun x =>
        let w := runEnd x
        w/2^(w.factorization 2)
      ∃ j s e : ℕ,
        let w := runEnd (jump^[j] n)
        let y := w/2^s
        let z := 2^e*y+1
        let r := z.factorization 3
        2^s ∣ w ∧ (y < n ∨ 2^r*(z/3^r)-1 < n)))
    (hordinary : ¬ (∃ t e : ℕ,
      let y := collatzStep^[t] n
      let z := 2^e*y+1
      let r := z.factorization 3
      2^r*(z/3^r)-1<n))
    (htwo : ¬ (∃ t e h d : ℕ,
      let y := collatzStep^[t] n
      let z := 2^e*y+1
      let x := 2^h*(z/3^h)-1
      let w := 2^d*x+1
      let r := w.factorization 3
      3^h ∣ z ∧ 2^r*(w/3^r)-1<n))
    (hsix : ¬ (∃ a : ℕ × ℕ, a ∈
      ([(69984, 14335),
       (629856, 146527),
       (5668704, 3995647),
       (51018336, 37378015),
       (153055008, 109181599),
       (1377495072, 840444415),
       (12397455648, 3901544575),
       (37192366944, 6197369695),
       (334731302496, 208689145279),
       (3012581722464, 2737770097471),
       (27113235502176, 1064113584991),
       (81339706506528, 74370268831615),
       (732057358558752, 472031056196863),
       (6588516227028768, 2749542838379647),
       (19765548681086304, 6653848750692991),
       (177889938129776736, 169170582350735935),
       (1601009443167990624, 307529423118340063)] : List (ℕ × ℕ)) ∧ n%a.1=a.2))
    (hsearch : ¬ ((n%9=7 ∧
      let next : ℕ → ℕ := fun v =>
        if 0<v ∧ v<6*n+2 then
          if v<n then v
          else if v%3=2 then (2*v-1)/3
          else if v%3=1 ∧ 2*v<6*n+2 then (4*v-1)/3
          else 0
        else 0
      let u := next^[6*n+1] ((32*n+1)/9)
      0<u ∧ u<n) ∨ n%2187=444 ∨ n%6561=4408 ∨ n%19683=3229))
    (hrelay : ¬ (∃ s r : ℕ, 0<s ∧ 0<r ∧ 2^r*(16*4^s)≤3^(r+2) ∧
      3^(r+3) ∣ 16*4^s*(3*n+1)-10)) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by
  by_cases hthree : (∃ t a e i b f j c g l : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < i ∧ 0 < j ∧ 0 < l ∧
      let R : ℕ → ℕ → ℕ := fun d x =>
        if (2^d*x) % 3 = 1 then (2^d*x-1)/3 else 0
      let y := collatzStep^[t] n
      let x := (R a)^[i] (2^e*y)
      let z := (R b)^[j] (2^f*x)
      let k := (R c)^[l] (2^g*z)
      0 < k ∧ k < n)
  · obtain ⟨t, a, e, i, b, f, j, c, g, l, ha, hb, hc, _, _, _, hsmall⟩ := hthree
    exact threePiecesMerger n t a e i b f j c g l ha hb hc hsmall
  · exact collatz_residual_fifteen_mod_sixteen_after_three_constant_halving_runs n hlarge hclass hmod9 hpreimage
      h81 h2304 h4608 h2187 h19683 hfirst hsecond hexit hmacro hordinary htwo hsix hsearch hrelay hthree
