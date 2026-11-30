-- Prove2me | solution 1 for GRH.square_root_error_for_balanced_moebius_progression_sums
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:47:50.467802+00:00
-- url     : https://prove2.me/submissions/fc9c14c4-65fa-4b67-a9ca-41c1c9f2b5b3

import Definitions.hex_4e.hex_4b.Def_GRH_BalancedMoebius
import Theorems.hex_5d.hex_e1.Thm_GRH_balanced_moebius_factorization_with_two_independent_cutoffs
import Theorems.hex_99.hex_bd.Thm_GRH_centered_moebius_mertens_remainder
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.BalancedMoebius GRH.OneSidedMoebius GRH.FactorialMoebius
open scoped Classical

private noncomputable def countR (q v M : ℕ) := ((Ioc 0 M).filter (fun r => r ≡ v [MOD q])).card

private theorem countedPeriod {q : ℕ} (hq : 0<q) (v t : ℕ) : countR q v (q*t)=t := by
  have hq' : (0:ℚ)<q := by exact_mod_cast hq
  have h := Nat.Ioc_filter_modEq_card 0 (q*t) hq v
  have id : (((q*t:ℕ):ℚ)-v)/q=((0:ℚ)-v)/q+t := by
    push_cast
    field_simp
    ring
  rw [id,Int.floor_add_natCast] at h
  have eq : ((countR q v (q*t):ℕ):ℤ)=t := by
    simpa [countR,add_sub_cancel_left] using h
  exact_mod_cast eq

private theorem countMono (q v A B : ℕ) (le : A ≤ B) : countR q v A ≤ countR q v B :=
  card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right le))

private noncomputable def pairMain (q N d e : ℕ) : ℝ :=
  if IsUnit (d:ZMod q) ∧ IsUnit (e:ZMod q) then (N:ℝ)/((d:ℝ)*e*q) else 0

private theorem nonunitCount (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (N d e : ℕ) (h : ¬(IsUnit (d:ZMod q) ∧ IsUnit (e:ZMod q))) :
    GRH.moebiusProgressionCount q a N d e = 0 := by
  unfold GRH.moebiusProgressionCount
  have empty : ((Ioc 0 (N/(d*e))).filter (fun r => ((d*e*r:ℕ):ZMod q)=a))=∅ := by
    apply filter_eq_empty_iff.mpr
    intro r _ hr
    have hu : IsUnit (((d:ZMod q)*e)*r) := by simpa only [←Nat.cast_mul,hr] using ha
    exact h (IsUnit.mul_iff.mp (isUnit_of_mul_isUnit_left hu))
  rw [empty]
  norm_num

private theorem countError (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (N d e : ℕ) (hd : 0<d) (he : 0<e) :
    |GRH.moebiusProgressionCount q a N d e - pairMain q N d e| ≤ 1 := by
  by_cases hu : IsUnit (d:ZMod q) ∧ IsUnit (e:ZMod q)
  · let u := (hu.1.mul hu.2).unit
    let b : ZMod q := (↑u⁻¹:ZMod q)*a
    have eqr (r : ℕ) : ((d*e*r:ℕ):ZMod q)=a ↔ r ≡ b.val [MOD q] := by
      rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_mul,Nat.cast_mul]
      change (↑u:ZMod q)*r=a ↔ (r:ZMod q)=↑u⁻¹*a
      constructor
      · intro h;rw [←h,←mul_assoc];simp
      · intro h;rw [h,←mul_assoc];simp
    let M := N/(d*e)
    let t := M/q
    have lower : q*t≤ M := Nat.mul_div_le M q
    have higher : M≤q*(t+1) := (Nat.lt_mul_div_succ M (NeZero.pos q)).le
    have cc0 := countMono q b.val _ _ lower
    have cc1 := countMono q b.val _ _ higher
    rw [countedPeriod (NeZero.pos q)] at cc0 cc1
    have low : (t:ℝ)≤ countR q b.val M := by exact_mod_cast cc0
    have high : (countR q b.val M:ℝ)≤ (t:ℝ)+1 := by exact_mod_cast cc1
    have prod : 0<d*e*q := Nat.mul_pos (Nat.mul_pos hd he) (NeZero.pos q)
    have hp : (0:ℝ)<(d:ℝ)*e*q := by exact_mod_cast prod
    have ht : t=N/(d*e*q) := Nat.div_div_eq_div_mul N (d*e) q
    have xl : (t:ℝ)≤ (N:ℝ)/((d:ℝ)*e*q) := by
      rw [ht];exact_mod_cast (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=d*e*q))
    have xh : (N:ℝ)/((d:ℝ)*e*q)≤ (t:ℝ)+1 := by
      apply (div_le_iff₀ hp).mpr
      rw [ht,mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ N prod).le
    have cc : GRH.moebiusProgressionCount q a N d e=countR q b.val M := by
      simp only [GRH.moebiusProgressionCount,countR,M,eqr]
    rw [cc,pairMain,if_pos hu,abs_le]
    constructor <;> linarith
  · simp [pairMain,hu,nonunitCount q a ha N d e hu]

private theorem smallError (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (N U V : ℕ) :
    |rawShort q a N U V-mainTerm q N U V| ≤ ((active q U).card:ℝ)*(active q V).card := by
  classical
  let S := Ioc 0 U
  let T := Ioc 0 V
  let A (d : ℕ) := IsUnit (d:ZMod q) ∧ mu d ≠ 0
  let g (d : ℕ) : ℝ := if IsUnit (d:ZMod q) then mu d/d else 0
  let f (d e : ℕ) := mu d*mu e*(GRH.moebiusProgressionCount q a N d e - pairMain q N d e)
  have harm (L : ℕ) : GRH.reducedMoebiusHarmonic q L=∑ d ∈ Ioc 0 L, g d := rfl
  have zero (d e : ℕ) (bad : ¬(A d ∧ A e)) : f d e=0 := by
    by_cases hd : IsUnit (d:ZMod q)
    · by_cases he : IsUnit (e:ZMod q)
      · by_cases dm : mu d=0
        · simp [f,dm]
        · have em : mu e=0 := by by_contra h;exact bad ⟨⟨hd,dm⟩,⟨he,h⟩⟩
          simp [f,em]
      · have h : ¬(IsUnit (d:ZMod q) ∧ IsUnit (e:ZMod q)) := fun hh => he hh.2
        simp [f,pairMain,h,nonunitCount q a ha N d e h]
    · have h : ¬(IsUnit (d:ZMod q) ∧ IsUnit (e:ZMod q)) := fun hh => hd hh.1
      simp [f,pairMain,h,nonunitCount q a ha N d e h]
  have eqf : rawShort q a N U V-mainTerm q N U V=∑ d ∈ S, ∑ e ∈ T, f d e := by
    unfold rawShort mainTerm
    rw [harm,harm,mul_assoc,Finset.sum_mul_sum,mul_sum]
    simp_rw [mul_sum]
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hd : IsUnit (d:ZMod q) <;> by_cases he : IsUnit (e:ZMod q) <;>
      simp [g,f,pairMain,hd,he,div_eq_mul_inv] <;> ring
  have act : (∑ d ∈ S, ∑ e ∈ T, f d e) = ∑ d ∈ active q U, ∑ e ∈ active q V, f d e := by
    unfold active
    simp only [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases h : A d
    · rw [if_pos h]
      apply sum_congr rfl
      intro e _
      by_cases he : A e
      · rw [if_pos he]
      · rw [if_neg he,zero d e (fun hh => he hh.2)]
    · rw [if_neg h]
      exact sum_eq_zero (fun e _ => zero d e (fun hh => h hh.1))
  have hm (n : ℕ) : |mu n|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
  have bound (d e : ℕ) (hd : 0<d) (he : 0<e) : |f d e|≤1 := by
    dsimp only [f]
    rw [abs_mul,abs_mul]
    simpa only [one_mul] using (mul_le_mul (mul_le_mul (hm d) (hm e) (abs_nonneg _) zero_le_one)
      (countError q a ha N d e hd he) (abs_nonneg _) (by norm_num : (0:ℝ)≤1*1))
  have positive {L d : ℕ} (hd : d ∈ active q L) : 0<d := by
    simp only [active,mem_filter,mem_Ioc] at hd
    exact hd.1.1
  rw [eqf,act]
  calc
    _ ≤ ∑ d ∈ active q U, ∑ _e ∈ active q V, (1:ℝ) := (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun d hd =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun e he => bound d e
        (positive hd) (positive he)))))
    _ = _ := by simp

private theorem active_le (q U : ℕ) : (active q U).card ≤ U := by
  unfold active
  calc _ ≤ (Ioc 0 U).card := card_le_card (filter_subset ..)
       _ = _ := by simp

private theorem residueSize {q : ℕ} (a : ZMod q) (N : ℕ) : |residue a N| ≤ N := by
  have he : range (N+1)=insert 0 (Ioc 0 N) := by ext k;simp
  unfold residue
  rw [he,sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero,Int.cast_zero,ite_self,zero_add]
  calc
    _ ≤ ∑ _n ∈ Ioc 0 N, (1:ℝ) := (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun n _ => by
      by_cases h : (n:ZMod q)=a
      · rw [if_pos h];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
      · simp [h]))
    _ = _ := by simp

private theorem atCutoffs (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (N U V : ℕ) (hu : U≤N) (hv : 1≤V) (hvn : V≤N) (prod : U*V≤N) :
    |residue a N-centeredLong q a N U V| ≤ (U:ℝ)+V+(active q U).card*(active q V).card := by
  have dec := GRH.balanced_moebius_factorization_with_two_independent_cutoffs q a N U V hu hv hvn prod
  have id : residue a N-centeredLong q a N U V =
      (residue a U+residue a V)-(rawShort q a N U V-mainTerm q N U V) := by unfold centeredLong;linarith
  rw [id]
  exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (residueSize a U) (residueSize a V))) (smallError q a ha N U V))

private theorem atFourth (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (N : ℕ) :
    let U := N.sqrt.sqrt
    |residue a N-centeredLong q a N U U| ≤ 3*(N.sqrt:ℝ) := by
  dsimp only
  by_cases h : N=0
  · simp [h,centeredLong,longSum,mainTerm,residue]
  let U := N.sqrt.sqrt
  have h1 : U≤N.sqrt := Nat.sqrt_le_self _
  have h2 : N.sqrt≤N := Nat.sqrt_le_self _
  have h3 : U*U≤N.sqrt := Nat.sqrt_le _
  have hu : 1≤U := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero h))
  have b := atCutoffs q a ha N U U (h1.trans h2) hu (h1.trans h2) (h3.trans h2)
  have ac : (active q U).card*(active q U).card ≤ N.sqrt := (Nat.mul_le_mul (active_le q U) (active_le q U)).trans h3
  have realCap : ((active q U).card:ℝ)*(active q U).card ≤ (N.sqrt:ℝ) := by exact_mod_cast ac
  have realU : (U:ℝ) ≤ N.sqrt := by exact_mod_cast h1
  exact b.trans (by linarith)

private theorem loopBound (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (N : ℕ) :
    let U := N.sqrt.sqrt
    |GRH.centeredMoebiusBilinear q a N+centeredLong q a N U U+mainTerm q N N.sqrt N.sqrt| ≤
      5*(N.sqrt:ℝ) := by
  dsimp only
  let U := N.sqrt.sqrt
  have h := (GRH.centered_moebius_mertens_remainder q a N).1
  change GRH.centeredMoebiusBilinear q a N+(residue a N+1/(q:ℝ)*N*(GRH.reducedMoebiusHarmonic q N.sqrt)^2)=2*residue a N.sqrt at h
  have id : GRH.centeredMoebiusBilinear q a N+centeredLong q a N U U+mainTerm q N N.sqrt N.sqrt=
      2*residue a N.sqrt-(residue a N-centeredLong q a N U U) := by
    unfold mainTerm
    rw [div_eq_mul_inv,pow_two] at *
    linarith only [h,show (N:ℝ)*((q:ℝ)⁻¹)*GRH.reducedMoebiusHarmonic q N.sqrt*GRH.reducedMoebiusHarmonic q N.sqrt=
      1*(q:ℝ)⁻¹*N*(GRH.reducedMoebiusHarmonic q N.sqrt*GRH.reducedMoebiusHarmonic q N.sqrt) by ring]
  change |GRH.centeredMoebiusBilinear q a N+centeredLong q a N U U+mainTerm q N N.sqrt N.sqrt| ≤ _
  rw [id]
  have bound := abs_sub (2*residue a N.sqrt) (residue a N-centeredLong q a N U U)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at bound
  linarith only [bound,residueSize a N.sqrt,atFourth q a ha N]

private theorem upperIff (q : ℕ) [NeZero q] (θ : ℝ) (hθ : 1/2≤θ) :
    upper q θ ↔ largeFactorUpper q θ := by
  constructor <;> intro hs a ha <;> obtain ⟨C,hC,H⟩ := hs a ha <;> refine ⟨C+3,by linarith,?_⟩ <;> intro u
  all_goals
    have b := abs_le.mp (atFourth q a ha (u^2))
    rw [show (u^2).sqrt=u by rw [pow_two,Nat.sqrt_eq]] at b
    have X : 1≤(u:ℝ)^2+1 := by linarith only [sq_nonneg (u:ℝ)]
    have sub : (u:ℝ)≤ ((u:ℝ)^2+1)^θ := by
      calc
        (u:ℝ) = Real.sqrt ((u:ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((u:ℝ)^2+1) := Real.sqrt_le_sqrt (by linarith)
        _ = ((u:ℝ)^2+1)^(1/2:ℝ) := Real.sqrt_eq_rpow _
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le X hθ
    linarith only [b.1,b.2,H u,sub]

theorem solution :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ N U V : ℕ,
      |rawShort q a N U V-mainTerm q N U V| ≤ ((active q U).card:ℝ)*(active q V).card) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ N : ℕ,
      let U := N.sqrt.sqrt
      |residue a N-centeredLong q a N U U| ≤ 3*(N.sqrt:ℝ) ∧
      |GRH.centeredMoebiusBilinear q a N+centeredLong q a N U U+mainTerm q N N.sqrt N.sqrt| ≤ 5*(N.sqrt:ℝ)) ∧
    (∀ (q : ℕ) [NeZero q] (θ : ℝ), 1/2≤θ → (upper q θ ↔ largeFactorUpper q θ)) ∧
    (diagonal ↔ cofinal) := by
  refine ⟨fun q _ a ha N U V => smallError q a ha N U V,
    fun q _ a ha N => ⟨atFourth q a ha N,loopBound q a ha N⟩,upperIff,?_⟩
  have ex (k : ℕ) : 1/2≤exponent k := by
    unfold exponent
    exact le_add_of_nonneg_right (by positivity)
  constructor <;> intro h b <;> obtain ⟨k,hk,pass⟩ := h b
  · exact ⟨k,hk,(upperIff _ _ (ex k)).mp pass⟩
  · exact ⟨k,hk,(upperIff _ _ (ex k)).mpr pass⟩
