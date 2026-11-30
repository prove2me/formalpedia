-- Prove2me | solution 1 for GRH.balanced_moebius_product_coefficients_on_rough_multiples
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T17:47:08.50849+00:00
-- url     : https://prove2.me/submissions/07f4ad47-bc59-471b-90b9-261989aa1818

import Definitions.hex_57.hex_9a.Def_GRH_RoughMoebiusPairs
import Theorems.hex_5d.hex_e1.Thm_GRH_balanced_moebius_factorization_with_two_independent_cutoffs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.FactorialMoebius
open scoped Classical

private theorem progCount (q : ℕ) [NeZero q] (a : ZMod q) (N d e : ℕ) (h : 0<d*e) :
    GRH.moebiusProgressionCount q a N d e =
      (((Ioc 0 N).filter (fun n => d*e ∣ n ∧ (n:ZMod q)=a)).card:ℝ) := by
  let c := d*e
  let T := (Ioc 0 (N/c)).filter (fun r => ((c*r:ℕ):ZMod q)=a)
  have eq : T.image (c*·) = (Ioc 0 N).filter (fun n => c ∣ n ∧ (n:ZMod q)=a) := by
    ext n
    constructor
    · intro hn
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
      obtain ⟨ri,hit⟩ := mem_filter.mp hr
      have cap := (Nat.le_div_iff_mul_le h).mp (mem_Ioc.mp ri).2
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos h (mem_Ioc.mp ri).1,by simpa [Nat.mul_comm] using cap⟩,dvd_mul_right _ _,hit⟩
    · intro hn
      obtain ⟨ini,⟨r,rfl⟩,hit⟩ := mem_filter.mp hn
      have hr : 0<r := Nat.pos_of_mul_pos_left (mem_Ioc.mp ini).1
      exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr,(Nat.le_div_iff_mul_le h).mpr
        (by simpa [Nat.mul_comm] using (mem_Ioc.mp ini).2)⟩,hit⟩,rfl⟩
  change (T.card:ℝ)=(((Ioc 0 N).filter (fun n => c ∣ n ∧ (n:ZMod q)=a)).card:ℝ)
  rw [←eq,card_image_of_injective _ (fun i j h' => Nat.eq_of_mul_eq_mul_left h h')]

private theorem prefixBox (q : ℕ) [NeZero q] (a : ZMod q) (N V : ℕ) :
    (∑ n ∈ Ioc 0 N, if (n:ZMod q)=a then box V n else 0) = rawShort q a N V V := by
  let f (n d e : ℕ) : ℝ := if d*e ∣ n ∧ (n:ZMod q)=a then mu d*mu e else 0
  have each (n : ℕ) : (if (n:ZMod q)=a then box V n else 0)=
      ∑ d ∈ Ioc 0 V, ∑ e ∈ Ioc 0 V, f n d e := by
    by_cases hn : (n:ZMod q)=a
    · rw [if_pos hn,box]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      exact sum_congr rfl (fun e _ => by by_cases hd : d*e ∣ n <;> simp [hd,hn,f])
    · simp [hn,f]
  simp_rw [each]
  rw [sum_comm]
  unfold rawShort
  apply sum_congr rfl
  intro d hd
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e he
  rw [progCount q a N d e (Nat.mul_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1)]
  unfold f
  rw [←sum_filter]
  simp
  ring

private theorem grouped (q : ℕ) [NeZero q] (a : ZMod q) (N V : ℕ)
    (hv : 1≤V) (hN : V*V≤N) :
    longSum a N V V = ∑ n ∈ Ioc 0 N, term a V n := by
  have vn : V≤N := (by simpa only [one_mul] using Nat.mul_le_mul_right V hv : V≤V*V).trans hN
  let raw (n : ℕ) : ℝ := if (n:ZMod q)=a then mu n else 0
  have resPrefix (t : ℕ) : (∑ n ∈ Ioc 0 t, raw n)=GRH.OneSidedMoebius.residue a t := by
    have eq : range (t+1)=insert 0 (Ioc 0 t) := by ext k;simp
    rw [GRH.OneSidedMoebius.residue,eq,sum_insert (by simp)]
    simp [raw,mu]
  have short : (∑ n ∈ Ioc 0 N, if n≤V then raw n else 0)=GRH.OneSidedMoebius.residue a V := by
    rw [←sum_filter,←resPrefix]
    congr 1
    ext k;simp only [mem_filter,mem_Ioc];omega
  have termEq (n : ℕ) : term a V n = raw n - 2*(if n≤V then raw n else 0) +
      (if (n:ZMod q)=a then box V n else 0) := by
    by_cases h : (n:ZMod q)=a <;> by_cases v : n≤V <;> simp [term,coef,raw,h,v]
  simp_rw [termEq]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,resPrefix,short,prefixBox]
  linarith only [GRH.balanced_moebius_factorization_with_two_independent_cutoffs q a N V V vn hv vn hN]

private theorem lowCoprime {d V r : ℕ} (hd : 0<d) (h : d≤V) (hr : rough V r) : d.Coprime r :=
  Nat.coprime_of_dvd (fun p hp pd pr => (not_lt_of_ge ((Nat.le_of_dvd hd pd).trans h)) (hr p hp pr))

private theorem roughBox (V b r : ℕ) (hr : rough V r) : box V (b*r)=box V b := by
  unfold box
  apply sum_congr rfl
  intro d hd
  congr 1
  apply sum_congr rfl
  intro e he
  obtain ⟨dp,dv⟩ := mem_Ioc.mp hd
  obtain ⟨ep,ev⟩ := mem_Ioc.mp he
  have cop : (d*e).Coprime r := (lowCoprime dp dv hr).mul_left (lowCoprime ep ev hr)
  have iff : d*e ∣ b*r ↔ d*e ∣ b :=
    ⟨fun h => cop.dvd_of_dvd_mul_left (by simpa [Nat.mul_comm b r] using h),fun h => h.trans (dvd_mul_right _ _)⟩
  simp only [iff]

private theorem smallSquarefree {e b V : ℕ} (hb : b≠0) (h : rad b≤V)
    (ed : e ∣ b) (sf : Squarefree e) : e≤V := by
  have pr := Nat.primeFactors_mono ed hb
  have dv : e ∣ rad b := by
    rw [←Nat.prod_primeFactors_of_squarefree sf]
    exact prod_dvd_prod_of_subset _ _ _ pr
  have pos : 0<rad b := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  exact (Nat.le_of_dvd pos dv).trans h

private theorem divisorMass (x : ℕ) :
    (∑ e ∈ x.divisors, mu e) = if x=1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f x)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℝ))
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa only [ArithmeticFunction.one_apply,ArithmeticFunction.intCoe_apply] using h

private theorem coreBox (V b : ℕ) (hb : b≠0) (hv : rad b≤V) : box V b=mu b := by
  have row (d : ℕ) (hd : 0<d) :
      (∑ e ∈ Ioc 0 V, if d*e ∣ b then mu e else 0) = if d=b then 1 else 0 := by
    by_cases db : d ∣ b
    · let x := b/d
      have xx : x*d=b := Nat.div_mul_cancel db
      have x0 : x≠0 := by intro z;rw [z,zero_mul] at xx;exact hb xx.symm
      have iff (e : ℕ) : d*e ∣ b ↔ e ∣ x := by
        change d*e ∣ b ↔ e ∣ b/d
        exact (Nat.dvd_div_iff_mul_dvd db).symm
      have sets : (Ioc 0 V).filter (fun e => e ∣ x)=x.divisors.filter (fun e => e≤V) := by
        ext e
        simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
        exact ⟨fun ⟨⟨_,he⟩,hx⟩ => ⟨⟨hx,x0⟩,he⟩,fun ⟨⟨hx,_⟩,he⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hx (Nat.pos_of_ne_zero x0),he⟩,hx⟩⟩
      simp_rw [iff]
      rw [←sum_filter,sets]
      have eq : (∑ e ∈ x.divisors.filter (fun e => e≤V), mu e) = ∑ e ∈ x.divisors, mu e := by
        apply sum_subset (filter_subset ..)
        intro e he hn
        have eb : e ∣ b := (Nat.dvd_of_mem_divisors he).trans (xx ▸ dvd_mul_right x d)
        have ns : ¬Squarefree e := fun sf => hn (mem_filter.mpr ⟨he,smallSquarefree hb hv eb sf⟩)
        simp [mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns]
      rw [eq,divisorMass]
      have e1 : x=1 ↔ d=b := by
        constructor
        · intro h;simpa [h] using xx
        · rintro rfl;exact Nat.div_self hd
      simp only [e1]
    · have no (e : ℕ) : ¬d*e ∣ b := fun h => db ((dvd_mul_right d e).trans h)
      have ne : d≠b := fun h => db (h ▸ dvd_rfl)
      simp [no,ne]
  unfold box
  have fix : (∑ d ∈ Ioc 0 V, mu d*∑ e ∈ Ioc 0 V, if d*e ∣ b then mu e else 0)=
      ∑ d ∈ Ioc 0 V, if d=b then mu b else 0 := by
    exact sum_congr rfl (fun d hd => by rw [row d (mem_Ioc.mp hd).1];by_cases e : d=b <;> simp [e])
  rw [fix]
  by_cases inc : b≤V
  · simp [mem_Ioc,Nat.pos_of_ne_zero hb,inc]
  · have ns : ¬Squarefree b := fun sf => inc (smallSquarefree hb hv dvd_rfl sf)
    simp [mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns]

private theorem family (V b r : ℕ) (hb : b≠0) (hr : rough V r) (hc : b.Coprime r)
    (hs : rad b≤V) (hlt : V<b*r) : coef V (b*r)=mu b*(1+mu r) := by
  have mul : mu (b*r)=mu b*mu r := by
    dsimp [mu]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,Int.cast_mul]
  rw [coef,if_neg (not_le.mpr hlt),roughBox V b r hr,coreBox V b hb hs,mul]
  ring

private theorem paired (p V n : ℕ) (hp : p.Prime) (h : pairable p V n) (hn : V<n) :
    coef V (p*n) = -coef V n := by
  obtain ⟨pv,pn,b,hb,cop,rr,small,smallp⟩ := h
  let r := n/b
  have b0 : b≠0 := (Nat.pos_of_mem_divisors hb).ne'
  have prod : b*r=n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)
  have pd : p.Coprime b := hp.coprime_iff_not_dvd.mpr (fun f => pn (f.trans (Nat.dvd_of_mem_divisors hb)))
  have pc : p.Coprime r := lowCoprime hp.pos pv rr
  have hbig : V<(p*b)*r := by
    rw [Nat.mul_assoc,prod]
    exact hn.trans_le (by simpa only [one_mul] using Nat.mul_le_mul_right n hp.one_le)
  have mp : mu (p*b) = -mu b := by
    dsimp [mu];rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime pd,ArithmeticFunction.moebius_apply_prime hp]
    push_cast;ring
  rw [←prod,←Nat.mul_assoc,family V (p*b) r (Nat.mul_ne_zero hp.ne_zero b0) rr (pc.mul_left cop) smallp hbig,
    family V b r b0 rr cop small (by simpa only [prod] using hn),mp]
  ring

theorem solution :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N V : ℕ), 1≤V → V*V≤N →
      longSum a N V V = ∑ n ∈ Ioc 0 N, term a V n) ∧
    (∀ V b r : ℕ, b≠0 → rough V r → b.Coprime r → rad b≤V → V<b*r →
      coef V (b*r)=mu b*(1+mu r)) ∧
    (∀ p V n : ℕ, p.Prime → pairable p V n → V<n → coef V (p*n) = -coef V n) := by
  exact ⟨grouped,family,paired⟩
