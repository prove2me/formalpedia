-- Prove2me | solution 1 for ssc_d1_exact_grid_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:06.184279+00:00
-- url     : https://prove2.me/submissions/1539cfa4-44a5-42d3-a01a-ddcef852eb1a

import Definitions.hex_be.hex_ed.Def_SscLocalJets
import Theorems.hex_16.hex_41.Thm_ssc_d1_taper_degree
import Theorems.hex_83.hex_ab.Thm_ssc_d1_grid_weight_coordinates
import Theorems.hex_bb.hex_39.Thm_ssc_d1_integral_jet_inverse
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
private theorem reconstruction {ι : Type} [DecidableEq ι] (S : Finset ι) (pt : ι → ℚ)
    (distinct : Function.Injective pt) (k : ι → ℕ) (F : Polynomial ℚ) (term : ι → Polynomial ℚ)
    (degree : F.natDegree < S.sum k) (small : ∀ t ∈ S, (term t).natDegree < S.sum k)
    (own : ∀ t ∈ S, (Polynomial.X-Polynomial.C (pt t))^(k t) ∣ term t - F)
    (other : ∀ t ∈ S, ∀ q ∈ S.erase t, (Polynomial.X-Polynomial.C (pt t))^(k t) ∣ term q) :
    S.sum term = F := by
  classical
  let factor := fun t => (Polynomial.X-Polynomial.C (pt t))^(k t)
  have mon (t) : (factor t).Monic := (Polynomial.monic_X_sub_C _).pow _
  have prodMon := Polynomial.monic_prod_of_monic S factor (fun t _ => mon t)
  have all : S.prod factor ∣ S.sum term - F := by
    apply Finset.prod_dvd_of_coprime
    · intro t _ q _ ne
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (distinct.ne ne)))).pow
    · intro t ht
      rw [← Finset.sum_erase_add S term ht,add_sub_assoc]
      exact dvd_add (Finset.dvd_sum (other t ht)) (own t ht)
  have deg : (S.prod factor).natDegree = S.sum k := by
    rw [Polynomial.natDegree_prod_of_monic S factor (fun t _ => mon t)]
    exact Finset.sum_congr rfl (fun t _ => by simp [factor,(Polynomial.monic_X_sub_C _).natDegree_pow])
  by_contra ne
  have nz := sub_ne_zero.mpr ne
  obtain ⟨V,hV⟩ := all
  have vne : V ≠ 0 := fun eq => nz (by simp [hV,eq])
  have high := congrArg Polynomial.natDegree hV
  rw [prodMon.natDegree_mul' vne,deg] at high
  have low' := Polynomial.natDegree_sum_le_of_forall_le S term (n:=S.sum k-1)
    (fun t ht => by have := small t ht; omega)
  have sumSmall : (S.sum term).natDegree < S.sum k := low'.trans_lt (by omega)
  have impossible := (Polynomial.natDegree_sub_le (S.sum term) F).trans_lt (max_lt sumSmall degree)
  rw [high] at impossible
  omega

private theorem quotientDegree (P : Polynomial ℚ) {k : ℕ} (hk : 0 < k) :
    (P.modByMonic (Polynomial.X^k)).natDegree < k := by
  have ne : (Polynomial.X:Polynomial ℚ)^k ≠ 1 := fun eq => by
    have diff := congrArg Polynomial.natDegree eq
    simp at diff
    omega
  simpa using Polynomial.natDegree_modByMonic_lt P (Polynomial.monic_X_pow k) ne

private theorem evalTruncated (P : Polynomial ℚ) (k : ℕ) (z : ℚ) :
    (P.modByMonic (Polynomial.X^k)).eval z =
      (Finset.range k).sum (fun j => P.coeff j*z^j) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.eval_eq_sum_range' (quotientDegree P (Nat.succ_pos k))]
    apply Finset.sum_congr rfl
    intro j hj
    have same := Polynomial.X_pow_dvd_iff.mp (Polynomial.dvd_modByMonic_sub P
      (Polynomial.X^(k+1))) j (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_sub,sub_eq_zero] at same
    rw [same]

theorem solution {a : ℕ} (u M : ℕ) (hu : 0 < u) (uM : u ≤ M)
    (rep : Ssc.D1.Grid a → ℤ) (lift : ∀ q, (rep q : Ssc.D1.Grid a)=q)
    (F : Polynomial ℚ) (degree : F.natDegree ≤ M*(2*2^a-1)) :
    let h := (3*M+u-1)/u
    Ssc.D1.recoverLocalJets rep u h (fun t => F.comp
      (Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X)) = F.eval 0 := by
  classical
  let h := (3*M+u-1)/u
  let pt := fun t : Ssc.D1.Grid a => (rep t:ℚ)
  let k := fun t : Ssc.D1.Grid a => h*(u-Ssc.D1.gridLevel t)
  let S := Finset.univ.erase (0:Ssc.D1.Grid a)
  let α : ℚ := 2^(a+1)
  have αne : α ≠ 0 := by dsimp [α]; positivity
  let shift := fun t => Polynomial.C (pt t)+Polynomial.C α*Polynomial.X
  let unshift := fun t => Polynomial.C α⁻¹*(Polynomial.X-Polynomial.C (pt t))
  let E := Ssc.D1.gridWeightPoly rep u h
  let localE := Ssc.D1.localGridWeight rep u h
  let jet := fun t => F.comp (shift t)
  let inv := fun t => Ssc.D1.inverseJet (k t) (localE t)
  let raw := fun t => jet t*inv t
  let Q := fun t => (raw t).modByMonic (Polynomial.X^(k t))
  let term := fun t => E t * (Q t).comp (unshift t)
  have distinct : Function.Injective pt := by
    intro x y eq
    change (rep x:ℚ)=(rep y:ℚ) at eq
    have same : rep x=rep y := by exact_mod_cast eq
    rw [← lift x,← lift y,same]
  have back (t : Ssc.D1.Grid a) : (shift t).comp (unshift t) = Polynomial.X := by
    dsimp only [shift,unshift]
    rw [Polynomial.add_comp,Polynomial.C_comp,Polynomial.mul_comp,Polynomial.C_comp,
      Polynomial.X_comp,← mul_assoc,← map_mul,mul_inv_cancel₀ αne,map_one,one_mul]
    ring
  have degF : F.natDegree < S.sum k := by
    have enough := (ssc_d1_taper_degree a u M hu uM).1
    exact degree.trans_lt (enough.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ => Nat.zero_le _)))
  have affine (c x : ℚ) : (Polynomial.C c*(Polynomial.X-Polynomial.C x)).natDegree ≤ 1 := by
    have lim := Polynomial.natDegree_mul_le (p:=Polynomial.C c) (q:=Polynomial.X-Polynomial.C x)
    simpa using lim
  have Edegree (t) : (E t).natDegree ≤ (S.erase t).sum k := by
    refine (Polynomial.natDegree_prod_le (S.erase t) _).trans (Finset.sum_le_sum ?_)
    intro q _
    exact Polynomial.natDegree_pow_le.trans (by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (k q) (affine ((pt t-pt q)⁻¹) (pt q))))
  have small (t) (ht : t ∈ S) : (term t).natDegree < S.sum k := by
    by_cases pos : k t=0
    · simpa [term,Q,pos] using (Nat.zero_lt_of_lt degF)
    have less := quotientDegree (raw t) (Nat.pos_of_ne_zero pos)
    have compSmall : ((Q t).comp (unshift t)).natDegree ≤ (Q t).natDegree :=
      Polynomial.natDegree_comp_le.trans (by
        simpa using (Nat.mul_le_mul_left (Q t).natDegree (affine α⁻¹ (pt t))))
    calc
      _ ≤ (E t).natDegree+((Q t).comp (unshift t)).natDegree := Polynomial.natDegree_mul_le ..
      _ < (S.erase t).sum k + k t := Nat.add_lt_add_of_le_of_lt (Edegree t) (compSmall.trans_lt less)
      _ = _ := Finset.sum_erase_add S k ht
  have own (t) (_ : t ∈ S) : (Polynomial.X-Polynomial.C (pt t))^(k t) ∣ term t-F := by
    have modQ : (Polynomial.X:Polynomial ℚ)^(k t) ∣ Q t-raw t := Polynomial.dvd_modByMonic_sub _ _
    have invert := (ssc_d1_integral_jet_inverse rep lift u h (k t) t).2
    have localDiv : (Polynomial.X:Polynomial ℚ)^(k t) ∣ localE t * Q t - jet t := by
      convert dvd_add (modQ.mul_left (localE t)) (invert.mul_left (jet t)) using 1
      dsimp only [raw,inv,localE]
      ring
    obtain ⟨V,hV⟩ := localDiv
    have translated := congrArg (fun v : Polynomial ℚ => v.comp (unshift t)) hV
    simp only [Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.X_comp] at translated
    have Eback : (localE t).comp (unshift t)=E t := by
      dsimp only [localE]
      rw [← (ssc_d1_grid_weight_coordinates rep lift u h t).2]
      change ((E t).comp (shift t)).comp (unshift t)=_
      rw [Polynomial.comp_assoc,back,Polynomial.comp_X]
    have Fback : (jet t).comp (unshift t)=F := by
      dsimp only [jet]; rw [Polynomial.comp_assoc,back,Polynomial.comp_X]
    rw [Eback,Fback] at translated
    exact (pow_dvd_pow_of_dvd (dvd_mul_left (Polynomial.X-Polynomial.C (pt t)) (Polynomial.C α⁻¹))
      (k t)).trans ⟨V.comp (unshift t),translated⟩
  have other (t) (ht : t ∈ S) (q) (hq : q ∈ S.erase t) :
      (Polynomial.X-Polynomial.C (pt t))^(k t) ∣ term q := by
    have present : t ∈ S.erase q := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm,ht⟩
    let factor := fun z => (Polynomial.C (((pt q)-(pt z))⁻¹)*(Polynomial.X-Polynomial.C (pt z)))^(k z)
    have selected : factor t ∣ E q := Finset.dvd_prod_of_mem factor present
    exact ((pow_dvd_pow_of_dvd (dvd_mul_left (Polynomial.X-Polynomial.C (pt t)) _) _).trans
      selected).trans (dvd_mul_right _ _)
  have eq := reconstruction S pt distinct k F term degF small own other
  have origin := congrArg (Polynomial.eval 0) eq
  rw [Polynomial.eval_finsetSum] at origin
  change Ssc.D1.recoverLocalJets rep u h jet=F.eval 0
  rw [← origin]
  unfold Ssc.D1.recoverLocalJets Ssc.D1.combineJets
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases positive : 0 < k t
  · rw [if_pos positive]
    dsimp only [term]
    rw [Polynomial.eval_mul, Polynomial.eval_comp, (ssc_d1_grid_weight_coordinates rep lift u h t).1]
    have arg : (unshift t).eval 0 = -(rep t:ℚ)/α := by simp [unshift,pt,div_eq_mul_inv]; ring
    rw [arg, show (Q t).eval (-(rep t:ℚ)/α)=_ from evalTruncated (raw t) (k t) _,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [raw,inv,k,localE,α]
    ring
  · have zero : k t=0 := Nat.eq_zero_of_not_pos positive
    rw [if_neg positive]
    simp [Q,zero]
