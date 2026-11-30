-- Prove2me | solution 1 for PosteriorCoverage.sharp_coverage_at_fixed_collision
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:36:14.9043+00:00
-- url     : https://prove2.me/submissions/5f943da7-4d1d-43af-ad0a-fab80cb16449

import Definitions.hex_45.hex_a4.Def_B66S0103

open PosteriorCoverage

private theorem tangent {n : Nat} (p : Fin n → ℝ) (t : ℝ) :
    2*t*(∑ i, p i) - n*t^2 ≤ ∑ i, (p i)^2 := by
  have h (i : Fin n) : 2*t*p i - t^2 ≤ (p i)^2 := by nlinarith [sq_nonneg (p i-t)]
  simpa [Finset.sum_sub_distrib,←Finset.mul_sum] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

private theorem floor_id (K L a : ℝ) (hk : 0<K) (hl : 0<L) :
    (a^2/K+(1-a)^2/L - 1/(K+L)) * (K*L/(K+L)) = (a-K/(K+L))^2 := by
  field_simp [hk.ne',hl.ne',(add_pos hk hl).ne']; ring

private theorem bound {k l : Nat} (hk : 0<(k:ℝ)) (hl : 0<(l:ℝ)) {C a : ℝ}
    (hC : 1/((k:ℝ)+l) ≤ C) (real : realizes k l C a) : a ≤ envelope k l C := by
  obtain ⟨m,w,p,hw,one,validP,col,hitP⟩ := real
  have miss1 (r : Fin m) : miss (p r)=1-hit (p r) := by linarith [(validP r).2.2]
  have hit1 : a≤1 := by
    rw [←hitP,←one]; apply Finset.sum_le_sum; intro r _
    have z : 0 ≤ miss (p r) := Finset.sum_nonneg (fun i _ => (validP r).2.1 i)
    have h : hit (p r) ≤ 1 := by linarith [(validP r).2.2]
    simpa using mul_le_mul_of_nonneg_left h (hw r)
  have line (x y : ℝ) : (2*x-2*y)*a + (2*y-k*x^2-l*y^2) ≤ C := by
    have each (r : Fin m) :
        (2*x-2*y)*(w r*hit (p r)) + (2*y-k*x^2-l*y^2)*w r ≤ w r * collision (p r) := by
      have t1 := tangent (p r).left x
      have t2 := tangent (p r).right y
      change 2*x*hit (p r) - _ ≤ _ at t1
      change 2*y*miss (p r) - _ ≤ _ at t2
      rw [miss1] at t2
      have comb := mul_le_mul_of_nonneg_left (add_le_add t1 t2) (hw r)
      unfold collision; linarith only [comb]
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum,hitP,one,mul_one,col] using Finset.sum_le_sum (s:=Finset.univ) (fun r _ => each r)
  have floor : a^2/k+(1-a)^2/l ≤ C := by
    convert line (a/k) ((1-a)/l) using 1 <;> field_simp [hk.ne',hl.ne'] <;> ring
  let u : ℝ := k*l/((k:ℝ)+l)
  have hu : 0<u := div_pos (mul_pos hk hl) (add_pos hk hl)
  have v0 : 0≤u*(C-1/((k:ℝ)+l)) := mul_nonneg hu.le (sub_nonneg.mpr hC)
  have sq := floor_id k l a hk hl
  have le := mul_le_mul_of_nonneg_right (sub_le_sub_right floor (1/((k:ℝ)+l))) hu.le
  have s : (a-k/((k:ℝ)+l))^2 ≤ u*(C-1/((k:ℝ)+l)) := by dsimp [u] at le ⊢; linarith only [sq,le]
  refine le_min hit1 ?_; change a ≤ _ + Real.sqrt (u*(C-_))
  nlinarith [Real.sq_sqrt v0,Real.sqrt_nonneg (u*(C-1/((k:ℝ)+l))),sq_nonneg ((a-k/((k:ℝ)+l))+Real.sqrt (u*(C-1/((k:ℝ)+l))))]

private noncomputable def two (k l : Nat) (a : ℝ) : Record k l := ⟨fun _ => a/k,fun _ => (1-a)/l⟩

private theorem twoSpec (k l : Nat) (hk : 0<(k:ℝ)) (hl : 0<(l:ℝ)) (a : ℝ) (ha : 0≤a) (hb : a≤1) :
    valid (two k l a) ∧ collision (two k l a)=a^2/k+(1-a)^2/l ∧ hit (two k l a)=a := by
  have hitEq : hit (two k l a)=a := by simp [hit,two]; field_simp
  have missEq : miss (two k l a)=1-a := by simp [miss,two]; field_simp
  refine ⟨⟨fun _ => div_nonneg ha hk.le,fun _ => div_nonneg (sub_nonneg.mpr hb) hl.le,by rw [hitEq,missEq]; ring⟩,?_,hitEq⟩
  simp [collision,two]; field_simp [hk.ne',hl.ne']

private theorem single {k l : Nat} (p : Record k l) (validP : valid p) :
    realizes k l (collision p) (hit p) := by
  refine ⟨1,fun _ => 1,fun _ => p,by simp,by simp,fun _ => validP,by simp,by simp⟩

private theorem high {k l : Nat} (hkN : 0<k) (hk : 0<(k:ℝ)) (hl : 0<(l:ℝ)) (C : ℝ) (lo : 1/(k:ℝ)≤C) (hi : C≤1) :
    realizes k l C 1 := by
  let p := two k l 1
  let p1 : Record k l := ⟨fun i => if i.val=0 then 1 else 0,fun _ => 0⟩
  let j : Fin k := ⟨0,hkN⟩
  have same (i : Fin k) : i.val=0 ↔ i=j := ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩
  have v1 : valid p1 ∧ collision p1=1 ∧ hit p1=1 := by
    simp [valid,hit,miss,collision,p1,same,ite_pow]
    intro i; split_ifs <;> norm_num
  have v0 : valid p ∧ collision p=1/k ∧ hit p=1 := by simpa [p] using twoSpec k l hk hl 1 (by norm_num) le_rfl
  by_cases e : (1:ℝ)/k=1
  · have eq := le_antisymm hi (e ▸ lo); rw [eq]; simpa only [v1.2.1,v1.2.2] using single p1 v1.1
  · have g : 0<1-1/(k:ℝ) := sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) e)
    let t := (C-1/k)/(1-1/(k:ℝ))
    have t0 : 0≤t := div_nonneg (sub_nonneg.mpr lo) g.le
    have t1 : t≤1 := (div_le_iff₀ g).2 (by linarith)
    refine ⟨2,![1-t,t],![p,p1],?_,?_,?_,?_,?_⟩
    · exact Fin.cases (show 0≤1-t from sub_nonneg.mpr t1) (Fin.cases t0 (fun i => Fin.elim0 i))
    · simp [Fin.sum_univ_succ]
    · exact Fin.cases v0.1 (Fin.cases v1.1 (fun i => Fin.elim0 i))
    · have ht : t*(1-1/(k:ℝ))=C-1/k := (div_mul_cancel₀ _ g.ne')
      simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,v0.2.1,v1.2.1,mul_one]
      linarith only [ht]
    · simp [Fin.sum_univ_succ,v0.2.2,v1.2.2]

private theorem rot (k l : Nat) (h : 0<k+l) : uniformPrior k l h := by
  classical
  letI : NeZero (k+l) := ⟨h.ne'⟩
  let enc : ZMod (k+l) ≃ (Fin k ⊕ Fin l) := Fintype.equivOfCardEq (by simp [ZMod.card])
  refine ⟨enc,?_⟩; intro m w p hw hp x
  have mass (r : Fin m) : (∑ s : ZMod (k+l), Sum.elim (p r).left (p r).right (enc (s+x))) = 1 := by
    let f := Sum.elim (p r).left (p r).right
    have he := Fintype.sum_equiv ((Equiv.addRight x).trans enc) (fun s => f (enc (s+x))) f (fun _ => rfl)
    calc
      _ = ∑ i, f i := he
      _ = 1 := by simpa [f,Fintype.sum_sum_type,hit,miss] using (hp r).2.2
  simp_rw [mass]; rw [←Finset.sum_mul,hw,one_mul]

theorem solution (k l : Nat) (hkN : 0<k) (hlN : 0<l) (C : ℝ) (lo : 1/((k:ℝ)+l)≤C) (hi : C≤1) :
    IsGreatest {a : ℝ | PosteriorCoverage.realizes k l C a} (PosteriorCoverage.envelope k l C) ∧
      PosteriorCoverage.uniformPrior k l (Nat.add_pos_left hkN l) := by
  refine ⟨?_,rot k l _⟩
  have hk : 0<(k:ℝ) := by exact_mod_cast hkN
  have hl : 0<(l:ℝ) := by exact_mod_cast hlN
  refine ⟨?_,fun _ h => bound hk hl lo h⟩
  let u : ℝ := k*l/((k:ℝ)+l)
  let b := (k:ℝ)/(k+l)
  let s := Real.sqrt (u*(C-1/((k:ℝ)+l)))
  have hu : 0<u := div_pos (mul_pos hk hl) (add_pos hk hl)
  have hb : 0≤b := div_nonneg hk.le (add_pos hk hl).le
  have hb1 : b≤1 := (div_le_one (add_pos hk hl)).2 (by linarith)
  have hs : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2 = u*(C-1/((k:ℝ)+l)) := Real.sq_sqrt (mul_nonneg hu.le (sub_nonneg.mpr lo))
  have idC : ((b+s)^2/k+(1-(b+s))^2/l - C)*u = 0 := by
    have id := floor_id k l (b+s) hk hl
    change (_-1/((k:ℝ)+l))*u=(b+s-b)^2 at id
    linarith only [id,hs2]
  have equal : (b+s)^2/k+(1-(b+s))^2/l=C := sub_eq_zero.mp ((mul_eq_zero.mp idC).resolve_right hu.ne')
  change realizes k l C (min 1 (b+s))
  by_cases low : b+s≤1
  · rw [min_eq_right low]
    obtain ⟨v,cp,hp⟩ := twoSpec k l hk hl (b+s) (add_nonneg hb hs) low
    have a := single _ v; rwa [cp,equal,hp] at a
  · rw [min_eq_left (le_of_not_ge low)]
    have id := floor_id k l 1 hk hl
    change (1^2/k+(1-1)^2/l -1/((k:ℝ)+l))*u=(1-b)^2 at id
    have ineq : (1-b)^2 ≤ s^2 := by nlinarith [mul_nonneg (by linarith : 0≤s-(1-b)) (by linarith : 0≤s+(1-b))]
    have hprod : 0 ≤ (C-1/k)*u := by simp only [one_pow,sub_self,zero_pow (by decide : 2≠0),zero_div,add_zero] at id; linarith only [id,ineq,hs2]
    exact high hkN hk hl C (sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod hu)) hi
