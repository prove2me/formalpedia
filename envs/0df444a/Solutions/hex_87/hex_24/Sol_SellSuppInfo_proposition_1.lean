-- Prove2me | solution 1 for SellSuppInfo.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:23:37.671332+00:00
-- url     : https://prove2.me/submissions/cbca30f9-e1f8-48fe-baf6-4d91361db9f3

import Theorems.hex_d0.hex_61.Thm_SellSuppInfo_theorem_2
import Theorems.hex_99.hex_94.Thm_SellSuppInfo_value_bounds_endpoints
import Theorems.hex_90.hex_b5.Thm_SellSuppInfo_lemma_3
import Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening
open SellSuppInfo Set

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (πL πH : Signal Ω) (hHL : U D πH < U D πL) (hL : U D πL < Ubar D)
    (ρ : ℝ) (hr : 0 < ρ) (hrs : ρ < 1) (m : Menu2 Ω)
    (hm : IsOptimalMenu D πL πH ρ m) :
    Ujoin D m.σH πH = Ubar D ∧
      V D m.σL πL - m.tL = 0 ∧
      (¬ FullSurplusExtraction D {πL, πH} → V D m.σH πH - m.tH = V D m.σL πH - m.tL) := by
  classical
  let B := Vbar D πL
  let H := Vbar D πH
  let x := V D m.σL πL
  let y := V D m.σL πH
  let u := V D m.σH πH
  have hBH : B < H := sub_lt_sub_left hHL _
  obtain ⟨bounds,_,ht⟩ := value_bounds_endpoints D πL πH
  obtain ⟨τ,hτ⟩ := ht
  obtain ⟨htL,htH⟩ := Prod.mk.inj hτ
  change B = _ at htL
  change H = _ at htH
  obtain ⟨ich,icl,irh,irl⟩ := hm.1
  change y - m.tL ≤ u - m.tH at ich
  change 0 ≤ u - m.tH at irh
  change 0 ≤ x - m.tL at irl
  have ub : u ≤ H := (bounds m.σH πH).2
  have xb : x ≤ B := (bounds m.σL πL).2
  have eff (he : u = H) : Ujoin D m.σH πH = Ubar D := sub_left_inj.mp he
  by_cases hxy : x ≤ y
  · have hv := ((theorem_2 D πL πH hHL hL).1.2.2 ρ hr hrs).2.1 m hm
    have hf : fTwo D πL πH x ≤ y := csInf_le
      ⟨x,fun v ⟨s,hs,hsv,he⟩ => by linarith⟩ ⟨m.σL,rfl,hxy,rfl⟩
    have eqn := hv.2.2
    change ρ*m.tH + (1-ρ)*m.tL = ρ*H+(x-ρ*fTwo D πL πH x) at eqn
    have idn : ρ*(H-u) + (x-m.tL) + ρ*((u-m.tH)-(y-m.tL)) + ρ*(y-fTwo D πL πH x) = 0 := by
      linarith only [eqn]
    have p1 := mul_nonneg hr.le (sub_nonneg.mpr ub)
    have p2 := mul_nonneg hr.le (sub_nonneg.mpr ich)
    have p3 := mul_nonneg hr.le (sub_nonneg.mpr hf)
    have a1 : ρ*(H-u) = 0 := by linarith
    have a2 : ρ*((u-m.tH)-(y-m.tL)) = 0 := by linarith
    have b1 := (mul_eq_zero.mp a1).resolve_left hr.ne'
    have b2 := (mul_eq_zero.mp a2).resolve_left hr.ne'
    exact ⟨eff (by linarith),by change x-m.tL=0; linarith,fun _ => sub_eq_zero.mp b2⟩
  · have profitable (s : Signal Ω) (t : ℝ) (hl : V D s πL = t) (hh : V D s πH ≤ t) :
        ρ*H + (1-ρ)*t ≤ revenue ρ m := by
      apply hm.2 (⟨τ,H,s,t⟩ : Menu2 Ω)
      change (V D τ πH-H ≥ V D s πH-t) ∧ (V D s πL-t ≥ V D τ πL-H) ∧
        (V D τ πH-H ≥ 0) ∧ (V D s πL-t ≥ 0)
      rw [← htL,← htH,hl]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    have hv := profitable m.σL x rfl (le_of_not_ge hxy)
    change ρ*H+(1-ρ)*x ≤ ρ*m.tH+(1-ρ)*m.tL at hv
    have h1 : m.tH ≤ H := by linarith
    have p1 := mul_nonneg hr.le (sub_nonneg.mpr h1)
    have p2 := mul_nonneg (sub_nonneg.mpr hrs.le) irl
    have ht1 : m.tH = H := by
      have h' : ρ*(H-m.tH) = 0 := by linarith
      linarith [(mul_eq_zero.mp h').resolve_left hr.ne']
    have ht2 : x - m.tL = 0 := by
      have h' : (1-ρ)*(x-m.tL) = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left (sub_pos.mpr hrs).ne'
    have hue := eff (by linarith)
    refine ⟨hue,ht2,fun hn => (hn ?_).elim⟩
    have hx : x = B := by
      by_contra h
      have hlt := lt_of_le_of_ne xb h
      have gap : 0 < x-y := sub_pos.mpr (lt_of_not_ge hxy)
      let t := (x-y)/(H-B+(x-y))
      have hd : 0 < H-B+(x-y) := by linarith
      have hpos : 0 < t := div_pos gap hd
      have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
      have eqn : t*(H-B+(x-y))=x-y := div_mul_cancel₀ _ hd.ne'
      have hv' := lemma_3 D πL πH (show (x,y) ∈ valueSet D πL πH from ⟨m.σL,rfl⟩)
        (show (B,H) ∈ valueSet D πL πH from ⟨τ,hτ⟩) (sub_nonneg.mpr ht') hpos.le (sub_add_cancel 1 t)
      obtain ⟨s,hs⟩ := hv'
      have hsL := congrArg Prod.fst hs
      have hsH := congrArg Prod.snd hs
      change (1-t)*x+t*B = V D s πL at hsL
      change (1-t)*y+t*H = V D s πH at hsH
      have cmp := profitable s _ hsL.symm (by linarith only [hsH,eqn])
      change ρ*H+(1-ρ)*((1-t)*x+t*B) ≤ ρ*m.tH+(1-ρ)*m.tL at cmp
      rw [ht1,← sub_eq_zero.mp ht2] at cmp
      nlinarith only [cmp,mul_pos (sub_pos.mpr hrs) (mul_pos hpos (sub_pos.mpr hlt))]
    have hne : πH ≠ πL := by rintro rfl; exact hHL.false
    let σ := fun p => if p = πL then m.σL else m.σH
    let t := fun p => if p = πL then m.tL else m.tH
    refine ⟨σ,t,⟨?_,?_⟩,?_⟩
    · intro p hp q hq
      simp only [mem_insert_iff,mem_singleton_iff] at hp hq
      rcases hp with hp|hp <;> subst p <;> rcases hq with hq|hq <;> subst q <;>
        simp only [σ,t,if_pos rfl,if_neg hne] <;> first | exact le_rfl | exact hm.1.1 | exact hm.1.2.1
    · intro p hp
      simp only [mem_insert_iff,mem_singleton_iff] at hp
      rcases hp with hp|hp <;> subst p <;>
        simp only [σ,t,if_pos rfl,if_neg hne] <;> first | exact hm.1.2.2.2 | exact hm.1.2.2.1
    · intro p hp
      simp only [mem_insert_iff,mem_singleton_iff] at hp
      rcases hp with hp|hp <;> subst p <;> simp only [σ,t,if_pos rfl,if_neg hne]
      · exact ⟨sub_left_inj.mp hx,(sub_eq_zero.mp ht2).symm.trans hx⟩
      · exact ⟨hue,ht1⟩
