-- Prove2me | solution 1 for AutobidShopping.example_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:42:30.377109+00:00
-- url     : https://prove2.me/submissions/de15abd2-917d-457c-a411-6fe46a3a5ce1

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium

open AutobidShopping Filter Topology
theorem solution (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let v : Item 2 K → ℝ := fun x => if x.1 = 0 then (if (x.2 : ℕ) = 0 then (K : ℝ) else ε) else 1
    let c : Fin K → ℝ := fun _ => 1
    let α : Fin 2 → ℝ := ![1 / ε, 1]
    let π : Alloc 2 K → ℝ := pointMass (canonAlloc 2 K)
    IsInstance v c ∧
    (∀ j : Fin K, uniformBids α v (0, j) = (if (j : ℕ) = 0 then (K : ℝ) / ε else 1) ∧
      uniformBids α v (1, j) = 1) ∧
    (∀ t : Fin (2 * K), (t : ℕ) < K → (canonAlloc 2 K t).1 = 0) ∧
    expValue v c π 0 = K + ((K : ℝ) - 1) * ε ∧ expValue v c π 1 = 0 ∧
    (∀ M : Mechanism, IsAutobidEq v c (1 / ε) M α π ∧
      expPayment M c (uniformBids α v) π 0 = K ∧ expPayment M c (uniformBids α v) π 1 = 0) ∧
    expect π (welfare v c) = K + ((K : ℝ) - 1) * ε ∧
    optWelfare v c = 2 * (K : ℝ) - 1 ∧
    optWelfare v c / expect π (welfare v c) = (2 * (K : ℝ) - 1) / (K + ((K : ℝ) - 1) * ε) ∧
    (∀ K' : ℕ, 1 ≤ K' →
      Filter.Tendsto (fun e : ℝ => (2 * (K' : ℝ) - 1) / (K' + ((K' : ℝ) - 1) * e))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * (K' : ℝ) - 1) / K'))) ∧
    Filter.Tendsto (fun K' : ℕ => (2 * (K' : ℝ) - 1) / K') Filter.atTop (nhds 2) := by
  classical
  letI : NeZero K := ⟨by omega⟩
  let v : Item 2 K → ℝ := fun x => if x.1 = 0 then (if x.2.val = 0 then K else ε) else 1
  let c : Fin K → ℝ := fun _ => 1
  let α : Fin 2 → ℝ := ![1/ε,1]
  let a := canonAlloc 2 K
  let π := pointMass a
  let b := uniformBids α v
  let H : ℝ := K + (K-1 : ℝ)*ε
  have kk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have large : 1 ≤ (K:ℝ)/ε := (one_le_div hε).mpr (hε1.trans kk)
  have bi (j : Fin K) : b (0,j) = (if j.val=0 then K/ε else 1) ∧ b (1,j) = 1 := by
    simp [b,uniformBids,α,v, mul_ite, hε.ne',div_eq_mul_inv,mul_comm]
  have nonneg (x) : 0 ≤ b x := by
    obtain ⟨i,j⟩ := x
    fin_cases i
    · change 0 ≤ b (0,j); rw [(bi j).1]; split <;> positivity
    · change 0 ≤ b (1,j); rw [(bi j).2]; norm_num
  have instanceOK : IsInstance v c := by
    refine ⟨?_,?_,fun _ _ _ => le_rfl,fun _ => ⟨zero_le_one,le_rfl⟩⟩
    · intro x; dsimp [v]; split <;> (first | positivity | split <;> positivity)
    · intro i j l hj
      dsimp [v]
      split <;> try rfl
      split <;> split <;> first | rfl | linarith | omega
  have wt (x : Item 2 K) : ctr c (a.symm x) = if x.1 = 0 then 1 else 0 := by
    obtain ⟨i,j⟩ := x
    fin_cases i <;> simp [a,canonAlloc,ctr,finProdFinEquiv,c,j.isLt]
  have sumR (f : Item 2 K → ℝ) :
      (∑ t : Fin (2*K), ctr c t * f (a t)) = ∑ j : Fin K, f (0,j) := by
    rw [← a.symm.sum_comp (fun t => ctr c t * f (a t))]
    simp only [wt,Equiv.apply_symm_apply,Fintype.sum_prod_type]
    rw [Fin.sum_univ_two]
    simp
  have sumJ (x y : ℝ) : (∑ j : Fin K, if j.val=0 then x else y) = x + (K-1 : ℝ)*y := by
    have hx (j : Fin K) : (if j.val=0 then x else y) = y + if j=0 then x-y else 0 := by
      by_cases h : j=0
      · simp [h]
      · have hh : j.val ≠ 0 := fun h' => h (Fin.ext h')
        simp [h,hh]
    simp_rw [hx]
    simp [Finset.sum_add_distrib]
    <;> ring
  have rank (t : Fin (2*K)) (ht : t.val<K) : (a t).1 = 0 := by
    have h := wt (a t)
    simp [ctr,c,ht] at h
    exact h
  have valid : IsValid b a := by
    intro s t h
    have formula (u : Fin (2*K)) : b (a u) = if u.val=0 then K/ε else 1 := by
      obtain ⟨⟨i,j⟩,rfl⟩ := a.symm.surjective u
      simp only [Equiv.apply_symm_apply]
      fin_cases i
      · simpa [a,canonAlloc,finProdFinEquiv] using (bi j).1
      · simpa [a,canonAlloc,finProdFinEquiv,show K ≠ 0 by omega] using (bi j).2
    rw [formula,formula]
    split <;> split <;> first | exact large | rfl | omega
  have exp (f : Alloc 2 K → ℝ) : expect π f = f a := by simp [π,pointMass,expect]
  have values (i : Fin 2) : bidderValue v c a i = if i=0 then H else 0 := by
    unfold bidderValue
    simp_rw [show ∀ t : Fin (2*K), (if (a t).1=i then ctr c t*v (a t) else 0) =
        ctr c t*(if (a t).1=i then v (a t) else 0) by intro t; split <;> simp_all]
    rw [sumR (fun x => if x.1=i then v x else 0)]
    fin_cases i <;> simp [v,H]
    simpa using sumJ K ε
  have prices (j : Fin K) : gspPrice b a (a.symm (0,j)) = 1 := by
    let r := a.symm ((1:Fin 2),(0:Fin K))
    have lt : a.symm (0,j) < r := by
      change j.val + K*0 < (0:Fin K).val + K*1
      simpa using j.isLt
    have mem : r ∈ Finset.univ.filter (fun s => a.symm (0,j) < s ∧
        (a s).1 ≠ (a (a.symm (0,j))).1) := by simp [lt,r]
    rw [gspPrice,dif_pos ⟨r,mem⟩]
    apply le_antisymm
    · apply Finset.sup'_le
      intro t ht
      have ne := (Finset.mem_filter.mp ht).2.2
      simp only [Equiv.apply_symm_apply] at ne
      have own : (a t).1=1 := by omega
      simpa [← own] using (bi (a t).2).2.le
    · simpa [r,(bi 0).2] using Finset.le_sup' (fun s => b (a s)) mem
  have gsp (i : Fin 2) : gspPayment c b a i = if i=0 then K else 0 := by
    unfold gspPayment
    rw [← a.symm.sum_comp]
    simp only [wt,Equiv.apply_symm_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
    fin_cases i <;> simp [prices]
  have bound (q : Alloc 2 K) (f : Item 2 K → ℝ) (hf : ∀ x, 0 ≤ f x) :
      bidWelfare c f q ≤ ∑ x, f x := by
    rw [← q.sum_comp f]
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_of_le_one_left (hf _) (by simp [ctr,c]; split <;> norm_num)
  have vopt (i : Fin 2) : optBidWelfareWithout c b i = ∑ x, removeBidder b i x := by
    apply le_antisymm (Finset.sup'_le _ _ (fun q _ => bound q _ (fun x => by
      dsimp [removeBidder]; split <;> first | exact le_rfl | apply nonneg)))
    let E := Equiv.prodCongr (Equiv.swap (0:Fin 2) 1) (Equiv.refl (Fin K))
    fin_cases i
    · apply le_trans _ (Finset.le_sup' (fun q => bidWelfare c (removeBidder b 0) q)
          (Finset.mem_univ (a.trans E)))
      change _ ≤ ∑ t : Fin (2*K), ctr c t * removeBidder b 0 (E (a t))
      rw [sumR (fun x => removeBidder b 0 (E x))]
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,E,removeBidder]
    · apply le_trans _ (Finset.le_sup' (fun q => bidWelfare c (removeBidder b 1) q)
          (Finset.mem_univ a))
      rw [bidWelfare,sumR]
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,removeBidder]
  have vcg (i : Fin 2) : vcgPayment c b a i = if i=0 then K else 0 := by
    rw [vcgPayment,vopt,othersBidWelfare,← a.symm.sum_comp (fun t =>
      if (a t).1 ≠ i then ctr c t * b (a t) else 0)]
    simp only [wt,Equiv.apply_symm_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
    fin_cases i <;> simp [removeBidder,(bi _).2]
  have payment_eq (M : Mechanism) (i : Fin 2) : expPayment M c b π i = if i=0 then K else 0 := by
    rw [expPayment,exp]
    cases M
    · exact gsp i
    · exact vcg i
  have value_eq (i : Fin 2) : expValue v c π i = if i=0 then H else 0 := by
    rw [expValue,exp,values]
  have eqm (M : Mechanism) : IsAutobidEq v c (1/ε) M α π := by
    have inv : 1 ≤ 1/ε := (one_le_div hε).2 hε1
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [α] <;> simpa using inv
    · constructor <;> simp [π,pointMass,apply_ite]
    · intro q h; have : q=a := by simpa [π,pointMass] using h
      subst q; exact valid
    · intro i; change expPayment M c b π i ≤ _
      rw [payment_eq,value_eq]
      split
      · dsimp [H]; nlinarith [mul_nonneg (sub_nonneg.mpr kk) hε.le]
      · simp
    · intro i; change expPayment M c b π i < _ → _
      rw [payment_eq,value_eq]
      split
      next h => simp [h,α]
      · simp
  have wel : expect π (welfare v c) = H := by rw [exp,welfare,Fin.sum_univ_two,values,values]; simp
  have flat (q : Alloc 2 K) : welfare v c q = bidWelfare c v q := by
    unfold welfare bidderValue bidWelfare; rw [Finset.sum_comm]; simp
  have wopt : optWelfare v c = 2*K-1 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro q _
      let extra := fun x : Item 2 K => if x=(0,0) then (K:ℝ)-1 else 0
      have hv (x : Item 2 K) : v x ≤ 1 + extra x := by
        obtain ⟨i,j⟩ := x; fin_cases i <;> by_cases h : j=0 <;> simp [v,extra,h,hε1]
      have h1 := Finset.sum_le_sum (s := Finset.univ) (fun t (_ : t ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hv (q t)) (show 0 ≤ ctr c t by simp [ctr,c]; split <;> norm_num))
      simp only [mul_add,mul_one,Finset.sum_add_distrib] at h1
      have total : (∑ t : Fin (2*K), ctr c t) = K := by simpa using sumR (fun _ => 1)
      have he := bound q extra (by intro x; dsimp [extra]; split <;> linarith)
      simp [extra] at he
      rw [flat,bidWelfare]; rw [bidWelfare] at he
      linarith
    · let E := Equiv.prodCongrLeft (fun j : Fin K => if j=0 then Equiv.refl (Fin 2) else Equiv.swap 0 1)
      apply le_trans _ (Finset.le_sup' (welfare v c) (Finset.mem_univ (a.trans E)))
      rw [flat]
      change _ ≤ ∑ t : Fin (2*K), ctr c t * v (E (a t))
      rw [sumR (fun x => v (E x))]
      have val (j : Fin K) : v (E (0,j)) = if j.val=0 then (K:ℝ) else 1 := by
        by_cases h : j=0 <;> simp [E,Equiv.prodCongrLeft_apply,h,v]
      simp_rw [val]; rw [sumJ]; linarith
  refine ⟨instanceOK,bi,rank,?_,?_,?_,wel,wopt,?_,?_,?_⟩
  · simpa [v,c,π,a,H] using value_eq 0
  · simpa [v,c,π,a,H] using value_eq 1
  · intro M; exact ⟨eqm M,by simpa [b,α,v,c,π,a] using payment_eq M 0,by simpa [b,α,v,c,π,a] using payment_eq M 1⟩
  · change optWelfare v c / expect π (welfare v c) = _; rw [wopt,wel]
  · intro j hj
    have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have h : ContinuousAt (fun e : ℝ => (2*(j:ℝ)-1)/((j:ℝ)+(j-1:ℝ)*e)) 0 := by
      fun_prop (disch := simpa using hj')
    simpa using (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  · have lim : Tendsto (fun t : ℕ => 2 - 1/(t:ℝ)) atTop (𝓝 (2-0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    simp only [sub_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp
