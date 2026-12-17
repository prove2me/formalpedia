-- Prove2me | solution 1 for MultidimBFM.theorem_5_6
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:02:35.07629+00:00
-- url     : https://prove2.me/submissions/5a88a0a9-5cb1-4c9d-a33f-66ffb3e4608d

import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_c8.hex_95.Def_MultidimBFM_XOSGen
open MultidimBFM Finset
private abbrev I := Fin 3
private abbrev F := Finset I
private def a : I → ℝ := ![2,-1,2]
private def b : I → ℝ := ![-1,2,2]
private noncomputable def v (S : F) := max (∑ i ∈ S, a i) (∑ i ∈ S, b i)
private theorem hv : IsValuation v := by
  refine ⟨by simp [v], ?_⟩
  intro S
  have hn : 0 ≤ ∑ i ∈ S, (a i + b i) := by
    apply sum_nonneg
    intro i _
    fin_cases i <;> norm_num [a,b,Matrix.cons_val_succ]
  rw [sum_add_distrib] at hn
  unfold v
  exact le_max_iff.mpr (by by_contra! h; linarith [h.1,h.2])
private theorem hx : CompDesignBFM.IsXOS v := by
  refine ⟨{a,b}, fun S => ?_⟩
  simp [v,IsGreatest,Set.insert_def, max_def]
  split_ifs <;> simp_all [upperBounds] <;> grind
private noncomputable def cost (i : I) (t : ℝ) (S : F) := if i ∈ S then t else 0
private def C (i : I) : Set (CostFn 3) := {c | c = cost i 0 ∨ c = cost i (3/4 : ℝ)}
private theorem hc : IsCostClass id C := by
  have H (i : I) (t : ℝ) (ht : 0 ≤ t) : IsCostFn id i (cost i t) := by
    refine ⟨by simp [G,cost],by simp [cost],?_⟩
    intro S T h
    simp only [cost]
    split_ifs <;> first | positivity | rfl | grind
  intro i c h
  rcases h with rfl|rfl <;> apply H <;> norm_num
private theorem gi (i : I) : G id i = {i} := by ext; simp [G]
private theorem tc (c : Profile 3 3) (h : InClass C c) (i : I) :
    totalCost id c {i} = c i {i} := by
  classical
  unfold totalCost
  rw [sum_eq_single i]
  · simp [gi]
  · intro j _ hn
    have hj := (hc j _ (h j)).2.1
    simpa [gi,Finset.inter_singleton_of_notMem (by simpa using hn : j ∉ ({i} : F))] using hj
  · simp
private theorem single (i : I) : v {i} = 2 := by
  fin_cases i <;> norm_num [v,a,b,Matrix.cons_val_succ]
private theorem cap (i : I) (c : Profile 3 3) (h : InClass C c) :
    vStar id v 1 c {i} = 2 := by
  classical
  have hcost : totalCost id c {i} ≤ 1 := by
    rw [tc c h]
    rcases h i with H|H <;> rw [H] <;> norm_num [cost]
  let D := ({i} : F).powerset.filter (fun S => totalCost id c S ≤ 1)
  have hi : ({i} : F) ∈ D := by simp [D,hcost]
  unfold vStar
  change fmax D v = 2
  rw [fmax,dif_pos ⟨_,hi⟩]
  apply le_antisymm
  · apply sup'_le
    intro S hs
    have sub := mem_powerset.mp (mem_filter.mp hs).1
    rcases Finset.subset_singleton_iff.mp sub with rfl|rfl
    · norm_num [v]
    · exact (single i).le
  · simpa [single] using le_sup' v hi
private theorem opts (i : I) (c : Profile 3 3) (h : InClass C c) :
    optI id v 1 c i = 2 := by simpa [optI,gi,vStar] using cap i c h
private theorem two : IsSecondOptSel id C v 1 (fun _ => ((2 : I),({2} : F))) := by
  intro c h
  have fam (i : I) (S : F) (hs : InSecondOptFamily id v 1 c i S) : i = 2 ∧ S = {2} := by
    have H := hs.1
    rw [gi, Finset.subset_singleton_iff] at H
    by_cases hh : i = 2
    · subst i
      refine ⟨rfl, H.resolve_left ?_⟩
      intro he
      have := hs.2.1 0 (by decide)
      rw [he,opts _ _ h,hv.1] at this
      norm_num at this
    · have lt : i < 2 := (by decide : ∀ t : I, t ≠ 2 → t < 2) i hh
      have H' := hs.2.2 2 lt
      rw [opts _ _ h] at H'
      rcases H with rfl|rfl <;> norm_num [hv.1,single] at H'
  refine ⟨⟨by simp [gi],fun j _ => by simp [opts _ _ h,single],fun j hj => by exact False.elim ((by decide : ∀ t : I, ¬ 2 < t) j hj)⟩,?_,?_⟩
  · intro i S hs
    rw [(fam _ _ hs).2]
  · rintro ⟨i,hi⟩
    simpa using (fam _ _ hi).2.symm
private theorem pick : ∃ sel, IsXOSGenSel id C v 1 (1/2) sel := by
  classical
  have H (w : Split 3) (c : Profile 3 3) (hp : 0 < xosGenV1 id v 1 c w) :
      ∃ S, IsCDemandMax id v c (U2 id w) ((1/2)*xosGenV1 id v 1 c w / 1)
        ((1/2)*xosGenV1 id v 1 c w) S := by
    let D := (U2 id w).powerset.filter (fun S => v S ≤ (1/2)*xosGenV1 id v 1 c w)
    have he : ∅ ∈ D := by simp [D,hv.1,hp.le]
    obtain ⟨S,hs,hm⟩ := D.exists_max_image
      (fun T => v T - ((1/2)*xosGenV1 id v 1 c w / 1)*totalCost id c T) ⟨_,he⟩
    exact ⟨S,mem_powerset.mp (mem_filter.mp hs).1,(mem_filter.mp hs).2,
      fun T ht hv' => hm T (mem_filter.mpr ⟨mem_powerset.mpr ht,hv'⟩)⟩
  exact ⟨fun w c => if hp : 0 < xosGenV1 id v 1 c w then (H w c hp).choose else ∅,
    fun w c _ hp => by simpa [hp] using (H w c hp).choose_spec⟩
private def w : Split 3 := fun i => decide (i ≠ 2)
private abbrev pair : F := {0,1}
private noncomputable def zeroC : Profile 3 3 := fun i => cost i 0
private noncomputable def high (i : I) : Profile 3 3 := Function.update zeroC i (cost i (3/4))
private theorem zcls : InClass C zeroC := fun _ => Or.inl rfl
private theorem hcls (i : I) : InClass C (high i) := by
  intro j
  by_cases hj : j = i
  · subst j; exact Or.inr (by simp [high])
  · exact Or.inl (by simp [high,hj,zeroC])
private theorem price (c : Profile 3 3) (hc' : InClass C c) : xosGenV1 id v 1 c w = 2 := by
  have h : U1 id w = {2} := by decide
  simpa [xosGenV1,h] using cap 2 c hc'
private theorem choosePair (sel) (hs : IsXOSGenSel id C v 1 (1/2) sel) (c : Profile 3 3)
    (hc' : InClass C c) (hcost : totalCost id c pair < 1) : sel w c = pair := by
  have H := hs w c hc' (by rw [price c hc']; norm_num)
  have VP : v pair = 1 := by norm_num [v,a,b,Finset.sum_insert,Matrix.cons_val_succ]
  have U : U2 id w = pair := by decide
  obtain ⟨ha,hb,hd⟩ := H
  rw [U] at ha hd
  rw [price c hc'] at hb hd
  norm_num at hb hd
  have H' := hd pair (by rfl) VP.le
  rw [VP] at H'
  have cases' : ∀ S : F, S ⊆ pair → S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = pair := by decide
  rcases cases' _ ha with h|h|h|h
  · rw [h,hv.1] at H'
    have H0 : totalCost id c ∅ = 0 := by simp [totalCost,fun i => (hc i _ (hc' i)).2.1]
    rw [H0] at H'
    linarith
  · rw [h,single] at hb; norm_num at hb
  · rw [h,single] at hb; norm_num at hb
  · exact h

theorem solution : ¬ (∀ {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (B : ℝ) (hB : 0 < B)
    (sel : Split k → Profile n k → Finset (Fin n)) (hsel : IsXOSGenSel owner C v B (1 / 2) sel)
    (sel2 : Profile n k → Fin k × Finset (Fin n)) (hsel2 : IsSecondOptSel owner C v B sel2),
    ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
      (FinMixMech.ofRules (coinProb (128 / 145)) (xosGenAlloc owner v B sel sel2) pay).IsUniversallyBF
          owner C B ∧
      ∀ c, InClass C c →
        optBench owner v B c / 145 ≤
          (FinMixMech.ofRules (coinProb (128 / 145)) (xosGenAlloc owner v B sel sel2) pay).expValue v c) := by
  intro H
  obtain ⟨sel,hs⟩ := pick
  obtain ⟨pay,bf,_⟩ := H (by decide : 0 < 3) id C hc v hv hx 1 (by norm_num) sel hs _ two
  let M : DetMech 3 3 := ⟨xosGenAlloc id v 1 sel (fun _ => (2,{2})) (w,true), pay (w,true)⟩
  have mb : M.IsBF id C 1 := bf.2 (w,true) (by norm_num [coinProb,FinMixMech.ofRules])
  have al (c : Profile 3 3) (hc' : InClass C c) (hcost : totalCost id c pair < 1) :
      M.alloc c = pair := by simp [M,xosGenAlloc,price c hc',choosePair sel hs c hc' hcost]
  have HH (i : I) (hi : i ∈ pair) : 3/4 ≤ M.pay zeroC i := by
    have hcost : totalCost id (high i) pair < 1 := by
      unfold totalCost
      rw [sum_eq_single i]
      · norm_num [high,cost,gi,hi]
      · intro j _ hn
        simp [high,Function.update_of_ne hn,zeroC,cost]
      · simp
    have ir := mb.2.1 _ (hcls i) i
    have tr := mb.1 _ zcls i (cost i (3/4)) (Or.inr rfl)
    change M.utility id i (zeroC i) (high i) ≤ _ at tr
    unfold DetMech.utility at ir
    rw [al _ (hcls i) hcost] at ir
    simp [high,cost,gi,hi] at ir
    simp [DetMech.utility,zeroC,cost] at tr
    exact ir.trans tr
  have h0 := HH 0 (by decide)
  have h1 := HH 1 (by decide)
  have h2 := mb.2.1 _ zcls 2
  simp [DetMech.utility,zeroC,cost] at h2
  have bb := mb.2.2.2 _ zcls
  rw [Fin.sum_univ_three] at bb
  linarith
