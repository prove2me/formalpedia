-- Prove2me | solution 1 for MultidimBFM.section_7_result
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:25.034812+00:00
-- url     : https://prove2.me/submissions/9f615e39-99d5-40d4-9415-05d2a3aa67da

import Mathlib
import Definitions.hex_d1.hex_6a.Def_MultidimBFM_PlayerRespecting
open MultidimBFM

open Finset

private abbrev own4 : Fin 3 → Fin 3 := id
private abbrev w4 : Split 3 := ![true, true, false]
private noncomputable def wt4 : Fin 3 → ℝ := ![2, -1, 2]
private noncomputable def gross : Fin 3 → ℝ := ![2, 1, 8]
private noncomputable def v7 (S : Finset (Fin 3)) := ∑ i ∈ S, gross i
private noncomputable def v4 (S : Finset (Fin 3)) := max (v7 S / 4) (∑ i ∈ S, wt4 i)
private noncomputable def unitCost (i : Fin 3) (t : ℝ) : CostFn 3 :=
  fun S => if i ∈ S then t else 0
private noncomputable def c4 (i : Fin 3) : Set (CostFn 3) :=
  {f | ∃ t : ℝ, 0 ≤ t ∧ (t ≤ 1 ∧ (i = 2 → t = 0)) ∧ f = unitCost i t}
private noncomputable def free4 : Profile 3 3 := fun _ _ => 0
private noncomputable def paid4 (i : Fin 3) : Profile 3 3 :=
  Function.update free4 i (unitCost i (3 / 5))

private theorem grp4 (i : Fin 3) : G own4 i = {i} := by
  ext j
  simp [G, own4]

private theorem support_cover {n k : ℕ} (own : Fin n → Fin k) (g : CostFn n)
    (h : ∀ S, ∃ a : Fin n → ℝ, g S = ∑ i ∈ S, a i ∧ ∀ T, (∑ i ∈ T, a i) ≤ g T) :
    IsPRXOS own g := by
  classical
  intro S
  let F := prSubsets own S
  have hm : S ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _), Subset.refl _, fun _ => .inr rfl⟩
  rw [pfcOpt]
  apply IsLeast.csInf_eq
  constructor
  · let x := fun T => if T = S then (1 : ℝ) else 0
    refine ⟨x, ⟨fun T => by unfold x; split <;> norm_num, ?_, ?_⟩, ?_⟩
    · intro T hT
      exact if_neg (show T ≠ S by rintro rfl; exact hT hm)
    · intro e he
      change (∑ T ∈ F.filter (fun T => e ∈ T), x T) = 1
      simp [x, hm, he]
    · change (∑ T ∈ F, g T * x T) = _
      simp [x, mul_ite, hm]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, he, ha⟩ := h S
    change g S ≤ ∑ T ∈ F, g T * x T
    rw [he]
    calc
      _ = ∑ i ∈ S, ∑ T ∈ F, if i ∈ T then a i * x T else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter, ← mul_sum]
        exact (congrArg (a i * ·) (hx.2.2 i hi)).trans (mul_one _ ) |>.symm
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro T hT
        have hsub := mem_powerset.mp (mem_filter.mp hT).1
        have hEq : S.filter (fun i => i ∈ T) = T := by ext; simp; exact fun h => hsub h
        rw [← sum_filter, hEq, ← sum_mul]
        exact mul_le_mul_of_nonneg_right (ha T) (hx.1 T)

private theorem gross_nonneg (i : Fin 3) : 0 ≤ gross i := by fin_cases i <;> norm_num [gross]

private theorem val7 : IsValuation v7 :=
  ⟨by simp [v7], fun _ => sum_nonneg (fun i _ => gross_nonneg i)⟩

private theorem approx (S) : v7 S / 4 ≤ v4 S ∧ v4 S ≤ v7 S := by
  refine ⟨le_max_left _ _, max_le (by linarith [val7.2 S]) ?_⟩
  apply sum_le_sum
  intro i _
  fin_cases i <;> norm_num [gross, wt4]

private theorem val4 : IsValuation v4 := ⟨by simp [v4, v7], fun S =>
  (div_nonneg (val7.2 S) (by norm_num)).trans (approx S).1⟩

private theorem pr4 : IsPRXOS own4 v4 := by
  apply support_cover
  intro S
  rcases le_total (v7 S / 4) (∑ i ∈ S, wt4 i) with h | h
  · exact ⟨wt4, max_eq_right h, fun _ => le_max_right _ _⟩
  · refine ⟨fun i => gross i / 4, ?_, ?_⟩
    · rw [v4, max_eq_left h, ← sum_div]; rfl
    · intro T; rw [← sum_div]; exact (approx T).1

private theorem class4 : IsCostClass own4 c4 := by
  rintro i _ ⟨t, ht, _, rfl⟩
  refine ⟨fun S => ?_, by simp [unitCost], ?_⟩
  · simp [grp4, unitCost]
  · intro S T hst
    by_cases hi : i ∈ S
    · simp [unitCost, hi, hst hi]
    · simp only [unitCost, if_neg hi]; split <;> first | exact ht | exact le_rfl

private theorem inFree : InClass c4 free4 := by
  intro i
  exact ⟨0, le_rfl, ⟨zero_le_one, fun _ => rfl⟩, by funext S; simp [free4, unitCost]⟩

private theorem inUnit (i : Fin 3) (hi : i ≠ 2) : unitCost i (3 / 5) ∈ c4 i :=
  ⟨3 / 5, by norm_num, ⟨by norm_num, fun h => (hi h).elim⟩, rfl⟩

private theorem inPaid (i : Fin 3) (hin : i ≠ 2) : InClass c4 (paid4 i) := by
  intro j
  by_cases hj : j = i
  · subst j; simpa [paid4] using inUnit i hin
  · simpa [paid4, hj] using inFree j

private theorem charge4 (i : Fin 3) (hin : i ≠ 2) (S) : totalCost own4 (paid4 i) S = unitCost i (3 / 5) S := by
  rw [totalCost, sum_eq_single i]
  · rw [(class4 i _ (inPaid i hin i)).1 S |>.symm]
    simp [paid4]
  · intro j _ hj
    simp [paid4, hj, free4]
  · simp

private theorem zero2 (c : Profile 3 3) (hc : InClass c4 c) : totalCost own4 c {2} = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : i = 2
  · subst i
    obtain ⟨t, _, ht, he⟩ := hc 2
    rw [he, ht.2 rfl]
    simp [unitCost]
  · rw [grp4, singleton_inter, if_neg (by simpa using Ne.symm hi)]
    exact (class4 i _ (hc i)).2.1

private theorem price7 (c : Profile 3 3) (hc : InClass c4 c) : xosGenV1 own4 v7 1 c w4 = 8 := by
  have hu : U1 own4 w4 = {2} := by decide
  rw [xosGenV1, vStar, hu]
  let F := ({2} : Finset (Fin 3)).powerset.filter (fun S => totalCost own4 c S ≤ 1)
  have hm : ({2} : Finset (Fin 3)) ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _), (zero2 c hc).trans_le zero_le_one⟩
  rw [fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
  have he : v7 {2} = 8 := by rw [v7, sum_singleton]; rfl
  apply le_antisymm
  · apply sup'_le
    intro S hS
    rcases subset_singleton_iff.mp (mem_powerset.mp (mem_filter.mp hS).1) with rfl | rfl
    · rw [val7.1]; norm_num
    · exact he.le
  · exact he.symm.trans_le (le_sup' v7 hm)

private def second7 : Profile 3 3 → Fin 3 × Finset (Fin 3) := fun _ => (2,{2})

private theorem secondOK : IsSecondOptSel own4 c4 v7 1 second7 := by
  intro c hc
  have ho : optI own4 v7 1 c 2 = 8 := by
    have hu : U1 own4 w4 = G own4 2 := by decide
    simpa only [optI, xosGenV1, vStar, hu] using price7 c hc
  have ge (i) : optI own4 v7 1 c i ≤ v7 {2} := by
    have hle : v7 {i} ≤ v7 {2} := by
      have hh : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases hh i with rfl | rfl | rfl <;> simp only [v7, sum_singleton] <;>
        norm_num [show gross 0 = 2 by rfl, show gross 1 = 1 by rfl, show gross 2 = 8 by rfl]
    rw [optI, grp4, fmax]
    split
    · apply sup'_le
      intro S hS
      rcases subset_singleton_iff.mp (mem_powerset.mp (mem_filter.mp hS).1) with rfl | rfl
      · rw [val7.1]; exact val7.2 _
      · exact hle
    · exact val7.2 _
  refine ⟨⟨by simp [second7, grp4], fun j _ => ge j, fun j hj => ?_⟩, ?_, ?_⟩
  · change (2 : Fin 3) < j at hj
    omega
  · intro i S _
    change totalCost own4 c {2} ≤ _
    rw [zero2 c hc]
    apply sum_nonneg
    intro j _
    have h := class4 j _ (hc j)
    exact h.2.1.symm.trans_le (h.2.2 _ _ (empty_subset _))
  · rintro ⟨i, hi⟩
    have h1 : 0 < optI own4 v7 1 c 2 := by linarith
    have h0 : 0 < optI own4 v7 1 c 0 := by
      have hb : totalCost own4 c {0} ≤ 1 := by
        rw [totalCost, sum_eq_single (0 : Fin 3)]
        · obtain ⟨t, _, ht, he⟩ := hc 0
          simpa [he, grp4, unitCost] using ht.1
        · intro j _ hj
          rw [grp4, singleton_inter, if_neg (by simpa using Ne.symm hj)]
          exact (class4 j _ (hc j)).2.1
        · simp
      let F := (G own4 0).powerset.filter fun S => totalCost own4 c S ≤ 1
      have hm : ({0} : Finset (Fin 3)) ∈ F := mem_filter.mpr ⟨by simp [grp4], hb⟩
      rw [optI, fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
      exact lt_of_lt_of_le (by norm_num [v7, gross] : 0 < v7 {0}) (le_sup' _ hm)
    by_cases hei : i = 2
    · subst i
      have hzero := hi.2.1 0 (by decide)
      rw [val7.1] at hzero
      linarith
    · have hle := hi.2.2 2 (by omega)
      rw [val7.1] at hle
      linarith

private theorem select4 : ∃ sel, IsSec7Sel own4 c4 v7 1 (1 / 2) 4 v4 sel := by
  classical
  let t := fun w c => (1 / 2) * xosGenV1 own4 v7 1 c w / 4
  have ex (w : Split 3) (c : Profile 3 3) : ∃ S, InClass c4 c → 0 < xosGenV1 own4 v7 1 c w →
      IsCDemandMax own4 v4 c (U2 own4 w) (t w c / 1) (t w c) S := by
    by_cases ht : 0 < xosGenV1 own4 v7 1 c w
    · let F := (U2 own4 w).powerset.filter (fun S => v4 S ≤ t w c)
      have hn : F.Nonempty := ⟨∅, mem_filter.mpr
        ⟨mem_powerset.mpr (empty_subset _), val4.1.trans_le (by unfold t; positivity)⟩⟩
      obtain ⟨S, hS, hs⟩ := exists_max_image F
        (fun R => v4 R - t w c / 1 * totalCost own4 c R) hn
      have h := mem_filter.mp hS
      exact ⟨S, fun _ _ => ⟨mem_powerset.mp h.1, h.2,
        fun R hr hv => hs R (mem_filter.mpr ⟨mem_powerset.mpr hr, hv⟩)⟩⟩
    · exact ⟨∅, fun _ h => False.elim (ht h)⟩
  choose sel hs using ex
  refine ⟨sel, fun w c hc ht => ?_⟩
  have hh := hs w c hc ht
  dsimp [t] at hh
  simpa only [mul_one, div_one] using hh

private theorem win4 (sel : Split 3 → Profile 3 3 → Finset (Fin 3))
    (hs : IsSec7Sel own4 c4 v7 1 (1 / 2) 4 v4 sel) (c : Profile 3 3) (hc : InClass c4 c)
    (h2 : totalCost own4 c {0,1} = 3 / 5)
    (h3 : ∀ S, 0 ≤ totalCost own4 c S) :
    xosGenAlloc own4 v7 1 sel second7 (w4, true) c = {0,1} := by
  have hlevel := price7 c hc
  have hx := hs w4 c hc (by rw [hlevel]; norm_num)
  have hu : U2 own4 w4 = {0,1} := by decide
  have hp : v4 {0,1} = 1 := by norm_num [v4, v7, gross, wt4]
  have hbig : v4 {0} = 2 := by norm_num [v4, v7, gross, wt4]
  have hsmall : v4 {1} = 1 / 4 := by norm_num [v4, v7, gross, wt4]
  rw [hlevel, hu] at hx
  obtain ⟨hsub, hb, hopt⟩ := hx
  specialize hopt {0,1} (Subset.refl _) (by rw [hp]; norm_num)
  have hpos : 1 / 4 < v4 (sel w4 c) := by linarith [h3 (sel w4 c)]
  have hcases : ∀ S : Finset (Fin 3), S ⊆ {0,1} → S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0,1} := by decide
  simp only [xosGenAlloc, if_true, hlevel, if_pos (show (0 : ℝ) < 8 by norm_num)]
  rcases hcases _ hsub with he | he | he | he
  · rw [he, val4.1] at hpos; norm_num at hpos
  · rw [he, hbig] at hb; norm_num at hb
  · rw [he, hsmall] at hpos; norm_num at hpos
  · exact he

private theorem impossible4 (p : ℝ) (hp : 0 < p) (sel : Split 3 → Profile 3 3 → Finset (Fin 3))
    (hs : IsSec7Sel own4 c4 v7 1 (1 / 2) 4 v4 sel)
    (pay : Split 3 × Bool → Profile 3 3 → Fin 3 → ℝ)
    (hg : (FinMixMech.ofRules (coinProb p) (xosGenAlloc own4 v7 1 sel second7) pay).IsUniversallyBF
      own4 c4 1) : False := by
  let M := (FinMixMech.ofRules (coinProb p) (xosGenAlloc own4 v7 1 sel second7) pay).mech (w4, true)
  have hM : M.IsBF own4 c4 1 := hg.2 (w4, true) (by simp [FinMixMech.ofRules, coinProb, hp])
  have lower (i : Fin 3) (hi : i ∈ ({0,1} : Finset (Fin 3))) : 3 / 5 ≤ M.pay free4 i := by
    have hin : i ≠ 2 := by rintro rfl; revert hi; decide
    have ha : M.alloc (paid4 i) = {0,1} := by
      refine win4 sel hs (paid4 i) (inPaid i hin) ?_ ?_
      · rw [charge4 i hin, unitCost, if_pos hi]
      · intro S; rw [charge4 i hin, unitCost]; split <;> norm_num
    have hir := hM.2.1 (paid4 i) (inPaid i hin) i
    have htr := hM.1 free4 inFree i _ (inUnit i hin)
    change M.utility own4 i (free4 i) (paid4 i) ≤ M.utility own4 i (free4 i) free4 at htr
    have hh : paid4 i i = unitCost i (3 / 5) := Function.update_self _ _ _
    simp only [DetMech.utility, ha, hh, unitCost, mem_inter, grp4, hi, mem_singleton,
      and_self, if_true, free4, sub_zero] at hir htr
    linarith
  have hnn (i : Fin 3) : 0 ≤ M.pay free4 i := by
    have h := hM.2.1 free4 inFree i
    simpa [DetMech.utility, free4] using h
  have hb := hM.2.2.2 free4 inFree
  rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide] at hb
  simp [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide] at hb
  linarith [lower 0 (by simp), lower 1 (by simp), hnn 2]

theorem solution : ¬ ((∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → IsMonotone v →
      IsSubadditive v → ∀ (γ : ℝ), 1 ≤ γ → ∀ (vprx : Finset (Fin n) → ℝ),
      (∀ S, 0 ≤ vprx S) → IsPRXOS owner vprx → (∀ S, v S / γ ≤ vprx S ∧ vprx S ≤ v S) →
      ∀ (B : ℝ), 0 < B →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsSec7Sel owner C v B (1 / 2) γ vprx sel →
      ∀ (sel2 : Profile n k → Fin k × Finset (Fin n)), IsSecondOptSel owner C v B sel2 →
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (128 * γ / (144 * γ + 1))) (xosGenAlloc owner v B sel sel2)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / (144 * γ + 1) ≤
            (FinMixMech.ofRules (coinProb (128 * γ / (144 * γ + 1)))
              (xosGenAlloc owner v B sel sel2) pay).expValue v c) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ),
      IsValuation v → IsMonotone v → IsSubadditive v → ∀ (B : ℝ), 0 < B →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)),
        IsSec7Sel owner C v B (1 / 2) (pfcGamma owner v) (gPrxos owner v) sel →
      ∀ (sel2 : Profile n k → Fin k × Finset (Fin n)), IsSecondOptSel owner C v B sel2 →
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (128 * pfcGamma owner v / (144 * pfcGamma owner v + 1)))
            (xosGenAlloc owner v B sel sel2) pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c ≤ Cst * (1 + Real.log k) *
            (FinMixMech.ofRules (coinProb (128 * pfcGamma owner v / (144 * pfcGamma owner v + 1)))
              (xosGenAlloc owner v B sel sel2) pay).expValue v c)) := by
  intro h
  obtain ⟨sel, hs⟩ := select4
  have hm : IsMonotone v7 := fun _ _ hst => sum_le_sum_of_subset_of_nonneg hst
    (fun i _ _ => gross_nonneg i)
  have hsub : IsSubadditive v7 := by
    intro S T
    have he : (∑ i ∈ S ∪ T, gross i) + ∑ i ∈ S ∩ T, gross i =
        (∑ i ∈ S, gross i) + ∑ i ∈ T, gross i := sum_union_inter
    have hn := val7.2 (S ∩ T)
    unfold v7 at hn ⊢
    linarith
  obtain ⟨pay, hg, _⟩ := h.1 (by decide : 0 < 3) own4 c4 class4 v7 val7 hm hsub 4
    (by norm_num) v4 val4.2 pr4 approx 1 one_pos sel hs second7 secondOK
  exact impossible4 (128 * 4 / (144 * 4 + 1)) (by norm_num) sel hs pay hg
