-- Prove2me | solution 1 for CycleCanceling.MinMean.Supplement.cancelTighten_bounds
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:00.242806+00:00
-- url     : https://prove2.me/submissions/fa0de729-57a0-4914-85d5-3357bb1b1a20

import Mathlib
import Definitions.hex_b2.hex_09.Def_CycleCanceling_MinMean_Supplement_CancelTighten

open CycleCanceling
open CycleCanceling.MinMean
open CycleCanceling.MinMean.Supplement

/-- Theorem 4.1, pp. 880–881, in both cost regimes: the first clause has no
integrality restriction or initial-price restriction; only the second does. -/
theorem solution
    {V : Type*} [Fintype V] [DecidableEq V] (N : CircNetwork V)
    (hn : 2 ≤ Fintype.card V) (hm : Fintype.card V ≤ N.E.card) :
    (∀ (p : V → ℝ) (H : ℕ → V → V → ℝ) (K : ℕ),
      IsAdmissibleRun N p H K → K ≤ N.E.card) ∧
    ((∀ v w, (v, w) ∈ N.E → ∃ z : ℤ, N.c v w = (z : ℝ)) →
      ∀ (C : ℕ), (∀ v w, (v, w) ∈ N.E → |N.c v w| ≤ (C : ℝ)) →
      ∀ (F : ℕ → V → V → ℝ) (P : ℕ → V → ℝ) (T : ℕ),
        IsCancelTightenRun N F P T →
        if C = 0 then T = 0 else
          (T : ℝ) ≤ (Fintype.card V : ℝ) *
            Real.log ((Fintype.card V : ℝ) * (C : ℝ)) + 1) := by
              classical
              have hrev (p : V → ℝ) (v w : V) (h : (v,w) ∈ N.E) :
                  reducedCost N p w v = -reducedCost N p v w := by
                dsimp [reducedCost]
                have := N.cost_antisymm v w h
                linarith
              have hmin (r : V × V → ℝ) (a : V × V) (l : List (V × V))
                  (ha : 0 < r a) (hl : ∀ b ∈ l, 0 < r b) :
                  0 < l.foldr (fun b d => min (r b) d) (r a) ∧
                  l.foldr (fun b d => min (r b) d) (r a) ≤ r a ∧
                  (∀ b ∈ l, l.foldr (fun b d => min (r b) d) (r a) ≤ r b) ∧
                  ∃ b ∈ a :: l, l.foldr (fun b d => min (r b) d) (r a) = r b := by
                induction l with
                | nil => simp [ha]
                | cons b l ih =>
                  obtain ⟨hpos, hle, hall, c, hc, heq⟩ := ih (fun c hc => hl c (by simp [hc]))
                  simp only [List.foldr_cons]
                  refine ⟨lt_min (hl b (by simp)) hpos, (min_le_right _ _).trans hle, ?_, ?_⟩
                  · intro c hc
                    rcases List.mem_cons.mp hc with rfl | hc
                    · exact min_le_left _ _
                    · exact (min_le_right _ _).trans (hall c hc)
                  · by_cases hb : r b ≤ l.foldr (fun b d => min (r b) d) (r a)
                    · exact ⟨b, by simp, min_eq_left hb⟩
                    · refine ⟨c, ?_, (min_eq_right (le_of_not_ge hb)).trans heq⟩
                      simp only [List.mem_cons] at hc ⊢
                      tauto
              have hcap (f : V → V → ℝ) (Γ : List V) (hr : IsResidualCycle N f Γ) :
                  0 < cycleCap N f Γ ∧
                  (∀ a ∈ cycleArcs Γ, cycleCap N f Γ ≤ resCap N f a.1 a.2) ∧
                  ∃ a ∈ cycleArcs Γ, cycleCap N f Γ = resCap N f a.1 a.2 := by
                have hne : cycleArcs Γ ≠ [] := by
                  intro h
                  have := congrArg List.length h
                  simp [cycleArcs] at this
                  exact hr.1 this
                cases he : cycleArcs Γ with
                | nil => exact (hne he).elim
                | cons a l =>
                  have hh := hmin (fun a => resCap N f a.1 a.2) a l
                    (hr.2.2 a (by simp [he]) |>.2)
                    (fun b hb => (hr.2.2 b (by simp [he, hb])).2)
                  simp only [cycleCap, he]
                  exact ⟨hh.1, fun b hb => by
                    rcases List.mem_cons.mp hb with rfl | hb
                    · exact hh.2.1
                    · exact hh.2.2.1 b hb, hh.2.2.2⟩
              have hstep (p : V → ℝ) (f g : V → V → ℝ)
                  (hs : IsAdmissibleStep N p f g) :
                  admissibleArcs N g p ⊂ admissibleArcs N f p := by
                obtain ⟨Γ, hc, rfl⟩ := hs
                obtain ⟨hd, hle, a, ha, heq⟩ := hcap f Γ hc.1
                have hz (v w : V) (h : (v,w) ∈ N.E) (hneg : reducedCost N p v w < 0) :
                    (cycleArcs Γ).count (w,v) = 0 := by
                  apply List.count_eq_zero.mpr
                  intro hh
                  have := hc.2 (w,v) hh
                  rw [hrev p v w h] at this
                  linarith
                have hsub : admissibleArcs N (cancel N f Γ) p ⊆ admissibleArcs N f p := by
                  intro b hb
                  simp only [admissibleArcs, Finset.mem_filter] at hb ⊢
                  refine ⟨hb.1, ?_, hb.2.2⟩
                  have hzero := hz b.1 b.2 hb.1 hb.2.2
                  have hcount : 0 ≤ ((cycleArcs Γ).count b : ℝ) := Nat.cast_nonneg _
                  dsimp [resCap, cancel] at hb ⊢
                  simp only [hzero, Nat.cast_zero, mul_zero, sub_zero] at hb
                  nlinarith [mul_nonneg hd.le hcount]
                apply Finset.ssubset_iff_subset_ne.mpr
                refine ⟨hsub, ?_⟩
                intro he
                have hmem : a ∈ admissibleArcs N f p := by
                  simp only [admissibleArcs, Finset.mem_filter]
                  exact ⟨(hc.1.2.2 a ha).1, (hc.1.2.2 a ha).2, hc.2 a ha⟩
                have hg : a ∈ admissibleArcs N (cancel N f Γ) p := he.symm ▸ hmem
                simp only [admissibleArcs, Finset.mem_filter] at hg
                have hzero := hz a.1 a.2 hg.1 hg.2.2
                have hcnt : (1 : ℝ) ≤ ((cycleArcs Γ).count a : ℝ) := by
                  exact_mod_cast (List.count_pos_iff.mpr ha)
                dsimp [resCap, cancel] at hg heq
                simp only [hzero, Nat.cast_zero, mul_zero, sub_zero] at hg
                nlinarith [mul_le_mul_of_nonneg_left hcnt hd.le]
              have hrunbound : ∀ (p : V → ℝ) (H : ℕ → V → V → ℝ) (K : ℕ),
                  IsAdmissibleRun N p H K → K ≤ N.E.card := by
                intro p H K hr
                have hh : ∀ k, k ≤ K → (admissibleArcs N (H k) p).card + k ≤
                    (admissibleArcs N (H 0) p).card := by
                  intro k
                  induction k with
                  | zero => simp
                  | succ k ih =>
                    intro hk
                    have hi := ih (by omega)
                    have hs := Finset.card_lt_card (hstep p (H k) (H (k+1)) (hr.2 k (by omega)))
                    omega
                have := hh K le_rfl
                have hf : (admissibleArcs N (H 0) p).card ≤ N.E.card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
                omega
              have hpair0 (f : V → V → ℝ) (p : V → ℝ) : 0 ≤ pairError N f p := by
                exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
              have hpairarc (f : V → V → ℝ) (p : V → ℝ) (v w : V)
                  (he : (v,w) ∈ N.E) (hr : 0 < resCap N f v w) :
                  -reducedCost N p v w ≤ pairError N f p := by
                apply Finset.le_max'
                apply Finset.mem_insert_of_mem
                exact Finset.mem_image.mpr ⟨(v,w), Finset.mem_filter.mpr ⟨he, hr⟩, rfl⟩
              have hpairle (f : V → V → ℝ) (p : V → ℝ) (e : ℝ) (he : 0 ≤ e)
                  (hb : ∀ v w, (v,w) ∈ N.E → 0 < resCap N f v w → -reducedCost N p v w ≤ e) :
                  pairError N f p ≤ e := by
                apply Finset.max'_le
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx
                · exact he
                · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                  exact hb a.1 a.2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
              have herrstep (p : V → ℝ) (f g : V → V → ℝ)
                  (hs : IsAdmissibleStep N p f g) : pairError N g p ≤ pairError N f p := by
                apply hpairle g p _ (hpair0 f p)
                intro v w he hr
                by_cases hc : reducedCost N p v w < 0
                · have hh : (v,w) ∈ admissibleArcs N g p := Finset.mem_filter.mpr ⟨he, hr, hc⟩
                  have hh' := (hstep p f g hs).subset hh
                  exact hpairarc f p v w he (Finset.mem_filter.mp hh').2.1
                · have := hpair0 f p
                  linarith
              have hrunerror (p : V → ℝ) (H : ℕ → V → V → ℝ) (K : ℕ)
                  (hr : IsAdmissibleRun N p H K) :
                  pairError N (H K) p ≤ pairError N (H 0) p := by
                have hh : ∀ k, k ≤ K → pairError N (H k) p ≤ pairError N (H 0) p := by
                  intro k
                  induction k with
                  | zero => exact fun _ => le_rfl
                  | succ k ih =>
                    intro hk
                    exact (herrstep p _ _ (hr.2 k (by omega))).trans (ih (by omega))
                exact hh K le_rfl
              have hedgesum (h : V × V → ℝ) : (∑ a ∈ N.E, h a) =
                  ∑ v : V, ∑ w ∈ Finset.univ.filter (fun w => (v,w) ∈ N.E), h (v,w) := by
                apply Finset.sum_finset_product
                simp
              have hswap (h : V × V → ℝ) : (∑ a ∈ N.E, h a) = ∑ a ∈ N.E, h a.swap := by
                apply Finset.sum_bij (fun a _ => a.swap)
                · intro a ha
                  exact (N.symm a.1 a.2).mp ha
                · intro a ha b hb he
                  exact Prod.swap_injective he
                · intro b hb
                  exact ⟨b.swap, (N.symm b.1 b.2).mp hb, by simp⟩
                · intro a ha
                  simp
              have hcol (f : V → V → ℝ) (hf : IsCirculation N f) (p : V → ℝ) :
                  (∑ a ∈ N.E, p a.2 * f a.1 a.2) = 0 := by
                rw [hswap, hedgesum]
                apply Finset.sum_eq_zero
                intro w hw
                change (∑ v ∈ Finset.univ.filter (fun v => (w,v) ∈ N.E), p w * f v w) = 0
                rw [← Finset.mul_sum, hf.2.2 w, mul_zero]
              have hrow (f : V → V → ℝ) (hf : IsCirculation N f) (p : V → ℝ) :
                  (∑ a ∈ N.E, p a.1 * f a.1 a.2) = 0 := by
                calc
                  _ = ∑ a ∈ N.E, -(p a.1 * f a.2 a.1) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    rw [hf.2.1 a.1 a.2 ha]
                    ring
                  _ = -(∑ a ∈ N.E, p a.1 * f a.2 a.1) := Finset.sum_neg_distrib _
                  _ = 0 := by
                    rw [hswap]
                    change -(∑ a ∈ N.E, p a.2 * f a.1 a.2) = 0
                    rw [hcol f hf p, neg_zero]
              have hdual (f : V → V → ℝ) (hf : IsCirculation N f) (p : V → ℝ)
                  (hp : ∀ v w, (v,w) ∈ N.E → 0 < resCap N f v w → 0 ≤ reducedCost N p v w) :
                  IsMinCost N f := by
                refine ⟨hf, ?_⟩
                intro g hg
                have hnonneg : 0 ≤ ∑ a ∈ N.E, reducedCost N p a.1 a.2 * (g a.1 a.2 - f a.1 a.2) := by
                  apply Finset.sum_nonneg
                  intro a ha
                  by_cases hd : f a.1 a.2 < g a.1 a.2
                  · have hr : 0 < resCap N f a.1 a.2 := by
                      dsimp [resCap]
                      linarith [hg.1 a.1 a.2 ha]
                    exact mul_nonneg (hp a.1 a.2 ha hr) (by linarith)
                  · by_cases heq : g a.1 a.2 = f a.1 a.2
                    · simp [heq]
                    · have hlt : g a.1 a.2 < f a.1 a.2 := lt_of_le_of_ne (le_of_not_gt hd) heq
                      have har := (N.symm a.1 a.2).mp ha
                      have hfr := hf.2.1 a.1 a.2 ha
                      have hgr := hg.2.1 a.1 a.2 ha
                      have hr : 0 < resCap N f a.2 a.1 := by
                        dsimp [resCap]
                        linarith [hg.1 a.2 a.1 har]
                      have hrc := hp a.2 a.1 har hr
                      rw [hrev p a.1 a.2 ha] at hrc
                      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
                have heq : (∑ a ∈ N.E, reducedCost N p a.1 a.2 * (g a.1 a.2 - f a.1 a.2)) =
                    (∑ a ∈ N.E, N.c a.1 a.2 * g a.1 a.2) - ∑ a ∈ N.E, N.c a.1 a.2 * f a.1 a.2 := by
                  simp only [reducedCost, add_mul, sub_mul, mul_sub, Finset.sum_sub_distrib,
                    Finset.sum_add_distrib, hcol g hg p, hcol f hf p, hrow g hg p, hrow f hf p]
                  ring
                rw [heq] at hnonneg
                dsimp [cost]
                linarith
              refine ⟨hrunbound, ?_⟩
              intro hint C hC F P T hr
              have hround (p : V → ℝ) (e : ℝ) (he : 0 ≤ e)
                  (hsmall : (Fintype.card V : ℝ) * e < 1) :
                  ∃ q : V → ℝ, ∀ v w, (v,w) ∈ N.E → -e ≤ reducedCost N p v w →
                    0 ≤ reducedCost N q v w := by
                let B : V → Set UnitAddCircle := fun v =>
                  Metric.closedBall (((e / 2 : ℝ) : UnitAddCircle) - ((p v : ℝ) : UnitAddCircle)) (e / 2)
                have hmeasure : MeasureTheory.volume (⋃ v, B v) ≤
                    ENNReal.ofReal ((Fintype.card V : ℝ) * e) := by
                  calc
                    _ ≤ ∑ v : V, MeasureTheory.volume (B v) :=
                      MeasureTheory.measure_iUnion_fintype_le _ _
                    _ ≤ ∑ _v : V, ENNReal.ofReal e := by
                      apply Finset.sum_le_sum
                      intro v hv
                      dsimp only [B]
                      rw [AddCircle.volume_closedBall]
                      apply ENNReal.ofReal_le_ofReal
                      exact (min_le_right _ _).trans (by linarith)
                    _ = _ := by simp [nsmul_eq_mul]
                have hne : (⋃ v, B v) ≠ Set.univ := by
                  intro hh
                  rw [hh, UnitAddCircle.measure_univ] at hmeasure
                  exact (not_le_of_gt (ENNReal.ofReal_lt_one.mpr hsmall)) hmeasure
                have hex : ∃ θ, θ ∉ ⋃ v, B v := by
                  by_contra hh
                  push Not at hh
                  exact hne (Set.eq_univ_of_forall hh)
                obtain ⟨θ, hθ⟩ := hex
                obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
                have hfract : ∀ v, e < Int.fract (p v + x) := by
                  intro v
                  by_contra hh
                  have hh' : Int.fract (p v + x) ≤ e := le_of_not_gt hh
                  apply hθ
                  apply Set.mem_iUnion.mpr
                  refine ⟨v, ?_⟩
                  change dist (x : UnitAddCircle) (((e / 2 : ℝ) : UnitAddCircle) - (p v : UnitAddCircle)) ≤ e / 2
                  have heq : (x : UnitAddCircle) - (((e / 2 : ℝ) : UnitAddCircle) - (p v : UnitAddCircle)) =
                      ((Int.fract (p v + x) - e / 2 : ℝ) : UnitAddCircle) := by
                    rw [AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_add]
                    abel
                  rw [dist_eq_norm, heq]
                  apply (QuotientAddGroup.norm_mk_le_norm).trans
                  rw [Real.norm_eq_abs, abs_le]
                  constructor <;> linarith [Int.fract_nonneg (p v + x)]
                refine ⟨fun v => (⌊p v + x⌋ : ℤ), ?_⟩
                intro v w hvw hcost
                obtain ⟨z, hz⟩ := hint v w hvw
                have hi : (-1 : ℝ) < (z : ℝ) + (⌊p v + x⌋ : ℤ) - (⌊p w + x⌋ : ℤ) := by
                  have hfv := Int.fract_lt_one (p v + x)
                  have hfw := hfract w
                  change p v + x - (⌊p v + x⌋ : ℝ) < 1 at hfv
                  change e < p w + x - (⌊p w + x⌋ : ℝ) at hfw
                  change -e ≤ N.c v w + p v - p w at hcost
                  rw [hz] at hcost
                  linarith
                have hint' : (-1 : ℤ) < z + ⌊p v + x⌋ - ⌊p w + x⌋ := by exact_mod_cast hi
                have hint'' : (0 : ℤ) ≤ z + ⌊p v + x⌋ - ⌊p w + x⌋ := by omega
                dsimp [reducedCost]
                rw [hz]
                exact_mod_cast hint''
              have hnR : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
              have hnpos : (0 : ℝ) < Fintype.card V := by linarith
              have hratio : 0 ≤ 1 - 1 / (Fintype.card V : ℝ) := by
                have : 1 / (Fintype.card V : ℝ) ≤ 1 := (div_le_one hnpos).mpr (by linarith)
                linarith
              have hinitial : pairError N (F 0) (P 0) ≤ (C : ℝ) := by
                apply hpairle _ _ _ (Nat.cast_nonneg C)
                intro v w he hres
                rw [hr.2.1]
                dsimp [reducedCost]
                have hh := (abs_le.mp (hC v w he)).1
                simp only [add_zero, sub_zero]
                linarith
              have hthreshold (f : V → V → ℝ) (p : V → ℝ) (hf : IsCirculation N f)
                  (hnot : ¬ IsMinCost N f) : 1 ≤ (Fintype.card V : ℝ) * pairError N f p := by
                by_contra hh
                have hsmall : (Fintype.card V : ℝ) * pairError N f p < 1 := lt_of_not_ge hh
                obtain ⟨q, hq⟩ := hround p (pairError N f p) (hpair0 f p) hsmall
                apply hnot
                apply hdual f hf q
                intro v w he hres
                apply hq v w he
                linarith [hpairarc f p v w he hres]
              have hphase (t : ℕ) (ht : t < T) :
                  pairError N (F (t+1)) (P (t+1)) ≤
                    (1 - 1 / (Fintype.card V : ℝ)) * pairError N (F t) (P t) := by
                obtain ⟨hnot, K, H, hH0, hHrun, hHK, hacyc, htight⟩ := hr.2.2 t ht
                have he := hrunerror (P t) H K hHrun
                rw [hH0, hHK] at he
                exact htight.trans (mul_le_mul_of_nonneg_left he hratio)
              have hcircs (t : ℕ) (ht : t < T) : IsCirculation N (F t) := by
                obtain ⟨hnot, K, H, hH0, hHrun, hHK, hacyc, htight⟩ := hr.2.2 t ht
                rw [← hH0]
                exact hHrun.1
              have herrors : ∀ t, t ≤ T → pairError N (F t) (P t) ≤
                  (1 - 1 / (Fintype.card V : ℝ)) ^ t * (C : ℝ) := by
                intro t
                induction t with
                | zero => simpa using hinitial
                | succ t ih =>
                  intro ht
                  calc
                    _ ≤ (1 - 1 / (Fintype.card V : ℝ)) * pairError N (F t) (P t) :=
                      hphase t (by omega)
                    _ ≤ (1 - 1 / (Fintype.card V : ℝ)) *
                        ((1 - 1 / (Fintype.card V : ℝ)) ^ t * (C : ℝ)) :=
                      mul_le_mul_of_nonneg_left (ih (by omega)) hratio
                    _ = _ := by rw [pow_succ]; ring
              split_ifs with hC0
              · subst C
                by_contra hT
                have ht := hthreshold (F 0) (P 0) hr.1 (hr.2.2 0 (by omega)).1
                have : pairError N (F 0) (P 0) ≤ 0 := by simpa using hinitial
                have := mul_nonpos_of_nonneg_of_nonpos hnpos.le this
                linarith
              · have hCpos : (0 : ℝ) < C := by exact_mod_cast (Nat.pos_of_ne_zero hC0)
                by_cases hT : T = 0
                · subst T
                  have hnc : 1 ≤ (Fintype.card V : ℝ) * (C : ℝ) := by
                    have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hC0)
                    nlinarith
                  have hl := Real.log_nonneg hnc
                  simp only [Nat.cast_zero]
                  positivity
                · let k := T - 1
                  have hk : k < T := by dsimp [k]; omega
                  have hkT : (T : ℝ) = (k : ℝ) + 1 := by
                    have : T = k + 1 := by dsimp [k]; omega
                    exact_mod_cast this
                  have hlow := hthreshold (F k) (P k) (hcircs k hk) (hr.2.2 k hk).1
                  have hu := herrors k (by omega)
                  have hexp : (1 - 1 / (Fintype.card V : ℝ)) ^ k ≤
                      Real.exp (-(k : ℝ) / (Fintype.card V : ℝ)) := by
                    have hbase : 1 - 1 / (Fintype.card V : ℝ) ≤
                        Real.exp (-1 / (Fintype.card V : ℝ)) := by
                      convert Real.add_one_le_exp (-1 / (Fintype.card V : ℝ)) using 1 <;> ring
                    calc
                      _ ≤ (Real.exp (-1 / (Fintype.card V : ℝ))) ^ k :=
                        pow_le_pow_left₀ hratio hbase k
                      _ = _ := by
                        rw [← Real.exp_nat_mul]
                        congr 1
                        ring
                  have hu' : pairError N (F k) (P k) ≤
                      Real.exp (-(k : ℝ) / (Fintype.card V : ℝ)) * (C : ℝ) :=
                    hu.trans (mul_le_mul_of_nonneg_right hexp hCpos.le)
                  have hmul : 1 ≤ ((Fintype.card V : ℝ) * (C : ℝ)) *
                      Real.exp (-(k : ℝ) / (Fintype.card V : ℝ)) := by
                    have hh := mul_le_mul_of_nonneg_left hu' hnpos.le
                    nlinarith [hlow]
                  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hmul
                  rw [Real.log_one, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlog
                  have hkl : (k : ℝ) / (Fintype.card V : ℝ) ≤
                      Real.log ((Fintype.card V : ℝ) * (C : ℝ)) := by
                    rw [neg_div] at hlog
                    linarith
                  have hh := (div_le_iff₀ hnpos).mp hkl
                  rw [hkT]
                  nlinarith
