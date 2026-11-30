-- Prove2me | solution 1 for LNTopology.Hermetization.lemma_B_2_hermetizable
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-30T09:37:15.123485+00:00
-- url     : https://prove2.me/submissions/6ec56156-2015-4b86-b9cf-15b766113824

import Definitions.hex_8d.hex_f7.Def_LNTopology_Hermetization_CostAxioms
import Definitions.hex_cb.hex_5f.Def_LNTopology_Hermetization_Hermetizable
import Definitions.hex_28.hex_94.Def_LNTopology_Hermetization_IsLN
import Definitions.hex_35.hex_48.Def_LNTopology_Hermetization_SIn__3548ff
import Definitions.hex_c1.hex_1b.Def_LNTopology_Hermetization_cost
import Definitions.hex_3d.hex_5b.Def_LNTopology_Hermetization_degIn
import Definitions.hex_25.hex_b9.Def_LNTopology_Hermetization_discIn
import Definitions.hex_c5.hex_13.Def_LNTopology_Hermetization_hermetize
import Definitions.hex_14.hex_5d.Def_LNTopology_Hermetization_sIn
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open LNTopology.Hermetization Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (c g : ℝ → ℝ)
    (lam : V → V → ℝ) (hLN : IsLN lam) (hc : CostAxioms c g) (U : Finset V)
    (hU : U.Nonempty) (hdeg : ∀ v ∈ U, 0 < degIn lam U v)
    (ht : ∃ t : ℝ, 0 ≤ t ∧ 2 * discIn c lam U ≤ g t ∧ ∀ v ∈ U, t ≤ (degIn lam U v : ℝ)) :
    Hermetizable c lam U := by
  classical
  have localCondition : ∀ i ∈ U, 0 < degIn lam U i ∧
      2 * c (SIn lam U i) ≤ g (degIn lam U i) * c (sIn lam U i) := by
    obtain ⟨t, ht0, htDisc, htDeg⟩ := ht
    intro i hi
    have hdi := hdeg i hi
    refine ⟨hdi, ?_⟩
    have hmin : 0 < sIn lam U i := by
      obtain ⟨j,hj⟩ := card_pos.mp hdi
      let _ : Nonempty {w : V // w ∈ U ∧ lam i w ≠ 0} := ⟨⟨j,mem_filter.mp hj⟩⟩
      obtain ⟨w,hw⟩ := exists_eq_ciInf_of_finite (f := fun w : {w : V // w ∈ U ∧ lam i w ≠ 0} => |lam i w|)
      exact (abs_pos.mpr w.property.2).trans_eq hw
    have cpos : 0 < c (sIn lam U i) := hc.zero ▸ hc.mono _ 0 le_rfl hmin
    have rle : c (SIn lam U i) / c (sIn lam U i) ≤ discIn c lam U :=
      le_ciSup (f := fun w : {v : V // v ∈ U ∧ degIn lam U v ≠ 0} =>
        c (SIn lam U w) / c (sIn lam U w)) (Set.finite_range _).bddAbove ⟨i,hi,hdi.ne'⟩
    have gle := hc.g_strictMonoOn.monotoneOn (show t ∈ Set.Ici 0 from ht0)
      (show (degIn lam U i : ℝ) ∈ Set.Ici 0 from ht0.trans (htDeg i hi)) (htDeg i hi)
    calc
      2 * c (SIn lam U i) = (2 * (c (SIn lam U i) / c (sIn lam U i))) * c (sIn lam U i) := by
        field_simp [cpos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [rle,htDisc,gle]) cpos.le
  have hcond := localCondition
  have node (i : V) (hdeg : 0 < degIn lam U i)
      (hcond : 2 * c (SIn lam U i) ≤ g (degIn lam U i) * c (sIn lam U i)) :
      c (∑ j ∈ U, lam i j) < (1 / 2) * ∑ j ∈ U, c (lam i j) := by
    classical
    let E := U.filter (fun j => lam i j ≠ 0)
    let d := degIn lam U i
    let lo := sIn lam U i
    let hi := SIn lam U i
    have cardE : E.card = d := rfl
    have posd : (0 : ℝ) < d := Nat.cast_pos.mpr hdeg
    have Epos : 0 < E.card := by rwa [cardE]
    obtain ⟨j₀, hj₀⟩ := card_pos.mp Epos
    have h₀ := mem_filter.mp hj₀
    let _ : Nonempty {j : V // j ∈ U ∧ lam i j ≠ 0} := ⟨⟨j₀,h₀⟩⟩
    have lower : 0 ≤ lo := le_ciInf (fun j => abs_nonneg (lam i j.val))
    have above (j : V) (hj : j ∈ U) : |lam i j| ≤ hi :=
      le_ciSup (f := fun w : {w : V // w ∈ U} => |lam i w|)
        (Set.finite_range _).bddAbove ⟨j,hj⟩
    have below (j : V) (hj : j ∈ E) : lo ≤ |lam i j| := by
      apply ciInf_le (f := fun w : {w : V // w ∈ U ∧ lam i w ≠ 0} => |lam i w|)
        (show BddBelow _ from ⟨0, by rintro _ ⟨w,rfl⟩; exact abs_nonneg _⟩) ⟨j,mem_filter.mp hj⟩
    have poshi : 0 < hi := lt_of_lt_of_le (abs_pos.mpr h₀.2) (above j₀ h₀.1)
    have mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : c x ≤ c y := by
      rcases hxy.eq_or_lt with eq | lt
      · rw [eq]
      · exact (hc.mono y x hx lt).le
    have costabs (x : ℝ) : c |x| = c x := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx,hc.symm]
    have restrictSum (F : V → ℝ) (zero : ∀ j ∈ U, lam i j = 0 → F j = 0) :
        ∑ j ∈ E, F j = ∑ j ∈ U, F j := by
      apply sum_subset (filter_subset _ _)
      intro j hj he
      apply zero j hj
      by_contra hn
      exact he (mem_filter.mpr ⟨hj,hn⟩)
    have mass : |∑ j ∈ U, lam i j| ≤ d * hi := by
      rw [← restrictSum (lam i) (fun _ _ h => h)]
      calc
        _ ≤ ∑ j ∈ E, |lam i j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ E, hi := sum_le_sum (fun j hj => above j (mem_filter.mp hj).1)
        _ = _ := by simp [cardE]
    have totalcost : (d : ℝ) * c lo ≤ ∑ j ∈ U, c (lam i j) := by
      rw [← restrictSum (fun j => c (lam i j)) (fun _ _ h => h ▸ hc.zero)]
      calc
        _ = ∑ _j ∈ E, c lo := by simp [cardE]
        _ ≤ ∑ j ∈ E, c (lam i j) := by
          apply sum_le_sum
          intro j hj
          simpa only [costabs] using mono lower (below j hj)
    have strict := hc.subadd_plus d hdeg hi poshi
    have cmulpos : 0 < c ((d : ℝ) * hi) := hc.zero ▸ hc.mono _ 0 le_rfl (mul_pos posd poshi)
    have chipos : 0 < c hi := hc.zero ▸ hc.mono _ 0 le_rfl poshi
    have gpos : 0 < g d := by
      by_contra! hg
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonneg_of_nonpos posd.le hg) chipos.le)) (cmulpos.trans strict)
    have rb : (d : ℝ) / g d * c hi ≤ d * c lo / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ gpos]
      have hlocal : 2 * c hi ≤ g d * c lo := hcond
      linarith only [mul_le_mul_of_nonneg_left hlocal posd.le]
    calc
      c (∑ j ∈ U, lam i j) = c |∑ j ∈ U, lam i j| := (costabs _).symm
      _ ≤ c ((d : ℝ) * hi) := mono (abs_nonneg _) mass
      _ < (d : ℝ) / g d * c hi := strict
      _ ≤ d * c lo / 2 := rb
      _ ≤ (1/2) * ∑ j ∈ U, c (lam i j) := by linarith only [totalcost]
  have identityCost (hSY : ∀ x : ℝ, c (-x) = c x) (hCI : c 0 = 0) :
      cost c (hermetize lam U) = cost c lam - (1/2) * ∑ i ∈ U, ∑ j ∈ U, c (lam i j)
        + ∑ i ∈ U, c (∑ j ∈ U, lam i j) := by
    classical
    have gate (f : V → ℝ) : (∑ j, if j ∈ U then f j else 0) = ∑ j ∈ U, f j := by
      rw [← sum_filter]
      simp
    have cell (i j : V) : c (hermetize lam U (some i) (some j)) =
        c (lam i j) - (if i ∈ U then (if j ∈ U then c (lam i j) else 0) else 0) := by
      by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [hermetize,hi,hj,hCI]
    have rowcut (i : V) : (∑ j : V, c (hermetize lam U (some i) (some j))) =
        (∑ j, c (lam i j)) - (if i ∈ U then ∑ j ∈ U, c (lam i j) else 0) := by
      by_cases hi : i ∈ U <;> simp [cell,hi,sum_sub_distrib,gate]
    have toHub (i : V) : c (hermetize lam U (some i) none) =
        (if i ∈ U then c (∑ j ∈ U, lam i j) else 0) := by
      by_cases hi : i ∈ U <;> simp [hermetize,hi,hCI]
    have fromHub (i : V) : c (hermetize lam U none (some i)) =
        (if i ∈ U then c (∑ j ∈ U, lam i j) else 0) := by
      by_cases hi : i ∈ U <;> simp [hermetize,hi,hSY,hCI]
    have atHub : c (hermetize lam U none none) = 0 := hCI
    simp only [cost, Fintype.sum_option, atHub, toHub, fromHub, rowcut,
      sum_add_distrib, sum_sub_distrib, gate]
    ring
  change cost c (hermetize lam U) < cost c lam
  rw [identityCost hc.symm hc.zero]
  have summed := sum_lt_sum_of_nonempty hU (fun i hi => node i (hcond i hi).1 (hcond i hi).2)
  rw [← Finset.mul_sum] at summed
  linarith only [summed]
