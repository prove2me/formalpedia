-- Prove2me | solution 1 for ConformalOutlierTesting.bh_fdr_control
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:04:50.681427+00:00
-- url     : https://prove2.me/submissions/4dae697c-8047-4c50-bba2-101527be0293

import Mathlib
import Definitions.hex_a3.hex_97.Def_ConformalOutlierTesting_Basic

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction

namespace ConformalOutlierTesting

theorem _root_.solution {n m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (I : Finset (Fin m))
    (hI : ∀ j ∈ I, ν j = μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    fdr (scoreLaw (n := n) μ ν) (fun ω => bhRej α (margPvals ω)) I ≤ (I.card : ℝ) / m * α ∧
      (I.card : ℝ) / m * α ≤ α := by
  classical
  constructor
  swap
  · by_cases hm : m = 0
    · simp [hm, hα0.le]
    have hc : I.card ≤ m := by simpa using I.card_le_univ
    have hd : (I.card : ℝ) / m ≤ 1 := by
      apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hm)).2
      exact_mod_cast hc
    simpa using mul_le_mul_of_nonneg_right hd hα0.le
  by_cases h : I = ∅
  · simp [h, fdr, fdp]
  cases m with
  | zero =>
    exact False.elim (h (Subsingleton.elim _ _))
  | succ m =>
    unfold fdr
    let C (p : Fin (m+1) → ℝ) (r : ℕ) := Finset.univ.filter fun i => p i ≤ (r : ℝ) * α / ((m+1 : ℕ) : ℝ)
    let S (p : Fin (m+1) → ℝ) := (Finset.range ((m+1)+1)).filter fun r => r ≤ (C p r).card
    have hcount (p : Fin (m+1) → ℝ) : (bhRej α p).card = bhCount α p := by
      have hz : 0 ∈ S p := by simp [S]
      obtain ⟨r,hr,he⟩ := Finset.exists_mem_eq_sup (S p) ⟨0,hz⟩ id
      have hb : bhCount α p = r := he
      have ha := (Finset.mem_filter.mp hr).2
      change (C p (bhCount α p)).card = bhCount α p
      rw [hb]
      refine Nat.le_antisymm ?_ ha
      let k := (C p r).card
      have hk : k ≤ (m+1) := by simpa [k] using (C p r).card_le_univ
      have hs : C p r ⊆ C p k := by
        intro j hj
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans ?_⟩
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hα0.le) (by positivity)
      have hkS : k ∈ S p := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Finset.card_le_card hs⟩
      exact hb ▸ (Finset.le_sup (f := id) hkS : k ≤ bhCount α p)
    have hanti : Antitone (bhCount (m := m+1) α) := by
      intro p q hp
      apply Finset.sup_mono
      intro r hr
      obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hr, hc.trans (Finset.card_le_card (fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp j).trans (Finset.mem_filter.mp hj).2⟩))⟩
    have mC (r : ℕ) : Measurable (fun p => C p r) := by
      apply measurable_finset_iff.mpr
      intro j
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply _) measurable_const)
    have mS : Measurable S := by
      apply measurable_finset_iff.mpr
      intro r
      by_cases hr : r ∈ Finset.range ((m+1)+1)
      · simp only [S, Finset.mem_filter, hr, true_and]
        exact measurableSet_setOfPred.mp (measurableSet_le measurable_const
          ((measurable_of_countable (f := Finset.card)).comp (mC r)))
      · simp [S, hr, measurable_const]
    have mCount : Measurable (bhCount (m := m+1) α) :=
      (measurable_of_countable (f := fun s : Finset ℕ => s.sup id)).comp mS
    have mR : Measurable (bhRej (m := m+1) α) := by
      apply measurable_finset_iff.mpr
      intro j
      simp only [bhRej, Finset.mem_filter, Finset.mem_univ, true_and]
      exact measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply _)
        ((((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp mCount).mul_const α).div_const _))
    let F (i : Fin (m+1)) (p : Fin (m+1) → ℝ) : ℝ :=
      if i ∈ bhRej α p then 1 / max 1 ((bhRej α p).card : ℝ) else 0
    have mF (i) : Measurable (F i) :=
      (measurable_of_countable (f := fun s : Finset (Fin (m+1)) =>
        if i ∈ s then 1 / max 1 (s.card : ℝ) else 0)).comp mR
    have intF {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} [IsFiniteMeasure M]
        {g : Ω → Fin (m+1) → ℝ} (hg : Measurable g) (i) : Integrable (fun z => F i (g z)) M := by
      apply Integrable.of_bound ((mF i).comp hg).aestronglyMeasurable 1
      apply ae_of_all
      intro z
      simp only [F, Function.comp_apply]
      split
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (le_max_left _ _) (by positivity)
      · simp
    have hmarg : Measurable (@margPvals n (m+1)) := by
      apply measurable_pi_lambda
      intro j
      let cnt (z : (Fin n → ℝ) × (Fin (m+1) → ℝ)) := (Finset.univ.filter fun l => z.1 l ≤ z.2 j).card
      have mc : Measurable cnt := by
        have u (l : Fin n) : Measurable (fun z : (Fin n → ℝ) × (Fin (m+1) → ℝ) =>
            if z.1 l ≤ z.2 j then 1 else 0 : _ → ℕ) := Measurable.ite
          (measurableSet_le ((measurable_pi_apply _).comp measurable_fst)
            ((measurable_pi_apply _).comp measurable_snd)) measurable_const measurable_const
        convert Finset.measurable_sum Finset.univ (fun l _ => u l) using 1
        funext z
        simp [cnt]
      exact (measurable_const.add ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp mc)).div_const _
    let L := scoreLaw (n := n) μ ν
    letI : IsProbabilityMeasure L := by dsimp [L,scoreLaw]; infer_instance
    change (∫ ω, fdp (bhRej α (margPvals ω)) I ∂L) ≤ _
    have dec (p : Fin (m+1) → ℝ) : fdp (bhRej α p) I = ∑ i ∈ I, F i p := by
      let R := bhRej α p
      have e : I.filter (· ∈ R) = R ∩ I := by ext j; simp [and_comm]
      unfold fdp
      change ((R ∩ I).card : ℝ) / _ = _
      rw [← e, ← Finset.sum_boole (R := ℝ), Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      change (if j ∈ R then (1 : ℝ) else 0) / _ = if j ∈ R then 1 / _ else 0
      split <;> simp
    simp_rw [dec]
    rw [integral_finsetSum I (fun i _ => intF hmarg i)]
    calc
      _ ≤ ∑ i ∈ I, α / (m+1) := Finset.sum_le_sum fun i hi => ?_
      _ = _ := by simp; ring
    let P := Measure.pi fun _ : Fin (n+1) => μ
    let T := Measure.pi fun j => ν (i.succAbove j)
    let Z := (Fin (n+1) → ℝ) × (Fin m → ℝ)
    let obs (a : Fin (n+1)) (z : Z) : (Fin n → ℝ) × (Fin (m+1) → ℝ) :=
      (z.1 ∘ a.succAbove, i.insertNth (z.1 a) z.2)
    have mp (a) : MeasurePreserving (obs a) (P.prod T) L := by
      have hν := measurePreserving_piFinSuccAbove ν i
      rw [hI i hi] at hν
      have hs := Measure.measurePreserving_swap.comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) a)
      exact ((MeasurePreserving.id _).prod hν.symm).comp
        ((measurePreserving_prodAssoc _ _ _).comp (hs.prod (MeasurePreserving.id T)))
    let W (a : Fin (n+1)) (z : Z) := margPvals (obs a z)
    have mw (a) : Measurable (W a) := hmarg.comp (mp a).measurable
    let cnt (x : Fin (n+1) → ℝ) (t : ℝ) := (Finset.univ.filter fun l => x l ≤ t).card
    let remc (x : Fin (n+1) → ℝ) (a : Fin (n+1)) (t : ℝ) :=
      (Finset.univ.filter fun l => x (a.succAbove l) ≤ t).card
    have cntEq (x) (a) (t) : cnt x t = (if x a ≤ t then 1 else 0) + remc x a t := by
      calc
        _ = ∑ j, (if x j ≤ t then 1 else 0 : ℕ) := by simp [cnt]
        _ = _ := by rw [Fin.sum_univ_succAbove _ a]; simp [remc]
    have wi (a) (z : Z) : W a z i = (cnt z.1 (z.1 a) : ℝ) / (n+1) := by
      rw [cntEq z.1 a]
      simp [W,obs,margPvals,margPval,remc]
    have monoW (z : Z) (a b) (hab : z.1 a ≤ z.1 b) : W a z ≤ W b z := by
      intro j
      induction j using Fin.succAboveCases i
      · rw [wi,wi]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Nat.cast_le.mpr
        exact Finset.card_le_card (show
          (Finset.univ.filter fun l => z.1 l ≤ z.1 a) ⊆
          (Finset.univ.filter fun l => z.1 l ≤ z.1 b) by
            intro l hl
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.trans hab⟩)
      · rename_i j
        have ea := cntEq z.1 a (z.2 j)
        have eb := cntEq z.1 b (z.2 j)
        have le : remc z.1 a (z.2 j) ≤ remc z.1 b (z.2 j) := by
          by_cases hb : z.1 b ≤ z.2 j
          · simp [hb,hab.trans hb] at ea eb
            omega
          · simp [hb] at eb
            split at ea <;> omega
        simp only [W,obs,margPvals,Fin.insertNth_apply_succAbove,margPval,Function.comp_apply]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact add_le_add_right (Nat.cast_le.mpr le) _
    have pt (z) : (∑ r, F i (W r z)) ≤ (n+1 : ℝ) * (α / (m+1)) := by
      let B := Finset.univ.filter fun r => i ∈ bhRej α (W r z)
      have bs : (∑ r, F i (W r z)) = ∑ r ∈ B, 1 / max 1 ((bhRej α (W r z)).card : ℝ) := by
        simp [B, Finset.sum_filter, F]
      rw [bs]
      by_cases hb : B.Nonempty
      · obtain ⟨k,hk,hmax⟩ := B.exists_max_image z.1 hb
        let c := (bhRej α (W k z)).card
        have hiR := (Finset.mem_filter.mp hk).2
        have hc : 0 < c := Finset.card_pos.mpr ⟨i,hiR⟩
        have hc' : (0 : ℝ) < c := by exact_mod_cast hc
        have hB : B.card ≤ cnt z.1 (z.1 k) :=
          Finset.card_le_card fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax r hr⟩
        have hth := (Finset.mem_filter.mp hiR).2
        change W k z i ≤ _ at hth
        rw [wi, ← hcount, Nat.cast_succ] at hth
        change (cnt z.1 (z.1 k) : ℝ) / (n+1) ≤ (c : ℝ) * α / (m+1) at hth
        calc
          _ ≤ ∑ _r ∈ B, (1 : ℝ) / c := by
            apply Finset.sum_le_sum
            intro r hr
            apply one_div_le_one_div_of_le hc'
            apply le_trans _ (le_max_right _ _)
            exact_mod_cast (show c ≤ (bhRej α (W r z)).card by
              dsimp [c]
              rw [hcount,hcount]
              exact hanti (monoW z r k (hmax r hr)))
          _ = (B.card : ℝ) / c := by simp [div_eq_mul_inv]
          _ ≤ _ := by
            apply (div_le_iff₀ hc').mpr
            have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < n+1)).mp hth
            have hh' : (B.card : ℝ) ≤ (cnt z.1 (z.1 k) : ℝ) := by exact_mod_cast hB
            calc
              _ ≤ (cnt z.1 (z.1 k) : ℝ) := hh'
              _ ≤ (c : ℝ) * α / (m+1) * (n+1) := hh
              _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.sum_empty]
        positivity
    have intw (r) := intF (M := P.prod T) (mw r) i
    have eqint (r) : (∫ z, F i (W r z) ∂P.prod T) = ∫ ω, F i (margPvals ω) ∂L := by
      rw [← (mp r).map_eq]
      exact (integral_map (mp r).measurable.aemeasurable
        ((mF i).comp hmarg).aestronglyMeasurable).symm
    have hi' := integral_mono (integrable_finsetSum _ (fun r _ => intw r))
      (integrable_const ((n+1 : ℝ) * (α / (m+1)))) pt
    rw [integral_finsetSum _ (fun r _ => intw r), integral_const, probReal_univ,
      one_smul] at hi'
    simp only [eqint,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_succ] at hi'
    exact le_of_mul_le_mul_left hi' (by positivity : (0 : ℝ) < n+1)

end ConformalOutlierTesting
