-- Prove2me | solution 1 for ConformalOutlierTesting.conformal_pvalues_prds
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:55:42.112648+00:00
-- url     : https://prove2.me/submissions/bd70e499-043d-4c94-8134-7d38e46fbf06

import Mathlib
import Definitions.hex_a3.hex_97.Def_ConformalOutlierTesting_Basic

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction

namespace ConformalOutlierTesting

theorem _root_.solution {n m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (I : Finset (Fin m))
    (hI : ∀ j ∈ I, ν j = μ) :
    IsPRDS (scoreLaw (n := n) μ ν) margPvals I := by
  classical
  have antical (a b : Fin n → ℝ) (hab : a ≤ b) (t : ℝ) :
      margPval b t ≤ margPval a t := by
    unfold margPval
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add_right
    exact_mod_cast Finset.card_le_card (show
      (Finset.univ.filter fun j => b j ≤ t) ⊆ (Finset.univ.filter fun j => a j ≤ t) by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hab j).trans (Finset.mem_filter.mp hj).2⟩)
  cases m with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    intro i hi A hA hm
    have sortMeas (d : ℕ) : Measurable (@orderStat d) := by
      intro B hB
      let A (σ : Equiv.Perm (Fin d)) := {x : Fin d → ℝ | Monotone (x ∘ σ) ∧ x ∘ σ ∈ B}
      have hm (σ : Equiv.Perm (Fin d)) : MeasurableSet (A σ) := by
        apply MeasurableSet.inter _ (hB.preimage (by fun_prop : Measurable (fun x : Fin d → ℝ => x ∘ σ)))
        change MeasurableSet {x : Fin d → ℝ | ∀ a b, a ≤ b → x (σ a) ≤ x (σ b)}
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
          MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
      convert MeasurableSet.iUnion hm using 1
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun hx => ⟨Tuple.sort x, Tuple.monotone_sort x, hx⟩,
        fun ⟨σ,hm,hx⟩ => by
          change x ∘ Tuple.sort x ∈ B
          rwa [← Tuple.comp_sort_eq_comp_iff_monotone.mpr hm]⟩
    let P := Measure.pi fun _ : Fin (n+1) => μ
    let Q := μ.prod (Measure.pi fun _ : Fin n => μ)
    let del (r : Fin (n+1)) (x : Fin (n+1) → ℝ) := orderStat x ∘ r.succAbove
    have md (r) : Measurable (del r) := measurable_pi_lambda _ fun j =>
      (measurable_pi_apply _).comp (sortMeas _)
    let cnt (z : ℝ × (Fin n → ℝ)) := (Finset.univ.filter fun j => z.2 j ≤ z.1).card
    have mc : Measurable cnt := by
      have h (j : Fin n) : Measurable (fun z : ℝ × (Fin n → ℝ) => if z.2 j ≤ z.1 then 1 else 0 : _ → ℕ) :=
        Measurable.ite (measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_fst)
          measurable_const measurable_const
      convert Finset.measurable_sum Finset.univ (fun j _ => h j) using 1
      funext z
      simp [cnt]
    let E (r : Fin (n+1)) := {z | cnt z = r.val}
    have mE (r) : MeasurableSet (E r) := measurableSet_eq_fun mc measurable_const
    let G (z : ℝ × (Fin n → ℝ)) := orderStat z.2
    have mG : Measurable G := (sortMeas _).comp measurable_snd
    have mass (r : Fin (n+1)) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
        P (del r ⁻¹' B) = (n+1 : ℕ) • Q (E r ∩ G ⁻¹' B) := pooledMass n μ r B hB
    let T := Measure.pi (fun j => ν (i.succAbove j))
    let L := scoreLaw (n := n) μ ν
    let _ : IsProbabilityMeasure L := by dsimp [L, scoreLaw]; infer_instance
    let splitTest (ω : (Fin n → ℝ) × (Fin (m+1) → ℝ)) :=
      ((ω.2 i, ω.1), ω.2 ∘ i.succAbove)
    have splitLaw : MeasurePreserving splitTest L (Q.prod T) := by
      have h := measurePreserving_piFinSuccAbove ν i
      rw [hI i hi] at h
      exact (Measure.measurePreserving_swap.prod (MeasurePreserving.id T)).comp
        ((measurePreserving_prodAssoc _ _ _).symm.comp ((MeasurePreserving.id _).prod h))
    let grid (r : Fin (n+1)) := (1 + (r.val : ℝ)) / (n+1)
    have sg : StrictMono grid := by
      intro a b hab
      apply div_lt_div_of_pos_right _ (by positivity)
      exact add_lt_add_right (Nat.cast_lt.mpr hab) _
    let V (r : Fin (n+1)) (s : Fin n → ℝ) (y : Fin m → ℝ) : Fin (m+1) → ℝ :=
      i.insertNth (grid r) (fun j => margPval s (y j))
    have pSort (s : Fin n → ℝ) (t : ℝ) : margPval (orderStat s) t = margPval s t := by
      have h := Equiv.sum_comp (Tuple.sort s) (fun j => if s j ≤ t then 1 else 0 : Fin n → ℕ)
      simp only [Finset.sum_boole, Nat.cast_id] at h
      unfold margPval orderStat
      simp only [Function.comp_apply]
      rw [h]
    have compP {Ω : Type} [MeasurableSpace Ω] (s : Ω → Fin n → ℝ) (t : Ω → ℝ)
        (hs : Measurable s) (ht : Measurable t) : Measurable (fun z => margPval (s z) (t z)) := by
      let pair : Ω → ℝ × (Fin n → ℝ) := fun z => (t z, s z)
      have hpair : Measurable pair := ht.prodMk hs
      have hc : Measurable (fun z => (cnt (pair z) : ℝ)) :=
        (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp (mc.comp hpair)
      exact (measurable_const.add hc).div_const _
    have mv (r) : Measurable (fun z : (Fin n → ℝ) × (Fin m → ℝ) => V r z.1 z.2) := by
      apply (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
        (f := fun z : (Fin n → ℝ) × (Fin m → ℝ) =>
          (grid r, fun j => margPval z.1 (z.2 j)))
      apply Measurable.prodMk measurable_const
      exact measurable_pi_lambda _ fun k => compP (Ω := (Fin n → ℝ) × (Fin m → ℝ)) Prod.fst (fun z => z.2 k)
        measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    let H (r : Fin (n+1)) := {z : (Fin (n+1) → ℝ) × (Fin m → ℝ) | V r (del r z.1) z.2 ∈ A}
    have mH (r) : MeasurableSet (H r) := by
      have hc : Measurable (fun z : (Fin (n+1) → ℝ) × (Fin m → ℝ) => (del r z.1, z.2)) :=
        ((md r).comp measurable_fst).prodMk measurable_snd
      have hh := hm.preimage ((mv r).comp hc)
      exact hh
    have inc {r t : Fin (n+1)} (hrt : r ≤ t) : H r ⊆ H t := by
      intro z hz
      apply hA _ hz
      intro j
      induction j using Fin.succAboveCases i
      · simpa [V] using sg.monotone hrt
      · rename_i k
        simp only [V, Fin.insertNth_apply_succAbove]
        apply antical
        intro l
        apply Tuple.monotone_sort
        change t.succAbove l ≤ r.succAbove l
        simp only [Fin.succAbove]
        split <;> split <;> simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    let X := fun ω : (Fin n → ℝ) × (Fin (m+1) → ℝ) => margPvals ω i
    let K (ω : (Fin n → ℝ) × (Fin (m+1) → ℝ)) : Fin (n+1) :=
      ⟨cnt (splitTest ω).1, Nat.lt_succ_of_le (by simpa [cnt] using
        (Finset.card_le_univ (Finset.univ.filter fun j => ω.1 j ≤ ω.2 i)))⟩
    have xk (ω) : X ω = grid (K ω) := rfl
    let D (r : Fin (n+1)) := X ⁻¹' {grid r}
    let U := (@margPvals n (m+1)) ⁻¹' A
    have mxall : Measurable (@margPvals n (m+1)) := measurable_pi_lambda _ fun j =>
      compP (Ω := (Fin n → ℝ) × (Fin (m+1) → ℝ)) Prod.fst (fun z => z.2 j) measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    have mx : Measurable X := (measurable_pi_apply i).comp mxall
    have mD (r) : MeasurableSet (D r) := mx (measurableSet_singleton _)
    have mU : MeasurableSet U := hm.preimage mxall
    have kd (ω) (r) : ω ∈ D r ↔ K ω = r := by
      change X ω = grid r ↔ _
      rw [xk]
      exact sg.injective.eq_iff
    have onD (ω) (r) (h : ω ∈ D r) :
        V r (G (splitTest ω).1) (splitTest ω).2 = margPvals ω := by
      funext j
      induction j using Fin.succAboveCases i
      · simpa [V] using (show X ω = grid r from h).symm
      · rename_i k
        simpa [V, G, splitTest, margPvals] using pSort ω.1 (ω.2 (i.succAbove k))
    let J (r : Fin (n+1)) := {z : (ℝ × (Fin n → ℝ)) × (Fin m → ℝ) |
      z.1 ∈ E r ∧ V r (G z.1) z.2 ∈ A}
    have mJ (r) : MeasurableSet (J r) := by
      have hc : Measurable (fun z : (ℝ × (Fin n → ℝ)) × (Fin m → ℝ) => (G z.1, z.2)) :=
        (mG.comp measurable_fst).prodMk measurable_snd
      have hh := hm.preimage ((mv r).comp hc)
      exact ((mE r).preimage measurable_fst).inter hh
    have evt (r) : splitTest ⁻¹' J r = D r ∩ U := by
      ext ω
      have e : (splitTest ω).1 ∈ E r ↔ ω ∈ D r :=
        (show (K ω).val = r.val ↔ K ω = r from Fin.val_inj).trans (kd ω r).symm
      change (_ ∧ V r _ _ ∈ A) ↔ (_ ∧ _)
      rw [e]
      by_cases h : ω ∈ D r
      · rw [onD ω r h]
        rfl
      · simp [h]
    have joint (r) : (P.prod T) (H r) = ((n : ENNReal)+1) * L (D r ∩ U) := by
      rw [← evt, splitLaw.measure_preimage (mJ r).nullMeasurableSet,
        Measure.prod_apply_symm (mH r), Measure.prod_apply_symm (mJ r),
        ← lintegral_const_mul' _ _ (by finiteness)]
      apply lintegral_congr
      intro y
      have my : Measurable (fun s : Fin n → ℝ => (s, y)) := measurable_id.prodMk measurable_const
      have hB := hm.preimage ((mv r).comp my)
      have h := mass r {s | V r s y ∈ A} hB
      change P (del r ⁻¹' {s | V r s y ∈ A}) =
        ((n : ENNReal)+1) * Q (E r ∩ G ⁻¹' {s | V r s y ∈ A})
      simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h
    have unitMass (r) : ((n : ENNReal)+1) * L (D r) = 1 := by
      have e : D r = splitTest ⁻¹' (E r ×ˢ Set.univ) := by
        ext ω
        exact (kd ω r).trans (by simp [E, K, Fin.ext_iff])
      rw [e, splitLaw.measure_preimage ((mE r).prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod]
      simpa [nsmul_eq_mul, P, T] using (mass r Set.univ MeasurableSet.univ).symm
    let c (r : Fin (n+1)) := (P.prod T).real (H r)
    have cm : Monotone c := fun _ _ h => measureReal_mono (inc h)
    let idx (x : ℝ) : Fin (n+1) := (Finset.univ.filter fun r => grid r ≤ x).sup id
    have im : Monotone idx := fun _ _ h => Finset.sup_mono (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans h⟩)
    have ig (r) : idx (grid r) = r := by
      apply le_antisymm
      · exact Finset.sup_le fun t ht => sg.le_iff_le.mp (Finset.mem_filter.mp ht).2
      · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩)
    let f := c ∘ idx
    have fm : Monotone f := cm.comp im
    have fd (r) {ω} (h : ω ∈ D r) : f (X ω) = c r := by
      change c (idx (X ω)) = _
      rw [show X ω = grid r from h, ig]
    let g := f ∘ X
    let u := U.indicator fun _ => (1 : ℝ)
    have gu : Integrable u L := (integrable_const _).indicator mU
    have gg : Integrable g L := by
      apply (integrable_const (μ := L) (c ⊤)).mono' (fm.measurable.comp mx).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun ω => by
        change ‖c (idx (X ω))‖ ≤ c ⊤
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact cm le_top
    have atom (r) : ∫ ω in D r, g ω ∂L = ∫ ω in D r, u ω ∂L := by
      have heq : Set.EqOn g (fun _ => c r) (D r) := fun ω h => fd r h
      rw [setIntegral_congr_fun (μ := L) (mD r) heq, setIntegral_const,
        show u = U.indicator (fun _ => (1 : ℝ)) from rfl,
        integral_indicator mU, Measure.restrict_restrict mU, setIntegral_const]
      have hj := congrArg ENNReal.toReal (joint r)
      have he := congrArg ENNReal.toReal (unitMass r)
      simp only [ENNReal.toReal_mul, ENNReal.toReal_one] at hj he
      change L.real (D r) * ((P.prod T) (H r)).toReal = L.real (U ∩ D r) * 1
      rw [hj, inter_comm U, mul_one, ← mul_assoc, mul_comm (L.real _) _, Measure.real, he, one_mul]
      rfl
    refine ⟨f, fm, ae_eq_condExp_of_forall_setIntegral_eq mx.comap_le gu
      (fun _ _ _ => gg.integrableOn) ?_ (fm.measurable.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable⟩
    rintro s ⟨b, hb, rfl⟩ _
    let F (r : Fin (n+1)) := if grid r ∈ b then D r else ∅
    have mF (r) : MeasurableSet (F r) := by unfold F; split <;> simp [mD]
    have sub (r) : F r ⊆ D r := by unfold F; split <;> simp
    have dis : Pairwise (fun r t => Disjoint (F r) (F t)) := by
      intro r t h
      exact Set.disjoint_left.mpr fun _ h₁ h₂ => h (((kd _ r).mp (sub r h₁)).symm.trans ((kd _ t).mp (sub t h₂)))
    have union : X ⁻¹' b = ⋃ r, F r := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_preimage]
      constructor
      · intro h
        refine ⟨K ω, ?_⟩
        simp [F, ← xk, h, D]
      · rintro ⟨r,hr⟩
        unfold F at hr
        split at hr
        next h => rwa [show X ω = grid r from hr]
        next => exact hr.elim
    change ∫ ω in X ⁻¹' b, g ω ∂L = ∫ ω in X ⁻¹' b, u ω ∂L
    rw [union, integral_iUnion_fintype mF dis (fun _ => gg.integrableOn),
      integral_iUnion_fintype mF dis (fun _ => gu.integrableOn)]
    apply Finset.sum_congr rfl
    intro r _
    unfold F
    split <;> simp [atom]
where
  pooledMass (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
      (r : Fin (n+1)) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
      (Measure.pi fun _ : Fin (n+1) => μ) ((fun x => orderStat x ∘ r.succAbove) ⁻¹' B) =
      (n+1 : ℕ) • (μ.prod (Measure.pi fun _ : Fin n => μ))
        ({z | (Finset.univ.filter fun j => z.2 j ≤ z.1).card = r.val} ∩
          (fun z => orderStat z.2) ⁻¹' B) := by
    classical
    have pairLaw {d : ℕ} (ρ : Fin d → Measure ℝ) [∀ a, IsProbabilityMeasure (ρ a)]
        (a b : Fin d) (hab : a ≠ b) :
        MeasurePreserving (fun x : Fin d → ℝ => (x a, x b)) (Measure.pi ρ)
          ((ρ a).prod (ρ b)) := by
      have ind : iIndepFun (fun k (x : Fin d → ℝ) => x k) (Measure.pi ρ) :=
        iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
      refine ⟨by fun_prop, ?_⟩
      rw [(ind.indepFun hab).map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
        (measurable_pi_apply b).aemeasurable, (measurePreserving_eval ρ a).map_eq,
        (measurePreserving_eval ρ b).map_eq]
    have noTies (d : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin d => μ), Function.Injective x := by
      have h : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1 ≠ z.2 := by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
        exact Filter.Eventually.of_forall fun a => by simpa [eq_comm] using (μ.ae_ne a)
      have hs (a b : Fin d) : ∀ᵐ x ∂(Measure.pi fun _ : Fin d => μ), a ≠ b → x a ≠ x b := by
        by_cases hab : a = b
        · simp [hab]
        · exact ((pairLaw (fun _ => μ) a b hab).quasiMeasurePreserving.ae h).mono fun _ hx _ => hx
      filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (hs a)] with x hx
      exact fun a b he => by_contra fun hn => hx a b hn he
    have pooledCount {d : ℕ} (x : Fin d → ℝ) (σ : Equiv.Perm (Fin d))
        (hs : StrictMono (x ∘ σ)) (r : Fin d) :
        (Finset.univ.filter fun k => x k ≤ x (σ r)).card = r.val + 1 := by
      calc
        _ = ∑ k, (if x k ≤ x (σ r) then 1 else 0 : ℕ) := by simp
        _ = ∑ k, (if x (σ k) ≤ x (σ r) then 1 else 0 : ℕ) :=
          (Equiv.sum_comp σ (fun k => (if x k ≤ x (σ r) then 1 else 0 : ℕ))).symm
        _ = ∑ k, (if k ≤ r then 1 else 0 : ℕ) := by
          apply Finset.sum_congr rfl
          intro k _
          simp only [show x (σ k) ≤ x (σ r) ↔ k ≤ r from hs.le_iff_le]
        _ = _ := by
          simp only [Finset.sum_boole, Nat.cast_id]
          rw [show (Finset.univ.filter fun k => k ≤ r) = Finset.Iic r by ext; simp]
          exact Fin.card_Iic r
    have sortMeas (d : ℕ) : Measurable (@orderStat d) := by
      intro B hB
      let A (σ : Equiv.Perm (Fin d)) := {x : Fin d → ℝ | Monotone (x ∘ σ) ∧ x ∘ σ ∈ B}
      have hm (σ : Equiv.Perm (Fin d)) : MeasurableSet (A σ) := by
        apply MeasurableSet.inter _ (hB.preimage (by fun_prop : Measurable (fun x : Fin d → ℝ => x ∘ σ)))
        change MeasurableSet {x : Fin d → ℝ | ∀ a b, a ≤ b → x (σ a) ≤ x (σ b)}
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
          MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
      convert MeasurableSet.iUnion hm using 1
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun hx => ⟨Tuple.sort x, Tuple.monotone_sort x, hx⟩,
        fun ⟨σ,hm,hx⟩ => by
          change x ∘ Tuple.sort x ∈ B
          rwa [← Tuple.comp_sort_eq_comp_iff_monotone.mpr hm]⟩
    let P := Measure.pi fun _ : Fin (n+1) => μ
    let Q := μ.prod (Measure.pi fun _ : Fin n => μ)
    let peel (a : Fin (n+1)) (x : Fin (n+1) → ℝ) := (x a, x ∘ a.succAbove)
    have hp (a) : MeasurePreserving (peel a) P Q :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) a
    let del (r : Fin (n+1)) (x : Fin (n+1) → ℝ) := orderStat x ∘ r.succAbove
    have md (r) : Measurable (del r) := measurable_pi_lambda _ fun j =>
      (measurable_pi_apply _).comp (sortMeas _)
    have deletion (x : Fin (n+1) → ℝ) (r : Fin (n+1)) :
        orderStat ((peel (Tuple.sort x r) x).2) = del r x := by
      let σ := Tuple.sort x
      let a := σ r
      have ex (j : Fin n) : ∃ l, a.succAbove l = σ (r.succAbove j) :=
        Fin.exists_succAbove_eq (σ.injective.ne (Fin.succAbove_ne _ _))
      choose g hg using ex
      have inj : Function.Injective g := by
        intro j l h
        exact Fin.succAbove_right_injective (σ.injective ((hg j).symm.trans ((congrArg a.succAbove h).trans (hg l))))
      let e := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp inj)
      have he : (x ∘ a.succAbove) ∘ e = del r x := by
        funext j
        exact congrArg x (hg j)
      apply Eq.trans _ he
      exact (Tuple.comp_sort_eq_comp_iff_monotone.mpr (he ▸ (Tuple.monotone_sort x).comp (Fin.strictMono_succAbove r).monotone)).symm
    let cnt (z : ℝ × (Fin n → ℝ)) := (Finset.univ.filter fun j => z.2 j ≤ z.1).card
    have rank (x : Fin (n+1) → ℝ) (hx : Function.Injective x) (r : Fin (n+1)) :
        cnt (peel (Tuple.sort x r) x) = r.val := by
      let a := Tuple.sort x r
      have H := pooledCount x (Tuple.sort x)
        ((Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)) r
      have E : (Finset.univ.filter fun j => x j ≤ x a).card = 1 + cnt (peel a x) := by
        calc
          _ = ∑ j, (if x j ≤ x a then 1 else 0 : ℕ) := by simp
          _ = _ := by rw [Fin.sum_univ_succAbove _ a]; simp [cnt, peel]
      change cnt (peel a x) = _
      change (Finset.univ.filter fun j => x j ≤ x a).card = _ at H
      omega
    have mc : Measurable cnt := by
      have h (j : Fin n) : Measurable (fun z : ℝ × (Fin n → ℝ) => if z.2 j ≤ z.1 then 1 else 0 : _ → ℕ) :=
        Measurable.ite (measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_fst)
          measurable_const measurable_const
      convert Finset.measurable_sum Finset.univ (fun j _ => h j) using 1
      funext z
      simp [cnt]
    let E (r : Fin (n+1)) := {z | cnt z = r.val}
    have mE (r) : MeasurableSet (E r) := measurableSet_eq_fun mc measurable_const
    let G (z : ℝ × (Fin n → ℝ)) := orderStat z.2
    have mG : Measurable G := (sortMeas _).comp measurable_snd
    have mass (r : Fin (n+1)) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
        P (del r ⁻¹' B) = (n+1 : ℕ) • Q (E r ∩ G ⁻¹' B) := by
      let S := E r ∩ G ⁻¹' B
      have hS : MeasurableSet S := (mE r).inter (hB.preimage mG)
      let D (a : Fin (n+1)) := peel a ⁻¹' S
      have label (x) (hx : Function.Injective x) (a : Fin (n+1)) :
          x ∈ D a ↔ a = Tuple.sort x r ∧ del r x ∈ B := by
        obtain ⟨t,rfl⟩ := (Tuple.sort x).surjective a
        change (cnt (peel (Tuple.sort x t) x) = r.val ∧ orderStat (peel (Tuple.sort x t) x).2 ∈ B) ↔ _
        rw [rank x hx t, deletion x t]
        simp only [Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
        constructor <;> rintro ⟨h,hb⟩
        · subst t
          exact ⟨rfl,hb⟩
        · have ht : t = r := by simpa using h
          subst t
          exact ⟨rfl,hb⟩
      have dis : Pairwise (fun a b => AEDisjoint P (D a) (D b)) := by
        intro a b hab
        change P (D a ∩ D b) = 0
        rw [← compl_compl (D a ∩ D b), ← mem_ae_iff]
        filter_upwards [noTies (n+1)] with x hx
        intro ⟨ha,hb⟩
        exact hab (((label x hx a).mp ha).1.trans ((label x hx b).mp hb).1.symm)
      calc
        _ = P (⋃ a, D a) := by
          apply measure_congr
          filter_upwards [noTies (n+1)] with x hx
          apply propext
          change del r x ∈ B ↔ x ∈ ⋃ a, D a
          rw [Set.mem_iUnion]
          exact ⟨fun h => ⟨_, (label x hx _).mpr ⟨rfl,h⟩⟩, fun ⟨a,h⟩ => ((label x hx a).mp h).2⟩
        _ = ∑ a, P (D a) := by rw [measure_iUnion₀ dis (fun a => (hS.preimage (hp a).measurable).nullMeasurableSet), tsum_fintype]
        _ = _ := by simp only [D, (hp _).measure_preimage hS.nullMeasurableSet, Finset.sum_const, Finset.card_univ, Fintype.card_fin, S]

    exact mass r B hB

end ConformalOutlierTesting
