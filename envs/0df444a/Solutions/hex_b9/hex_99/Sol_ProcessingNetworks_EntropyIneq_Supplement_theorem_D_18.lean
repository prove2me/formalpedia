-- Prove2me | solution 1 for ProcessingNetworks.EntropyIneq.Supplement.theorem_D_18
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:15:35.665396+00:00
-- url     : https://prove2.me/submissions/7c6c928b-7d99-4bfd-8e9e-621e0d471361

import Mathlib
import Definitions.hex_41.hex_ff.Def_ProcessingNetworks_EntropyIneq_Supplement_RegularCTMC
import Definitions.hex_f9.hex_f4.Def_ProcessingNetworks_Stability_StabilityConditions

open ProcessingNetworks
open ProcessingNetworks.EntropyIneq
open ProcessingNetworks.EntropyIneq.Supplement

open MatrixAnalytic.ProductForm
open scoped ENNReal NNReal

/-- **Theorem D.18.** If an irreducible regular CTMC is started in a stationary distribution
`π`, every one-time marginal is `π` and all of its finite-dimensional distributions are invariant
under a common nonnegative time shift.

Dai & Harrison, *Processing Networks* (pre-publication draft 2020-4-2, spnbook.org),
Theorem D.18, p.293 (PDF 309), continuing on p.294 (PDF 310).

**Formalization Note** Stationarity of the whole process is stated literally as invariance of every
finite-dimensional distribution. For ordered times `t₀ ≤ ⋯ ≤ tₙ`, the displayed product is the
Markov cylinder probability of the state tuple `x`; quantifying over every `n`, ordered `t`, tuple
`x`, and shift `c` is equality of all finite-dimensional laws. The countable state space is not
restricted to a finite one. -/
theorem solution {S : Type*} [Countable S] [DecidableEq S]
    (M : RegularCTMC S)
    (hirr : ProcessingNetworks.Stability.Irreducible
      (ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator))
    (pi : PMF S)
    (hpi : ProcessingNetworks.Stability.IsStationaryDistribution
      (ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator)
      (holdRate M.generator) pi)
    (hinit : M.initial = pi) :
    (∀ t : ℝ≥0, M.initial.bind (M.transition t) = pi) ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
        ∀ (c : ℝ≥0) (x : Fin (n + 1) → S),
          (M.initial.bind (M.transition (t 0))) (x 0) *
              ∏ k : Fin n, M.transition (t k.succ - t k.castSucc)
                (x k.castSucc) (x k.succ) =
            (M.initial.bind (M.transition (t 0 + c))) (x 0) *
              ∏ k : Fin n, M.transition ((t k.succ + c) - (t k.castSucc + c))
                (x k.castSucc) (x k.succ) := by
                  open MeasureTheory Filter Topology ProbabilityTheory in
                  have lemA : ∀ (jump : S → PMF S) (rate : S → ℝ)
                      (hrate : ∀ i, 0 < rate i)
                      (hne : ProcessingNetworks.CTMCFoster.NonExplosive jump rate)
                      (v : ℕ → S → ℝ≥0∞) (hv0 : ∀ i, v 0 i = 1)
                      (hvs : ∀ N i, v (N+1) i =
                        ENNReal.ofReal (rate i) / (1 + ENNReal.ofReal (rate i)) * ∑' k, jump i k * v N k),
                      ∀ i, Tendsto (fun N => v N i) atTop (𝓝 0) := by
                    intro jump rate hrate hne v hv0 hvs
                    classical
                    intro i
                    obtain ⟨enc, henc⟩ := Countable.exists_injective_nat S
                    let dec : ℕ → S := fun m => if h : ∃ x, enc x = m then h.choose else i
                    have hdec : ∀ x, dec (enc x) = x := by
                      intro x
                      have h : ∃ y, enc y = enc x := ⟨x, rfl⟩
                      simp only [dec, dif_pos h]
                      exact henc h.choose_spec
                    -- kernel on codes: from code m, next code distributed as enc of jump (dec m)
                    let κ : ℕ → Measure ℕ := fun m => (PMF.map enc (jump (dec m))).toMeasure
                    haveI hκ : ∀ m, IsProbabilityMeasure (κ m) := fun m => PMF.toMeasure.isProbabilityMeasure _
                    let μ1 : Measure (ℕ → ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ => Measure.infinitePi κ)
                    haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
                    let μ2 : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
                    -- chain started at x driven by ω1 (first-step recursion: shift property is definitional)
                    let chain : S → (ℕ → ℕ → ℕ) → ℕ → S := fun x ω1 n =>
                      Nat.rec (motive := fun _ => S → (ℕ → ℕ → ℕ) → S) (fun y _ => y)
                        (fun _ ih y ω => ih (dec (ω 0 (enc y))) (fun m => ω (m + 1))) n x ω1
                    have hchain0 : ∀ x ω1, chain x ω1 0 = x := fun _ _ => rfl
                    have hchainS : ∀ x ω1 n, chain x ω1 (n + 1) =
                        chain (dec (ω1 0 (enc x))) (fun m => ω1 (m + 1)) n := fun _ _ _ => rfl
                    let Ω := (ℕ → ℕ → ℕ) × (ℕ → ℝ)
                    letI : MeasureSpace Ω := ⟨μ1.prod μ2⟩
                    haveI : IsProbabilityMeasure (ℙ : Measure Ω) := by
                      show IsProbabilityMeasure (μ1.prod μ2); infer_instance
                    let Y : ℕ → Ω → S := fun n ω => chain i ω.1 n
                    let clock : ℕ → Ω → ℝ := fun n ω => ω.2 n
                    -- PART A1: hypotheses of NonExplosive
                    have hmY : ∀ (n : ℕ) (x : S), MeasurableSet {ω : Ω | Y n ω = x} := by
                      have hlast : ∀ n x ω1, chain x ω1 (n + 1) = dec (ω1 n (enc (chain x ω1 n))) := by
                        intro n
                        induction n with
                        | zero => intro x ω1; rfl
                        | succ n ih => intro x ω1; rw [hchainS x ω1 (n + 1), hchainS x ω1 n]; exact ih (dec (ω1 0 (enc x))) (fun m => ω1 (m + 1))
                      have hfib : ∀ n x, MeasurableSet {ω1 : ℕ → ℕ → ℕ | chain i ω1 n = x} := by
                        intro n
                        induction n with
                        | zero =>
                          intro x
                          by_cases h : i = x
                          · simp [hchain0, h]
                          · simp [hchain0, h]
                        | succ n ih =>
                          intro x
                          have : {ω1 : ℕ → ℕ → ℕ | chain i ω1 (n + 1) = x} = ⋃ z : S,
                              ({ω1 : ℕ → ℕ → ℕ | chain i ω1 n = z} ∩ {ω1 | dec (ω1 n (enc z)) = x}) := by
                            ext ω1
                            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hlast]
                            constructor
                            · intro h; exact ⟨_, rfl, h⟩
                            · rintro ⟨z, hz, h⟩; rw [hz]; exact h
                          rw [this]
                          refine MeasurableSet.iUnion fun z => (ih z).inter ?_
                          exact (MeasurableSet.of_discrete (s := {m : ℕ | dec m = x})).preimage
                            ((measurable_pi_apply (enc z)).comp (measurable_pi_apply n))
                      intro n x
                      exact measurable_fst (hfib n x)
                    have hmc : ∀ n : ℕ, Measurable (clock n) := by
                      intro n
                      exact (measurable_pi_apply n).comp measurable_snd
                    have hjc : ProcessingNetworks.Stability.IsJumpChain jump Y := by
                      have hlast : ∀ n x ω1, chain x ω1 (n + 1) = dec (ω1 n (enc (chain x ω1 n))) := by
                        intro n
                        induction n with
                        | zero => intro x ω1; rfl
                        | succ n ih =>
                          intro x ω1; rw [hchainS x ω1 (n + 1), hchainS x ω1 n]
                          exact ih (dec (ω1 0 (enc x))) (fun m => ω1 (m + 1))
                      let mc : ℕ → MeasurableSpace (ℕ → ℕ → ℕ) := fun j =>
                        MeasurableSpace.comap (fun ω1 : ℕ → ℕ → ℕ => ω1 j) inferInstance
                      let F : ℕ → MeasurableSpace (ℕ → ℕ → ℕ) := fun k => ⨆ j ∈ {j : ℕ | j < k}, mc j
                      have hFmono : ∀ k, F k ≤ F (k + 1) := fun k =>
                        biSup_mono (fun j hj => lt_trans hj (Nat.lt_succ_self k))
                      have hFfib : ∀ n x, MeasurableSet[F n] {ω1 : ℕ → ℕ → ℕ | chain i ω1 n = x} := by
                        intro n
                        induction n with
                        | zero =>
                          intro x
                          by_cases h : i = x
                          · simp only [hchain0, h]; exact @MeasurableSet.univ _ (F 0)
                          · simp only [hchain0, h]; exact @MeasurableSet.empty _ (F 0)
                        | succ n ih =>
                          intro x
                          have : {ω1 : ℕ → ℕ → ℕ | chain i ω1 (n + 1) = x} = ⋃ z : S,
                              ({ω1 : ℕ → ℕ → ℕ | chain i ω1 n = z} ∩ {ω1 | dec (ω1 n (enc z)) = x}) := by
                            ext ω1
                            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hlast]
                            constructor
                            · intro h; exact ⟨_, rfl, h⟩
                            · rintro ⟨z, hz, h⟩; rw [hz]; exact h
                          rw [this]
                          refine @MeasurableSet.iUnion _ _ (F (n + 1)) _ _ fun z =>
                            @MeasurableSet.inter _ (F (n + 1)) _ _ (hFmono n _ (ih z)) ?_
                          have h1 : MeasurableSet[mc n] {ω1 : ℕ → ℕ → ℕ | dec (ω1 n (enc z)) = x} :=
                            ⟨{f : ℕ → ℕ | dec (f (enc z)) = x},
                              (MeasurableSet.of_discrete (s := {m : ℕ | dec m = x})).preimage
                                (measurable_pi_apply (enc z)), rfl⟩
                          exact (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | j < n + 1}) => mc j) n
                            (Nat.lt_succ_self n)) _ h1
                      have hP : ∀ s : Set (ℕ → ℕ → ℕ), (ℙ : Measure Ω) (Prod.fst ⁻¹' s) = μ1 s := by
                        intro s
                        rw [show (Prod.fst ⁻¹' s : Set Ω) = s ×ˢ (Set.univ : Set (ℕ → ℝ)) from
                          (Set.prod_univ).symm]
                        show (μ1.prod μ2) _ = _
                        rw [Measure.prod_prod, measure_univ, mul_one]
                      have hmc_le : ∀ j, mc j ≤ (inferInstance : MeasurableSpace (ℕ → ℕ → ℕ)) := fun j =>
                        (measurable_pi_apply j).comap_le
                      have hiI : iIndep mc μ1 := by
                        have := iIndepFun_infinitePi (P := fun _ : ℕ => Measure.infinitePi κ)
                          (X := fun _ : ℕ => (id : (ℕ → ℕ) → (ℕ → ℕ))) (fun _ => measurable_id)
                        exact (iIndepFun_iff_iIndep _ _ _).1 this
                      intro n path y
                      have hInd : Indep (F n) (⨆ j ∈ ({n} : Set ℕ), mc j) μ1 :=
                        indep_iSup_of_disjoint hmc_le hiI
                          (Set.disjoint_singleton_right.2 (lt_irrefl n))
                      let A : Set (ℕ → ℕ → ℕ) := {ω1 | ∀ k : Fin (n + 1), chain i ω1 k = path k}
                      let B : Set (ℕ → ℕ → ℕ) := {ω1 | dec (ω1 n (enc (path (Fin.last n)))) = y}
                      have hA : MeasurableSet[F n] A := by
                        have : A = ⋂ k : Fin (n + 1), {ω1 : ℕ → ℕ → ℕ | chain i ω1 k = path k} := by
                          ext ω1; simp [A]
                        rw [this]
                        refine @MeasurableSet.iInter _ _ (F n) _ _ fun k => ?_
                        have hmono : ∀ a b, a ≤ b → F a ≤ F b := fun a b hab =>
                          biSup_mono (fun j (hj : j < a) => lt_of_lt_of_le hj hab)
                        exact hmono k n (Nat.lt_succ_iff.1 k.isLt) _ (hFfib k (path k))
                      have hB : MeasurableSet[⨆ j ∈ ({n} : Set ℕ), mc j] B := by
                        have h1 : MeasurableSet[mc n] B :=
                          ⟨{f : ℕ → ℕ | dec (f (enc (path (Fin.last n)))) = y},
                            (MeasurableSet.of_discrete (s := {m : ℕ | dec m = y})).preimage
                              (measurable_pi_apply (enc (path (Fin.last n)))), rfl⟩
                        exact (le_iSup₂ (f := fun j (_ : j ∈ ({n} : Set ℕ)) => mc j) n rfl) _ h1
                      have hAB : {ω1 : ℕ → ℕ → ℕ | (∀ k : Fin (n + 1), chain i ω1 k = path k) ∧
                          chain i ω1 (n + 1) = y} = A ∩ B := by
                        ext ω1
                        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A, B]
                        constructor
                        · rintro ⟨h1, h2⟩
                          refine ⟨h1, ?_⟩
                          have := h1 (Fin.last n)
                          simp only [Fin.val_last] at this
                          rw [hlast, this] at h2; exact h2
                        · rintro ⟨h1, h2⟩
                          refine ⟨h1, ?_⟩
                          have := h1 (Fin.last n)
                          simp only [Fin.val_last] at this
                          rw [hlast, this]; exact h2
                      have hμB : μ1 B = jump (path (Fin.last n)) y := by
                        have e1 : μ1 B = (Measure.infinitePi κ)
                            {f : ℕ → ℕ | dec (f (enc (path (Fin.last n)))) = y} :=
                          (measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.infinitePi κ) n).measure_preimage
                            (s := {f : ℕ → ℕ | dec (f (enc (path (Fin.last n)))) = y})
                            ((MeasurableSet.of_discrete (s := {m : ℕ | dec m = y})).preimage
                              (measurable_pi_apply (enc (path (Fin.last n))))).nullMeasurableSet
                        have e2 : (Measure.infinitePi κ) {f : ℕ → ℕ | dec (f (enc (path (Fin.last n)))) = y} =
                            κ (enc (path (Fin.last n))) {m : ℕ | dec m = y} :=
                          (measurePreserving_eval_infinitePi κ (enc (path (Fin.last n)))).measure_preimage
                            (MeasurableSet.of_discrete (s := {m : ℕ | dec m = y})).nullMeasurableSet
                        rw [e1, e2]
                        show (PMF.map enc (jump (dec (enc (path (Fin.last n)))))).toMeasure _ = _
                        rw [hdec, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
                        have : enc ⁻¹' {m : ℕ | dec m = y} = {y} := by
                          ext x; simp [hdec]
                        rw [this, PMF.toOuterMeasure_apply_singleton]
                      change (ℙ : Measure Ω) (Prod.fst ⁻¹' {ω1 : ℕ → ℕ → ℕ | (∀ k : Fin (n + 1),
                          chain i ω1 k = path k) ∧ chain i ω1 (n + 1) = y}) = (ℙ : Measure Ω) (Prod.fst ⁻¹' A) * _
                      rw [hP, hP, hAB, ← hμB]
                      exact (Indep_iff _ _ _).1 hInd A B hA hB
                    have hY0 : ∀ᵐ ω, Y 0 ω = i := Filter.Eventually.of_forall (fun ω => rfl)
                    have hexp : ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
                        ℙ {ω : Ω | s < clock n ω} = ENNReal.ofReal (Real.exp (-s)) := by
                      intro n s hs
                      have h1 : {ω : Ω | s < clock n ω} = Set.univ ×ˢ ((fun ω2 : ℕ → ℝ => ω2 n) ⁻¹' Set.Ioi s) := by
                        ext ω; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
                      have h2 : μ2 ((fun ω2 : ℕ → ℝ => ω2 n) ⁻¹' Set.Ioi s) = expMeasure 1 (Set.Ioi s) := by
                        rw [← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi]
                        simp only [μ2]
                        rw [Measure.infinitePi_map_eval]
                      have h3 : expMeasure 1 (Set.Ioi s) = ENNReal.ofReal (Real.exp (-s)) := by
                        rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
                          cdf_expMeasure_eq one_pos, if_pos hs, one_mul, ← ENNReal.ofReal_one,
                          ← ENNReal.ofReal_sub _ (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)])]
                        congr 1; ring
                      show (μ1.prod μ2) _ = _
                      rw [h1, Measure.prod_prod, measure_univ, one_mul, h2, h3]
                    have hiid : iIndepFun clock ℙ := by
                      have hmc' : ∀ n : ℕ, Measurable (clock n) := fun n => (measurable_pi_apply n).comp measurable_snd
                      rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmc']
                      have hsnd : (ℙ : Measure Ω).map Prod.snd = μ2 := by
                        show (μ1.prod μ2).map Prod.snd = μ2
                        rw [Measure.map_snd_prod, measure_univ, one_smul]
                      have hcl : ∀ n, (ℙ : Measure Ω).map (clock n) = expMeasure 1 := by
                        intro n
                        have : clock n = (fun ω2 : ℕ → ℝ => ω2 n) ∘ Prod.snd := rfl
                        rw [this, ← Measure.map_map (measurable_pi_apply n) measurable_snd, hsnd]
                        simp only [μ2]
                        rw [Measure.infinitePi_map_eval]
                      have : (fun (ω : Ω) (n : ℕ) => clock n ω) = Prod.snd := rfl
                      rw [this, hsnd]
                      simp_rw [hcl]
                      rfl
                    have hind : Indep (⨆ n, MeasurableSpace.comap (clock n) inferInstance)
                        (⨆ n, MeasurableSpace.comap (Y n) ⊤) ℙ := by
                      letI mS : MeasurableSpace S := ⊤
                      have hchm : ∀ (n : ℕ) (x : S), Measurable (fun ω1 : ℕ → ℕ → ℕ => chain x ω1 n) := by
                        intro n
                        induction n with
                        | zero => intro x; exact measurable_const
                        | succ n ih =>
                          intro x
                          have hsh : Measurable (fun ω1 : ℕ → ℕ → ℕ => fun m => ω1 (m + 1)) :=
                            measurable_pi_lambda _ (fun m => measurable_pi_apply (m + 1))
                          have hF : Measurable (fun p : (ℕ → ℕ → ℕ) × ℕ => chain (dec p.2) (fun m => p.1 (m + 1)) n) :=
                            measurable_from_prod_countable_left (fun m => (ih (dec m)).comp hsh)
                          have hg : Measurable (fun ω1 : ℕ → ℕ → ℕ => (ω1, ω1 0 (enc x))) :=
                            measurable_id.prodMk ((measurable_pi_apply (enc x)).comp (measurable_pi_apply 0))
                          exact hF.comp hg
                      have hfst : IndepFun (Prod.fst : Ω → (ℕ → ℕ → ℕ)) (Prod.snd : Ω → (ℕ → ℝ)) ℙ := by
                        show IndepFun (fun ω : Ω => id ω.1) (fun ω : Ω => id ω.2) (μ1.prod μ2)
                        exact indepFun_prod measurable_id measurable_id
                      refine indep_of_indep_of_le (hfst.symm) ?_ ?_
                      · refine iSup_le fun n => ?_
                        have : clock n = (fun ω2 : ℕ → ℝ => ω2 n) ∘ Prod.snd := rfl
                        rw [this, ← MeasurableSpace.comap_comp]
                        exact MeasurableSpace.comap_mono (measurable_pi_apply n).comap_le
                      · refine iSup_le fun n => ?_
                        have : Y n = (fun ω1 : ℕ → ℕ → ℕ => chain i ω1 n) ∘ Prod.fst := rfl
                        rw [this, ← MeasurableSpace.comap_comp]
                        exact MeasurableSpace.comap_mono (hchm n i).comap_le
                    have hae := hne i Ω Y clock hmY hmc hjc hY0 hexp hiid hind
                    -- PART A2
                    have hsplit : ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν],
                        (Measure.infinitePi (fun _ : ℕ => ν)).map (fun ω : ℕ → X => (ω 0, fun m => ω (m+1))) =
                          ν.prod (Measure.infinitePi (fun _ : ℕ => ν)) := by
                      intro X _ ν _
                      have hI : iIndepFun (fun (i : ℕ) (ω : ℕ → X) => ω i) (Measure.infinitePi (fun _ : ℕ => ν)) :=
                        iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
                      have hind : IndepFun (fun ω : ℕ → X => ω 0) (fun ω m => ω (m+1))
                          (Measure.infinitePi (fun _ : ℕ => ν)) := by
                        rw [iIndepFun_iff_iIndep] at hI
                        have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hI
                          (S := {0}) (T := {i | 0 < i}) (by simp [Set.disjoint_left])
                        rw [IndepFun_iff_Indep]
                        refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
                        · exact le_iSup₂ (f := fun i (_ : i ∈ ({0} : Set ℕ)) =>
                            MeasurableSpace.comap (fun ω : ℕ → X => ω i) inferInstance) 0 rfl
                        · refine @Measurable.comap_le _ _ _ _ _ (@measurable_pi_lambda _ _ _
                            (⨆ i ∈ {i : ℕ | 0 < i}, MeasurableSpace.comap (fun ω : ℕ → X => ω i) inferInstance) _ _
                            fun j => ?_)
                          exact measurable_iff_comap_le.mpr (le_iSup₂ (f := fun i (_ : i ∈ {i : ℕ | 0 < i}) =>
                            MeasurableSpace.comap (fun ω : ℕ → X => ω i) inferInstance) (j+1) (Nat.succ_pos j))
                      rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
                        (measurable_pi_lambda _ fun j => measurable_pi_apply (j+1)).aemeasurable, Measure.infinitePi_map_eval]
                      congr 1
                      exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) (f := Nat.succ)
                        Nat.succ_injective
                    have hexpint : ∀ r : ℝ, 0 < r → ∫⁻ t, ENNReal.ofReal (Real.exp (-(t / r))) ∂(expMeasure 1) =
                        ENNReal.ofReal r / (1 + ENNReal.ofReal r) := by
                      intro r hr
                      set c := 1 + 1/r with hc_def
                      have hc : 0 < c := by positivity
                      rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _
                        (show Measurable (gammaPDF 1 1) from (measurable_gammaPDFReal 1 1).ennreal_ofReal)
                        (by fun_prop)]
                      have hpt : ∀ t, (gammaPDF 1 1 * fun t => ENNReal.ofReal (Real.exp (-(t / r)))) t =
                          ENNReal.ofReal (1/c) * exponentialPDF c t := by
                        intro t
                        rcases lt_or_ge t 0 with ht | ht
                        · simp [Pi.mul_apply, exponentialPDF_of_neg ht, gammaPDF_of_neg ht]
                        · rw [exponentialPDF_of_nonneg ht, Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
                          change exponentialPDF 1 t * _ = _
                          rw [exponentialPDF_of_nonneg ht, ← ENNReal.ofReal_mul (by positivity)]
                          congr 1
                          rw [hc_def]
                          field_simp
                          rw [← Real.exp_add]
                          congr 1
                          field_simp
                          ring
                      simp_rw [hpt]
                      rw [lintegral_const_mul _ (show Measurable (exponentialPDF c) from (measurable_gammaPDFReal 1 c).ennreal_ofReal),
                        lintegral_exponentialPDF_eq_one hc, mul_one]
                      have : 1 / c = r / (1 + r) := by rw [hc_def]; field_simp; ring
                      rw [this, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add zero_le_one hr.le,
                        ENNReal.ofReal_one]
                    letI mS : MeasurableSpace S := ⊤
                    haveI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
                    let sh1 : (ℕ → ℕ → ℕ) → (ℕ → ℕ → ℕ) := fun ω m => ω (m+1)
                    let sh2 : (ℕ → ℝ) → (ℕ → ℝ) := fun ω m => ω (m+1)
                    let σ : S → ℕ → Ω → ℝ := fun x N ω => ProcessingNetworks.Stability.jumpTime rate
                      (fun n (ω : Ω) => chain x ω.1 n) (fun n (ω : Ω) => ω.2 n) N ω
                    have hσS : ∀ N x (ω : Ω), σ x (N+1) ω =
                        ω.2 0 / rate x + σ (dec (ω.1 0 (enc x))) N (sh1 ω.1, sh2 ω.2) := by
                      intro N
                      induction N with
                      | zero => intro x ω; simp [σ, ProcessingNetworks.Stability.jumpTime, hchain0]
                      | succ N ih =>
                        intro x ω
                        have e1 : σ x (N+1+1) ω = σ x (N+1) ω + ω.2 (N+1) / rate (chain x ω.1 (N+1)) := rfl
                        have e2 : σ (dec (ω.1 0 (enc x))) (N+1) (sh1 ω.1, sh2 ω.2) =
                            σ (dec (ω.1 0 (enc x))) N (sh1 ω.1, sh2 ω.2) + ω.2 (N+1) / rate (chain x ω.1 (N+1)) :=
                          rfl
                        rw [e1, e2, ih]; ring
                    have hchainm : ∀ n, Measurable (fun p : S × (ℕ → ℕ → ℕ) => chain p.1 p.2 n) := by
                      intro n
                      induction n with
                      | zero => exact measurable_fst
                      | succ n ih =>
                        have : (fun p : S × (ℕ → ℕ → ℕ) => chain p.1 p.2 (n+1)) =
                            (fun p : S × (ℕ → ℕ → ℕ) => chain p.1 p.2 n) ∘
                              (fun p => (dec (p.2 0 (enc p.1)), sh1 p.2)) := rfl
                        rw [this]
                        refine ih.comp (Measurable.prodMk ?_ ?_)
                        · exact measurable_from_prod_countable_right (fun x => (measurable_of_countable dec).comp
                            ((measurable_pi_apply (enc x)).comp (measurable_pi_apply 0)))
                        · exact measurable_pi_lambda _ fun m => (measurable_pi_apply (m+1)).comp measurable_snd
                    have hσm : ∀ N, Measurable (fun p : S × Ω => σ p.1 N p.2) := by
                      intro N
                      induction N with
                      | zero => exact measurable_const
                      | succ N ih =>
                        have : (fun p : S × Ω => σ p.1 (N+1) p.2) =
                            fun p => σ p.1 N p.2 + p.2.2 N / rate (chain p.1 p.2.1 N) := rfl
                        rw [this]
                        refine ih.add (Measurable.div ?_ ?_)
                        · exact (measurable_pi_apply N).comp (measurable_snd.comp measurable_snd)
                        · exact measurable_from_top.comp
                            ((hchainm N).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
                    have hσm' : ∀ x N, Measurable (σ x N) := fun x N =>
                      (hσm N).comp (measurable_const.prodMk measurable_id)
                    let f : ℕ → S → ℝ≥0∞ := fun N x =>
                      ∫⁻ ω, ENNReal.ofReal (Real.exp (-σ x N ω)) ∂(μ1.prod μ2)
                    have hf_def : ∀ N x, f N x = ∫⁻ ω1, ∫⁻ ω2, ENNReal.ofReal (Real.exp (-σ x N (ω1, ω2))) ∂μ2 ∂μ1 :=
                      fun N x => lintegral_prod _ (Real.measurable_exp.comp (hσm' x N).neg).ennreal_ofReal.aemeasurable
                    have hf0 : ∀ x, f 0 x = 1 := by
                      intro x
                      simp [f, σ, ProcessingNetworks.Stability.jumpTime]
                    have hrec : ∀ N x, f (N+1) x =
                        ENNReal.ofReal (rate x) / (1 + ENNReal.ofReal (rate x)) * ∑' k, jump x k * f N k := by
                      intro N x
                      have hr := hrate x
                      have hcne : ENNReal.ofReal (rate x) / (1 + ENNReal.ofReal (rate x)) ≠ ⊤ :=
                        ENNReal.div_ne_top ENNReal.ofReal_ne_top (by positivity)
                      have hmap2 : ∀ F : ℝ × (ℕ → ℝ) → ℝ≥0∞, Measurable F →
                          ∫⁻ ω2, F (ω2 0, sh2 ω2) ∂μ2 = ∫⁻ q, F q ∂((expMeasure 1).prod μ2) := by
                        intro F hF
                        show ∫⁻ ω2, F (ω2 0, fun m => ω2 (m+1)) ∂(Measure.infinitePi fun _ => expMeasure 1) =
                          ∫⁻ q, F q ∂((expMeasure 1).prod (Measure.infinitePi fun _ => expMeasure 1))
                        rw [← hsplit, lintegral_map hF ((measurable_pi_apply 0).prodMk
                          (measurable_pi_lambda _ fun m => measurable_pi_apply (m+1)))]
                      have hmap1 : ∀ F : (ℕ → ℕ) × (ℕ → ℕ → ℕ) → ℝ≥0∞, Measurable F →
                          ∫⁻ ω1, F (ω1 0, sh1 ω1) ∂μ1 = ∫⁻ q, F q ∂((Measure.infinitePi κ).prod μ1) := by
                        intro F hF
                        show ∫⁻ ω1, F (ω1 0, fun m => ω1 (m+1)) ∂(Measure.infinitePi fun _ => Measure.infinitePi κ) =
                          ∫⁻ q, F q ∂((Measure.infinitePi κ).prod
                            (Measure.infinitePi fun _ => Measure.infinitePi κ))
                        rw [← hsplit, lintegral_map hF ((measurable_pi_apply 0).prodMk
                          (measurable_pi_lambda _ fun m => measurable_pi_apply (m+1)))]
                      have hGm : Measurable (fun p : S × (ℕ → ℕ → ℕ) =>
                          ∫⁻ w, ENNReal.ofReal (Real.exp (-σ p.1 N (p.2, w))) ∂μ2) := by
                        refine Measurable.lintegral_prod_right' (f := fun q : (S × (ℕ → ℕ → ℕ)) × (ℕ → ℝ) =>
                          ENNReal.ofReal (Real.exp (-σ q.1.1 N (q.1.2, q.2)))) ?_
                        exact (Real.measurable_exp.comp ((hσm N).comp (measurable_fst.fst.prodMk
                          (measurable_fst.snd.prodMk measurable_snd))).neg).ennreal_ofReal
                      have hinner : ∀ ω1, ∫⁻ ω2, ENNReal.ofReal (Real.exp (-σ x (N+1) (ω1, ω2))) ∂μ2 =
                          ENNReal.ofReal (rate x) / (1 + ENNReal.ofReal (rate x)) *
                            ∫⁻ w, ENNReal.ofReal (Real.exp (-σ (dec (ω1 0 (enc x))) N (sh1 ω1, w))) ∂μ2 := by
                        intro ω1
                        have hFm : Measurable (fun q : ℝ × (ℕ → ℝ) => ENNReal.ofReal (Real.exp (-(q.1 / rate x))) *
                            ENNReal.ofReal (Real.exp (-σ (dec (ω1 0 (enc x))) N (sh1 ω1, q.2)))) := by
                          have h1 : Measurable (fun q : ℝ × (ℕ → ℝ) => ENNReal.ofReal (Real.exp (-(q.1 / rate x)))) :=
                            by fun_prop
                          have h2 : Measurable (fun q : ℝ × (ℕ → ℝ) =>
                              ENNReal.ofReal (Real.exp (-σ (dec (ω1 0 (enc x))) N (sh1 ω1, q.2)))) :=
                            (Real.measurable_exp.comp ((hσm' _ N).comp
                              (measurable_const.prodMk measurable_snd)).neg).ennreal_ofReal
                          exact h1.mul h2
                        have hpt : ∀ ω2, ENNReal.ofReal (Real.exp (-σ x (N+1) (ω1, ω2))) =
                            (fun q : ℝ × (ℕ → ℝ) => ENNReal.ofReal (Real.exp (-(q.1 / rate x))) *
                              ENNReal.ofReal (Real.exp (-σ (dec (ω1 0 (enc x))) N (sh1 ω1, q.2)))) (ω2 0, sh2 ω2) := by
                          intro ω2
                          rw [hσS]
                          simp only
                          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
                          congr 2; ring
                        refine (lintegral_congr hpt).trans ((hmap2 _ hFm).trans ?_)
                        rw [lintegral_prod _ hFm.aemeasurable]
                        simp only
                        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                        rw [lintegral_mul_const _
                          (show Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(t / rate x)))) by fun_prop),
                          hexpint _ hr]
                      have hsum : ∀ h : S → ℝ≥0∞, ∑' m, h (dec m) * κ (enc x) {m} = ∑' k, jump x k * h k := by
                        intro h
                        simp only [κ, hdec, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
                          PMF.map_apply]
                        simp_rw [← ENNReal.tsum_mul_left]
                        rw [ENNReal.tsum_comm]
                        congr 1; ext k
                        rw [tsum_eq_single (enc k) (fun m hm => by simp [hm])]
                        simp [hdec, mul_comm]
                      rw [hf_def, lintegral_congr hinner, lintegral_const_mul' _ _ hcne]
                      congr 1
                      have hm : Measurable (fun q : (ℕ → ℕ) × (ℕ → ℕ → ℕ) =>
                          ∫⁻ w, ENNReal.ofReal (Real.exp (-σ (dec (q.1 (enc x))) N (q.2, w))) ∂μ2) :=
                        hGm.comp (((measurable_of_countable dec).comp
                          ((measurable_pi_apply (enc x)).comp measurable_fst)).prodMk measurable_snd)
                      refine ((hmap1 _ hm).trans ?_).trans (hsum (f N))
                      rw [lintegral_prod _ hm.aemeasurable]
                      simp only
                      have e3 : ∀ a : ℕ → ℕ, ∫⁻ w1, ∫⁻ w, ENNReal.ofReal (Real.exp (-σ (dec (a (enc x))) N (w1, w)))
                          ∂μ2 ∂μ1 = f N (dec (a (enc x))) := fun a => (hf_def N _).symm
                      simp_rw [e3]
                      rw [← lintegral_map (measurable_of_countable (fun m => f N (dec m)))
                        (measurable_pi_apply (enc x)), Measure.infinitePi_map_eval, lintegral_countable']
                    have hvf : ∀ N x, v N x = f N x := by
                      intro N
                      induction N with
                      | zero => intro x; rw [hv0, hf0]
                      | succ N ih => intro x; rw [hvs, hrec]; simp_rw [ih]
                    have hpos : ∀ᵐ ω ∂(μ1.prod μ2), ∀ n, 0 < ω.2 n := by
                      rw [ae_all_iff]; intro n
                      have h1 := hexp n 0 le_rfl
                      simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h1
                      have hms : MeasurableSet {ω : Ω | 0 < clock n ω} :=
                        measurableSet_lt measurable_const ((measurable_pi_apply n).comp measurable_snd)
                      rw [ae_iff]
                      exact (prob_compl_eq_zero_iff hms).mpr h1
                    have hnonneg : ∀ ω : Ω, (∀ n, 0 < ω.2 n) → ∀ N, 0 ≤ σ i N ω := by
                      intro ω hω N
                      induction N with
                      | zero => exact le_rfl
                      | succ N ih =>
                        show 0 ≤ σ i N ω + ω.2 N / rate (chain i ω.1 N)
                        exact add_nonneg ih (div_nonneg (hω N).le (hrate _).le)
                    have hlim : Tendsto (fun N => f N i) atTop (𝓝 0) := by
                      have := tendsto_lintegral_of_dominated_convergence' (μ := μ1.prod μ2)
                        (F := fun N ω => ENNReal.ofReal (Real.exp (-σ i N ω))) (f := fun _ => 0) (fun _ => 1)
                        (fun N => ((Real.measurable_exp.comp (hσm' i N).neg).ennreal_ofReal).aemeasurable) ?_
                        (by simp) ?_
                      · simpa using this
                      · intro N
                        filter_upwards [hpos] with ω hω
                        rw [ENNReal.ofReal_le_one]
                        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnonneg ω hω N))
                      · filter_upwards [hae] with ω hω
                        have : Tendsto (fun N => Real.exp (-σ i N ω)) atTop (𝓝 0) :=
                          Real.tendsto_exp_neg_atTop_nhds_zero.comp hω
                        simpa using (ENNReal.tendsto_ofReal this)
                    exact hlim.congr (fun N => (hvf N i).symm)
                  open MeasureTheory Filter Topology ProbabilityTheory in
                  have lemB0 : ∀ (M : RegularCTMC S) (i j : S),
                      Continuous (fun t : ℝ => (M.transition t.toNNReal i j).toReal) := by
                    intro M i j
                    have key : ∀ a b : ℝ≥0, a ≤ b → |(M.transition b i j).toReal - (M.transition a i j).toReal|
                        ≤ 1 - (M.transition (b - a) i i).toReal := by
                      intro a b hab
                      have hb : b = (b - a) + a := (tsub_add_cancel_of_le hab).symm
                      generalize b - a = h at hb
                      subst hb
                      rw [M.transition_add h a i, PMF.bind_apply]
                      have hsum := ENNReal.tsum_eq_add_tsum_ite
                        (f := fun k => M.transition h i k * M.transition a k j) i
                      have hsum1 := ENNReal.tsum_eq_add_tsum_ite (f := fun k => M.transition h i k) i
                      rw [PMF.tsum_coe] at hsum1
                      obtain ⟨w, r, hsw, hsum1, hwr⟩ : ∃ w r : ℝ≥0∞,
                          (∑' k, M.transition h i k * M.transition a k j)
                            = M.transition h i i * M.transition a i j + w ∧
                          1 = M.transition h i i + r ∧ w ≤ r := by
                        refine ⟨_, _, hsum, hsum1, ENNReal.tsum_le_tsum (fun k => ?_)⟩
                        split_ifs
                        · exact le_rfl
                        · exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
                      rw [hsw]
                      have hx1 : M.transition h i i ≤ 1 := PMF.coe_le_one _ _
                      have hy1 : M.transition a i j ≤ 1 := PMF.coe_le_one _ _
                      have hxt : M.transition h i i ≠ ⊤ := PMF.apply_ne_top _ _
                      have hyt : M.transition a i j ≠ ⊤ := PMF.apply_ne_top _ _
                      have hrt : r ≠ ⊤ := by
                        intro hr; rw [hr, add_top] at hsum1; exact ENNReal.one_ne_top hsum1
                      have hwt : w ≠ ⊤ := ne_top_of_le_ne_top hrt hwr
                      have e1 : (1:ℝ) = (M.transition h i i).toReal + r.toReal := by
                        rw [← ENNReal.toReal_add hxt hrt, ← hsum1]; simp
                      have e2 : (M.transition h i i * M.transition a i j + w).toReal
                          = (M.transition h i i).toReal * (M.transition a i j).toReal + w.toReal := by
                        rw [ENNReal.toReal_add (ENNReal.mul_ne_top hxt hyt) hwt, ENNReal.toReal_mul]
                      have hwr' : w.toReal ≤ r.toReal := ENNReal.toReal_mono hrt hwr
                      have hx1' : (M.transition h i i).toReal ≤ 1 := by
                        have := ENNReal.toReal_mono ENNReal.one_ne_top hx1; simpa using this
                      have hy1' : (M.transition a i j).toReal ≤ 1 := by
                        have := ENNReal.toReal_mono ENNReal.one_ne_top hy1; simpa using this
                      have hx0 : 0 ≤ (M.transition h i i).toReal := ENNReal.toReal_nonneg
                      have hy0 : 0 ≤ (M.transition a i j).toReal := ENNReal.toReal_nonneg
                      have hw0 : 0 ≤ w.toReal := ENNReal.toReal_nonneg
                      rw [e2, abs_sub_le_iff]
                      constructor <;> nlinarith
                    have hc := (M.transition_generator i i).continuousWithinAt
                    rw [Metric.continuousWithinAt_iff] at hc
                    have h0 : (M.transition (Real.toNNReal 0) i i).toReal = 1 := by
                      simp [M.transition_zero]
                    rw [Metric.continuous_iff]
                    intro t ε hε
                    obtain ⟨δ, hδ, hδc⟩ := hc ε hε
                    refine ⟨δ, hδ, fun t' ht' => ?_⟩
                    rw [Real.dist_eq]
                    have hlip : ∀ a b : ℝ≥0, a ≤ b → ((b : ℝ) - a) < δ →
                        |(M.transition b i j).toReal - (M.transition a i j).toReal| < ε := by
                      intro a b hab hd
                      refine lt_of_le_of_lt (key a b hab) ?_
                      have hmem : ((b - a : ℝ≥0) : ℝ) ∈ Set.Ici (0:ℝ) := NNReal.coe_nonneg _
                      have hdist : dist ((b - a : ℝ≥0) : ℝ) 0 < δ := by
                        rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_sub hab]
                        exact hd
                      have := hδc hmem hdist
                      rw [h0, Real.toNNReal_coe, Real.dist_eq] at this
                      have := (abs_lt.mp this).1
                      linarith
                    have hd : |(t'.toNNReal : ℝ) - t.toNNReal| < δ := by
                      refine lt_of_le_of_lt ?_ (by rw [Real.dist_eq] at ht'; exact ht')
                      simp only [Real.coe_toNNReal']
                      exact abs_max_sub_max_le_abs t' t 0
                    rcases le_total t.toNNReal t'.toNNReal with hle | hle
                    · exact hlip _ _ hle (lt_of_le_of_lt (le_abs_self _) hd)
                    · rw [abs_sub_comm]
                      refine hlip _ _ hle (lt_of_le_of_lt (le_abs_self _) ?_)
                      rw [abs_sub_comm]; exact hd
                  open MeasureTheory Filter Topology ProbabilityTheory in
                  have lemB : ∀ (M : RegularCTMC S)
                      (hcont : ∀ i j, Continuous (fun t : ℝ => (M.transition t.toNNReal i j).toReal))
                      (R : S → S → ℝ≥0∞)
                      (hR : ∀ i j, R i j = ∫⁻ t in Set.Ioi (0:ℝ),
                        ENNReal.ofReal (Real.exp (-t)) * M.transition t.toNNReal i j),
                      (∀ i, ∑' j, R i j = 1) ∧
                      ∀ i j, (if i = j then (1:ℝ≥0∞) else 0) +
                          ∑' k, ENNReal.ofReal (holdRate M.generator i) *
                            ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator i k * R k j ≤
                        (1 + ENNReal.ofReal (holdRate M.generator i)) * R i j := by
                    intro M hcont R hR
                    have hPfin : ∀ (t : ℝ≥0) a b, M.transition t a b ≠ ⊤ := fun t a b => PMF.apply_ne_top _ _
                    have hPeq : ∀ (t : ℝ) a b, M.transition t.toNNReal a b =
                        ENNReal.ofReal ((M.transition t.toNNReal a b).toReal) :=
                      fun t a b => (ENNReal.ofReal_toReal (hPfin _ a b)).symm
                    have hmeas : ∀ a b, Measurable (fun t : ℝ => M.transition t.toNNReal a b) := by
                      intro a b
                      have := (hcont a b).measurable.ennreal_ofReal
                      convert this using 1
                      funext t
                      exact hPeq t a b
                    have hfmeas : ∀ a b, Measurable (fun t : ℝ =>
                        ENNReal.ofReal (Real.exp (-t)) * M.transition t.toNNReal a b) :=
                      fun a b => (Real.measurable_exp.comp measurable_neg).ennreal_ofReal.mul (hmeas a b)
                    have hexp1 : ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
                      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
                        (ae_of_all _ fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
                    have h1 : ∀ a, ∑' b, R a b = 1 := by
                      intro a
                      simp_rw [hR]
                      rw [← lintegral_tsum (fun b => (hfmeas a b).aemeasurable)]
                      simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
                      exact hexp1
                    have hRfin : ∀ a b, R a b ≠ ⊤ := fun a b =>
                      ne_top_of_le_ne_top ENNReal.one_ne_top (h1 a ▸ ENNReal.le_tsum b)
                    refine ⟨h1, ?_⟩
                    intro i j
                    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ≥0∞,
                        f = fun u => ENNReal.ofReal (Real.exp (-u)) * M.transition u.toNNReal i j := ⟨_, rfl⟩
                    -- key identity
                    have hkey : ∀ h : ℝ, 0 < h → ENNReal.ofReal (Real.exp h) * R i j =
                        ENNReal.ofReal (Real.exp h) * (∫⁻ u in Set.Ioc 0 h, f u) +
                          ∑' k, M.transition h.toNNReal i k * R k j := by
                      intro h hh
                      have hsplit : R i j = (∫⁻ u in Set.Ioc 0 h, f u) + ∫⁻ u in Set.Ioi h, f u := by
                        rw [hR, ← Set.Ioc_union_Ioi_eq_Ioi hh.le,
                          lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same, hf]
                      have e1 : ∑' k, M.transition h.toNNReal i k * R k j =
                          ∫⁻ t in Set.Ioi (0:ℝ), ∑' k, M.transition h.toNNReal i k *
                            (ENNReal.ofReal (Real.exp (-t)) * M.transition t.toNNReal k j) := by
                        rw [lintegral_tsum (fun k => ((hfmeas k j).const_mul _).aemeasurable)]
                        congr 1; funext k
                        rw [hR, lintegral_const_mul _ (hfmeas k j)]
                      have e2 : ∫⁻ t in Set.Ioi (0:ℝ), ∑' k, M.transition h.toNNReal i k *
                            (ENNReal.ofReal (Real.exp (-t)) * M.transition t.toNNReal k j) =
                          ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp h) * f (h + t) := by
                        refine setLIntegral_congr_fun measurableSet_Ioi ?_
                        intro t ht
                        simp only [hf]
                        rw [Real.toNNReal_add hh.le (le_of_lt ht), M.transition_add, PMF.bind_apply,
                          ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
                        congr 1; funext k
                        rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                          ← Real.exp_add]
                        have : h + -(h + t) = -t := by ring
                        rw [this]; ring
                      have e3 : ∫⁻ t in Set.Ioi (0:ℝ), f (h + t) = ∫⁻ u in Set.Ioi h, f u := by
                        rw [(measurePreserving_add_left volume h).setLIntegral_comp_emb
                          (MeasurableEquiv.addLeft h).measurableEmbedding, Set.image_const_add_Ioi, add_zero]
                      rw [e1, e2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e3]
                      conv_lhs => rw [hsplit]
                      rw [mul_add]
                    -- real quantities
                    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
                        g = fun u => Real.exp (-u) * (M.transition u.toNNReal i j).toReal := ⟨_, rfl⟩
                    have hgc : Continuous g := by
                      rw [hg]; exact (Real.continuous_exp.comp continuous_neg).mul (hcont i j)
                    have hgnn : ∀ u, 0 ≤ g u := fun u => by
                      rw [hg]; exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
                    obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, a = fun h => ∫ u in (0:ℝ)..h, g u := ⟨_, rfl⟩
                    have ha0 : a 0 = 0 := by rw [ha]; exact intervalIntegral.integral_same
                    have hann : ∀ h : ℝ, 0 < h → 0 ≤ a h := fun h hh => by
                      rw [ha]; exact intervalIntegral.integral_nonneg hh.le (fun u _ => hgnn u)
                    have hA : ∀ h : ℝ, 0 < h → ∫⁻ u in Set.Ioc 0 h, f u = ENNReal.ofReal (a h) := by
                      intro h hh
                      rw [ha]
                      simp only
                      rw [intervalIntegral.integral_of_le hh.le, ofReal_integral_eq_lintegral_ofReal
                        ((hgc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) (ae_of_all _ hgnn)]
                      congr 1; funext u
                      rw [hf, hg]; simp only
                      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hPfin _ _ _)]
                    -- finite inequality
                    have hfin : ∀ F : Finset S, i ∉ F → ∀ h : ℝ, 0 < h →
                        ∑ k ∈ F, (M.transition h.toNNReal i k).toReal * (R k j).toReal
                          + (M.transition h.toNNReal i i).toReal * (R i j).toReal + Real.exp h * a h
                          ≤ Real.exp h * (R i j).toReal := by
                      intro F hiF h hh
                      have hE : ∑ k ∈ F, M.transition h.toNNReal i k * R k j + M.transition h.toNNReal i i * R i j
                          + ENNReal.ofReal (Real.exp h) * ENNReal.ofReal (a h) ≤
                            ENNReal.ofReal (Real.exp h) * R i j := by
                        rw [hkey h hh, hA h hh, add_comm _ (ENNReal.ofReal _ * _)]
                        gcongr
                        have := ENNReal.sum_le_tsum (f := fun k => M.transition h.toNNReal i k * R k j)
                          (insert i F)
                        simp only [Finset.sum_insert hiF] at this
                        rw [add_comm]; exact this
                      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hRfin i j)) hE
                      rw [ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_sum] at this
                      · simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
                          ENNReal.toReal_ofReal (hann h hh)] at this
                        exact this
                      all_goals simp [ne_eq, ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.sum_eq_top,
                        hPfin, hRfin]
                    -- limits
                    have hslope : ∀ k, Tendsto (slope (fun t : ℝ => (M.transition t.toNNReal i k).toReal) 0)
                        (𝓝[>] 0) (𝓝 (M.generator i k)) := fun k =>
                      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
                        ((M.transition_generator i k).mono Set.Ioi_subset_Ici_self)
                    have hexps : Tendsto (slope Real.exp 0) (𝓝[>] 0) (𝓝 1) := by
                      have := (Real.hasDerivAt_exp 0).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
                      rwa [Real.exp_zero] at this
                    have has : Tendsto (slope a 0) (𝓝[>] 0) (𝓝 (g 0)) := by
                      rw [ha]
                      exact (hgc.integral_hasStrictDerivAt 0 0).hasDerivAt.tendsto_slope.mono_left
                        (nhdsGT_le_nhdsNE 0)
                    have hP0 : ∀ k, (M.transition (0:ℝ).toNNReal i k).toReal = if k = i then 1 else 0 := by
                      intro k; rw [Real.toNNReal_zero, M.transition_zero, PMF.pure_apply]; split_ifs <;> simp
                    have hreal : ∀ F : Finset S, i ∉ F → ∑ k ∈ F, M.generator i k * (R k j).toReal ≤
                        (R i j).toReal * (1 - M.generator i i) - Real.exp 0 * g 0 := by
                      intro F hiF
                      refine le_of_tendsto_of_tendsto
                        (tendsto_finsetSum F fun k _ => (hslope k).mul_const ((R k j).toReal))
                        ((tendsto_const_nhds.mul (hexps.sub (hslope i))).sub
                          (((Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds).mul has)) ?_
                      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
                      have H := hfin F hiF h hh
                      simp only [slope_def_field, sub_zero]
                      rw [hP0 i, if_pos rfl, Real.exp_zero, ha0]
                      have hL : ∑ k ∈ F, ((M.transition h.toNNReal i k).toReal -
                          (M.transition (0:ℝ).toNNReal i k).toReal) / h * (R k j).toReal =
                          (∑ k ∈ F, (M.transition h.toNNReal i k).toReal * (R k j).toReal) / h := by
                        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k hk => ?_
                        rw [hP0 k, if_neg (fun e : k = i => hiF (e ▸ hk))]; ring
                      rw [hL]
                      have hRr : (R i j).toReal * ((Real.exp h - 1) / h -
                          ((M.transition h.toNNReal i i).toReal - 1) / h) - Real.exp h * ((a h - 0) / h) =
                          (Real.exp h * (R i j).toReal - (M.transition h.toNNReal i i).toReal * (R i j).toReal
                            - Real.exp h * a h) / h := by ring
                      rw [hRr]
                      exact div_le_div_of_nonneg_right (by linarith) hh.le
                    -- back to ENNReal
                    have hq : 0 < holdRate M.generator i := neg_pos.mpr (M.isGenerator.2.1 i)
                    have hG : ∀ k, ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator i k =
                        ENNReal.ofReal (jumpP M.generator i k) := fun k => rfl
                    have hg0 : g 0 = if i = j then 1 else 0 := by
                      rw [hg]; simp only [neg_zero, Real.exp_zero, one_mul]; rw [hP0 j]
                      by_cases e : i = j
                      · simp [e]
                      · simp [e, Ne.symm e]
                    rw [ENNReal.tsum_eq_iSup_sum, ENNReal.add_iSup]
                    refine iSup_le fun F => ?_
                    rw [← Finset.sum_erase F (a := i)
                      (by rw [hG, jumpP, if_pos rfl, ENNReal.ofReal_zero, mul_zero, zero_mul])]
                    have hterm : ∀ k ∈ F.erase i, ENNReal.ofReal (holdRate M.generator i) *
                        ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator i k * R k j =
                        ENNReal.ofReal (M.generator i k * (R k j).toReal) := by
                      intro k hk
                      have hki : k ≠ i := Finset.ne_of_mem_erase hk
                      rw [hG, jumpP, if_neg hki, ← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne',
                        ENNReal.ofReal_mul (M.isGenerator.1 i k (Ne.symm hki)), ENNReal.ofReal_toReal (hRfin k j)]
                    have hnn : ∀ k ∈ F.erase i, 0 ≤ M.generator i k * (R k j).toReal := fun k hk =>
                      mul_nonneg (M.isGenerator.1 i k (Ne.symm (Finset.ne_of_mem_erase hk))) ENNReal.toReal_nonneg
                    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hnn]
                    have H := hreal (F.erase i) (Finset.notMem_erase i F)
                    rw [Real.exp_zero, one_mul, hg0] at H
                    have hδ : (if i = j then (1:ℝ≥0∞) else 0) = ENNReal.ofReal (if i = j then 1 else 0) := by
                      split_ifs <;> simp
                    rw [hδ, ← ENNReal.ofReal_add (by split_ifs <;> norm_num) (Finset.sum_nonneg hnn)]
                    conv_rhs => rw [← ENNReal.ofReal_toReal (hRfin i j), ← ENNReal.ofReal_one,
                      ← ENNReal.ofReal_add zero_le_one hq.le, ← ENNReal.ofReal_mul (by linarith)]
                    apply ENNReal.ofReal_le_ofReal
                    unfold holdRate
                    linarith
                  open MeasureTheory Filter Topology ProbabilityTheory in
                  have lemC : ∀ (G : S → PMF S) (qe : S → ℝ≥0∞) (hq : ∀ i, qe i ≠ ⊤)
                      (pi : PMF S) (hpi : ∀ y, ∑' x, pi x * qe x * G x y = pi y * qe y)
                      (R : S → S → ℝ≥0∞) (hR1 : ∀ i, ∑' j, R i j = 1)
                      (hR2 : ∀ i j, (if i = j then (1:ℝ≥0∞) else 0) + ∑' k, qe i * G i k * R k j ≤
                        (1 + qe i) * R i j)
                      (hA : ∀ (v : ℕ → S → ℝ≥0∞), (∀ i, v 0 i = 1) →
                        (∀ N i, v (N+1) i = qe i / (1 + qe i) * ∑' k, G i k * v N k) →
                        ∀ i, Tendsto (fun N => v N i) atTop (𝓝 0)),
                      ∀ j, ∑' i, pi i * R i j = pi j := by
                    intro G qe hq pi hpi R hR1 hR2 hA
                    have hb0 : ∀ i, (1 + qe i) ≠ 0 := fun i => by simp
                    have hbt : ∀ i, (1 + qe i) ≠ ⊤ := fun i => by simp [hq i]
                    have hcd : ∀ i, qe i / (1 + qe i) + (1 + qe i)⁻¹ = 1 := by
                      intro i
                      rw [div_eq_mul_inv]
                      nth_rewrite 2 [← one_mul (1 + qe i)⁻¹]
                      rw [← add_mul, add_comm (qe i), ENNReal.mul_inv_cancel (hb0 i) (hbt i)]
                    have hdq : ∀ i, (1 + qe i)⁻¹ * qe i = qe i / (1 + qe i) := by
                      intro i; rw [div_eq_mul_inv, mul_comm]
                    -- Step 1
                    have h1 : ∀ i j, (1 + qe i)⁻¹ * (if i = j then (1:ℝ≥0∞) else 0) +
                        ∑' k, qe i / (1 + qe i) * G i k * R k j ≤ R i j := by
                      intro i j
                      have : (1 + qe i)⁻¹ * ((if i = j then (1:ℝ≥0∞) else 0) + ∑' k, qe i * G i k * R k j) ≤
                          (1 + qe i)⁻¹ * ((1 + qe i) * R i j) := by gcongr; exact hR2 i j
                      rw [← mul_assoc, ENNReal.inv_mul_cancel (hb0 i) (hbt i), one_mul, mul_add,
                        ← ENNReal.tsum_mul_left] at this
                      refine le_trans (le_of_eq ?_) this
                      congr 1
                      refine tsum_congr fun k => ?_
                      rw [← hdq]; ring
                    let F : ℕ → S → S → ℝ≥0∞ := fun N => Nat.rec (motive := fun _ => S → S → ℝ≥0∞) (fun _ _ => 0)
                      (fun _ FN i j => ( (1 + qe i)⁻¹ * (if i = j then (1:ℝ≥0∞) else 0) +
                        ∑' k, qe i / (1 + qe i) * G i k * FN k j : ℝ≥0∞)) N
                    have hF0 : ∀ i j, F 0 i j = 0 := fun _ _ => rfl
                    have hFs : ∀ N i j, F (N+1) i j = (1 + qe i)⁻¹ * (if i = j then (1:ℝ≥0∞) else 0) +
                        ∑' k, qe i / (1 + qe i) * G i k * F N k j := fun _ _ _ => rfl
                    clear_value F
                    let v : ℕ → S → ℝ≥0∞ := fun N => Nat.rec (motive := fun _ => S → ℝ≥0∞) (fun _ => 1)
                      (fun _ vN i => qe i / (1 + qe i) * ∑' k, G i k * vN k) N
                    have hv0 : ∀ i, v 0 i = 1 := fun _ => rfl
                    have hvs : ∀ N i, v (N+1) i = qe i / (1 + qe i) * ∑' k, G i k * v N k := fun _ _ => rfl
                    have hvlim := hA v hv0 hvs
                    clear_value v
                    have hδ : ∀ i : S, ∑' j : S, (if i = j then (1:ℝ≥0∞) else 0) = 1 := fun i => by simp
                    -- Step 2
                    have hFR : ∀ N i j, F N i j ≤ R i j := by
                      intro N; induction N with
                      | zero => intro i j; simp [hF0]
                      | succ N ih =>
                        intro i j; rw [hFs]; refine le_trans ?_ (h1 i j)
                        gcongr with k; exact ih k j
                    -- Step 3
                    have hrow : ∀ N i, ∑' j, F N i j + v N i = 1 := by
                      intro N; induction N with
                      | zero => intro i; simp [hF0, hv0]
                      | succ N ih =>
                        intro i
                        simp_rw [hFs]
                        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hδ, mul_one, hvs, ENNReal.tsum_comm]
                        simp_rw [mul_assoc, ENNReal.tsum_mul_left]
                        rw [add_assoc, ← mul_add, ← ENNReal.tsum_add]
                        simp_rw [← mul_add, ih, mul_one, PMF.tsum_coe, mul_one]
                        rw [add_comm, hcd]
                    -- Step 4
                    have hlast : ∀ N i j, F (N+1) i j = (1 + qe i)⁻¹ * (if i = j then (1:ℝ≥0∞) else 0) +
                        ∑' k, F N i k * qe k * G k j * (1 + qe j)⁻¹ := by
                      intro N; induction N with
                      | zero => intro i j; simp [hFs, hF0]
                      | succ N ih =>
                        intro i j
                        conv_rhs => enter [2, 1, k]; rw [hFs]
                        conv_lhs => rw [hFs]; enter [2, 1, k]; rw [ih]
                        congr 1
                        simp_rw [mul_add, add_mul, ENNReal.tsum_add]
                        congr 1
                        · simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
                          rw [tsum_eq_single j (fun b hb => if_neg hb), if_pos rfl,
                            tsum_eq_single i (fun b hb => if_neg (Ne.symm hb)), if_pos rfl]
                          simp only [div_eq_mul_inv]; ring
                        · simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
                          rw [ENNReal.tsum_comm]
                          refine tsum_congr fun k => tsum_congr fun l => ?_
                          ring
                    -- Step 5
                    have hpiF : ∀ N j, ∑' i, pi i * F N i j ≤ pi j := by
                      intro N; induction N with
                      | zero => intro j; simp [hF0]
                      | succ N ih =>
                        intro j
                        calc ∑' i, pi i * F (N+1) i j
                            = pi j * (1 + qe j)⁻¹ + ∑' k, (∑' i, pi i * F N i k) * (qe k * G k j * (1 + qe j)⁻¹) := by
                              simp_rw [hlast, mul_add]
                              rw [ENNReal.tsum_add]
                              congr 1
                              · simp only [mul_ite, mul_one, mul_zero]
                                rw [tsum_eq_single j (fun b hb => if_neg hb), if_pos rfl]
                              · simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
                                rw [ENNReal.tsum_comm]
                                refine tsum_congr fun k => tsum_congr fun l => ?_
                                ring
                          _ ≤ pi j * (1 + qe j)⁻¹ + ∑' k, pi k * (qe k * G k j * (1 + qe j)⁻¹) := by
                              gcongr with k; exact ih k
                          _ = pi j * (1 + qe j)⁻¹ + (∑' k, pi k * qe k * G k j) * (1 + qe j)⁻¹ := by
                              rw [← ENNReal.tsum_mul_right]; simp_rw [mul_assoc]
                          _ = pi j := by
                              rw [hpi j, mul_assoc, ← mul_add, mul_comm (qe j), hdq, add_comm, hcd, mul_one]
                    -- Step 6
                    have hRle : ∀ N i j, R i j ≤ F N i j + v N i := by
                      intro N i j
                      have hsplit : ∀ j', R i j' = F N i j' + (R i j' - F N i j') := fun j' =>
                        (add_tsub_cancel_of_le (hFR N i j')).symm
                      have hfin : ∑' j', F N i j' ≠ ⊤ :=
                        ne_top_of_le_ne_top ENNReal.one_ne_top ((le_self_add).trans_eq (hrow N i))
                      have hE : ∑' j', (R i j' - F N i j') = v N i := by
                        have h := hR1 i
                        rw [tsum_congr hsplit, ENNReal.tsum_add, ← hrow N i] at h
                        exact (ENNReal.add_right_inj hfin).1 h
                      calc R i j = F N i j + (R i j - F N i j) := hsplit j
                        _ ≤ F N i j + v N i := by
                          gcongr; rw [← hE]; exact ENNReal.le_tsum (f := fun j' => R i j' - F N i j') j
                    have hlimit : Tendsto (fun N => ∑' i, pi i * v N i) atTop (𝓝 0) := by
                      let _ : MeasurableSpace S := ⊤
                      have hvle : ∀ N i, v N i ≤ 1 := fun N i => (le_add_self).trans_eq (hrow N i)
                      have := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
                        (F := fun N i => pi i * v N i) (f := fun _ => 0) (fun i => pi i)
                        (fun _ => measurable_from_top)
                        (fun N => ae_of_all _ (fun i => by
                          show pi i * v N i ≤ pi i
                          exact mul_le_of_le_one_right (zero_le) (hvle N i)))
                        (by rw [lintegral_count]; simp)
                        (ae_of_all _ (fun i => by
                          simpa using ENNReal.Tendsto.const_mul (hvlim i) (Or.inr (PMF.apply_ne_top pi i))))
                      simpa [lintegral_count] using this
                    have hle : ∀ j, ∑' i, pi i * R i j ≤ pi j := by
                      intro j
                      refine ge_of_tendsto' (by simpa using (tendsto_const_nhds (x := pi j)).add hlimit) (fun N => ?_)
                      calc ∑' i, pi i * R i j ≤ ∑' i, (pi i * F N i j + pi i * v N i) :=
                            ENNReal.tsum_le_tsum fun i => by rw [← mul_add]; gcongr; exact hRle N i j
                        _ = ∑' i, pi i * F N i j + ∑' i, pi i * v N i := ENNReal.tsum_add
                        _ ≤ pi j + ∑' i, pi i * v N i := by gcongr; exact hpiF N j
                    -- Step 7
                    have htot : ∑' j, ∑' i, pi i * R i j = 1 := by
                      rw [ENNReal.tsum_comm]
                      simp_rw [ENNReal.tsum_mul_left, hR1, mul_one, PMF.tsum_coe]
                    intro j
                    by_contra hne
                    have hlt := ENNReal.tsum_lt_tsum (f := fun j => ∑' i, pi i * R i j) (g := pi)
                      (by rw [htot]; exact ENNReal.one_ne_top) hle (lt_of_le_of_ne (hle j) hne)
                    rw [htot, PMF.tsum_coe] at hlt
                    exact lt_irrefl _ hlt
                  open MeasureTheory Filter Topology ProbabilityTheory in
                  have lemD : ∀ (M : RegularCTMC S) (pi : PMF S)
                      (hcont : ∀ i j, Continuous (fun t : ℝ => (M.transition t.toNNReal i j).toReal))
                      (R : S → S → ℝ≥0∞)
                      (hR : ∀ i j, R i j = ∫⁻ t in Set.Ioi (0:ℝ),
                        ENNReal.ofReal (Real.exp (-t)) * M.transition t.toNNReal i j)
                      (hpiR : ∀ j, ∑' i, pi i * R i j = pi j),
                      ∀ s : ℝ≥0, pi.bind (M.transition s) = pi := by
                    intro M pi hcont R hR hpiR
                    -- measurability of transition entries
                    have hmeasP : ∀ i k, Measurable (fun t : ℝ => M.transition t.toNNReal i k) := by
                      intro i k
                      have : (fun t : ℝ => M.transition t.toNNReal i k)
                          = fun t => ENNReal.ofReal ((M.transition t.toNNReal i k).toReal) := by
                        funext t; rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
                      rw [this]; exact (hcont i k).measurable.ennreal_ofReal
                    have hmeasB : ∀ k, Measurable (fun t : ℝ => (pi.bind (M.transition t.toNNReal)) k) := by
                      intro k
                      simp_rw [PMF.bind_apply]
                      exact Measurable.tsum (fun i => (hmeasP i k).const_mul _)
                    have hmeasE : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) :=
                      (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
                    have hmeasEP : ∀ i k, Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) *
                        M.transition t.toNNReal i k) := fun i k => hmeasE.mul (hmeasP i k)
                    have hmeasEB : ∀ k, Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) *
                        (pi.bind (M.transition t.toNNReal)) k) := fun k => hmeasE.mul (hmeasB k)
                    -- pi R = pi in integral form
                    have h2 : ∀ k, ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
                        (pi.bind (M.transition t.toNNReal)) k = pi k := by
                      intro k
                      simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
                      rw [lintegral_tsum (fun i => (show Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) *
                        (pi i * M.transition t.toNNReal i k)) from hmeasE.mul ((hmeasP i k).const_mul _)).aemeasurable)]
                      rw [← hpiR k]
                      congr 1; funext i
                      rw [hR i k, ← lintegral_const_mul _ (hmeasEP i k)]
                      congr 1; funext t; ring
                    intro s0
                    ext j
                    -- the shifted identity
                    have h3 : ∀ s : ℝ≥0, ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
                        (pi.bind (M.transition (t.toNNReal + s))) j = (pi.bind (M.transition s)) j := by
                      intro s
                      have hb : ∀ a : ℝ≥0, pi.bind (M.transition (a + s)) = (pi.bind (M.transition a)).bind (M.transition s) := by
                        intro a; rw [PMF.bind_bind]; congr 1; funext i; exact M.transition_add a s i
                      simp_rw [hb, PMF.bind_apply _ _ j, ← ENNReal.tsum_mul_left]
                      rw [lintegral_tsum (fun k => (show Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) *
                        ((pi.bind (M.transition t.toNNReal)) k * M.transition s k j)) from
                          hmeasE.mul ((hmeasB k).mul_const _)).aemeasurable)]
                      congr 1; funext k
                      rw [← h2 k, ← lintegral_mul_const _ (hmeasEB k)]
                      congr 1; funext t; ring
                    -- real-valued function
                    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ u, g u = ((pi.bind (M.transition u.toNNReal)) j).toReal :=
                      ⟨_, fun u => rfl⟩
                    have hPle : ∀ (p : PMF S) k, (p k).toReal ≤ 1 := fun p k =>
                      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one p k)
                    have hgeq : ∀ u, g u = ∑' i, (pi i).toReal * (M.transition u.toNNReal i j).toReal := by
                      intro u
                      rw [hg, PMF.bind_apply, ENNReal.tsum_toReal_eq (fun i => ENNReal.mul_ne_top
                        (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
                      simp_rw [ENNReal.toReal_mul]
                    have hgc : Continuous g := by
                      have : g = fun u => ∑' i, (pi i).toReal * (M.transition u.toNNReal i j).toReal := funext hgeq
                      rw [this]
                      refine continuous_tsum (u := fun i => (pi i).toReal) (fun i => (hcont i j).const_mul _) ?_ ?_
                      · exact ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
                      · intro i u
                        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
                        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hPle _ _)
                    have hg0 : ∀ u, 0 ≤ g u := fun u => by rw [hg]; exact ENNReal.toReal_nonneg
                    have hg1 : ∀ u, g u ≤ 1 := fun u => by rw [hg]; exact hPle _ _
                    -- real identity
                    have h4 : ∀ s : ℝ, 0 ≤ s → g s = ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * g (t + s) := by
                      intro s hs
                      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall
                        (fun t => mul_nonneg (Real.exp_pos _).le (hg0 _)))
                        ((Real.continuous_exp.comp continuous_neg).mul
                          (hgc.comp (continuous_add_const s))).aestronglyMeasurable]
                      rw [hg, ← h3 s.toNNReal]
                      congr 1
                      refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
                      rw [hg, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
                        Real.toNNReal_add (le_of_lt ht) hs]
                    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ u, φ u = Real.exp (-u) * g u := ⟨_, fun u => rfl⟩
                    have hφc : Continuous φ := by
                      have : φ = fun u => Real.exp (-u) * g u := funext hφ
                      rw [this]; exact (Real.continuous_exp.comp continuous_neg).mul hgc
                    have hφi : ∀ c, IntegrableOn φ (Set.Ioi c) := fun c =>
                      (integrableOn_exp_neg_Ioi c).mono' hφc.aestronglyMeasurable (ae_of_all _ (fun u => by
                        rw [hφ, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                          abs_of_nonneg (hg0 u)]
                        exact mul_le_of_le_one_right (Real.exp_pos _).le (hg1 u)))
                    have hsub : ∀ s, ∫ t in Set.Ioi (0:ℝ), φ (t + s) = ∫ u in Set.Ioi s, φ u := by
                      intro s
                      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
                        ← integral_add_right_eq_self (μ := volume) (Set.indicator (Set.Ioi s) φ) s]
                      congr 1; funext t
                      simp only [Set.indicator, Set.mem_Ioi]
                      by_cases h : 0 < t
                      · rw [if_pos h, if_pos (by linarith)]
                      · rw [if_neg h, if_neg (by linarith)]
                    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∫ u in Set.Ioi (0:ℝ), φ u := ⟨_, rfl⟩
                    have hkey : ∀ s, 0 ≤ s → φ s = C - ∫ u in (0:ℝ)..s, φ u := by
                      intro s hs
                      have e1 : φ s = ∫ t in Set.Ioi (0:ℝ), φ (t + s) := by
                        rw [hφ s, h4 s hs, ← integral_const_mul]
                        congr 1; funext t; rw [hφ, neg_add, Real.exp_add]; ring
                      rw [e1, hsub, hC, ← intervalIntegral.integral_interval_add_Ioi (hφi 0) (hφi s)]; ring
                    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ u, ψ u = Real.exp u * (C - ∫ x in (0:ℝ)..u, φ x) :=
                      ⟨_, fun u => rfl⟩
                    have hψd : ∀ u, HasDerivAt ψ
                        (Real.exp u * (C - ∫ x in (0:ℝ)..u, φ x) + Real.exp u * (-φ u)) u := by
                      intro u
                      have : ψ = fun u => Real.exp u * (C - ∫ x in (0:ℝ)..u, φ x) := funext hψ
                      rw [this]
                      exact (Real.hasDerivAt_exp u).mul
                        (((hφc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_sub C)
                    have hψconst : ∀ s, 0 ≤ s → ψ s = ψ 0 := by
                      intro s hs
                      refine constant_of_has_deriv_right_zero (f := ψ) (a := 0) (b := s) ?_ ?_ s ⟨hs, le_rfl⟩
                      · exact fun u _ => (hψd u).continuousAt.continuousWithinAt
                      · intro u hu
                        have := (hψd u).hasDerivWithinAt (s := Set.Ici u)
                        rw [← hkey u hu.1] at this
                        convert this using 1; ring
                    have hψg : ∀ s, 0 ≤ s → ψ s = g s := by
                      intro s hs
                      rw [hψ s, ← hkey s hs, hφ s, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
                        one_mul]
                    have hfin : g s0 = g 0 := by
                      have a := hψg (s0:ℝ) s0.coe_nonneg
                      have b := hψg 0 le_rfl
                      have c := hψconst (s0:ℝ) s0.coe_nonneg
                      linarith
                    have ht0 : M.transition 0 = PMF.pure := funext M.transition_zero
                    rw [hg, hg, Real.toNNReal_coe, Real.toNNReal_zero, ht0, PMF.bind_pure] at hfin
                    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 hfin
                  have h1 : ∀ t : ℝ≥0, M.initial.bind (M.transition t) = pi := by
                    rw [hinit]
                    have hcont := lemB0 M
                    obtain ⟨hR1, hR2⟩ := lemB M hcont _ (fun i j => rfl)
                    have hA := lemA (ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator)
                      (holdRate M.generator) (fun i => neg_pos.mpr (M.isGenerator.2.1 i)) M.nonexplosive
                    have hC := lemC (ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator)
                      (fun i => ENNReal.ofReal (holdRate M.generator i)) (fun i => ENNReal.ofReal_ne_top)
                      pi hpi _ hR1 hR2 hA
                    exact lemD M pi hcont _ (fun i j => rfl) hC
                  refine ⟨h1, ?_⟩
                  intro n t _ c x
                  rw [h1, h1]
                  congr 1
                  refine Finset.prod_congr rfl (fun k _ => ?_)
                  rw [add_tsub_add_eq_tsub_right]
