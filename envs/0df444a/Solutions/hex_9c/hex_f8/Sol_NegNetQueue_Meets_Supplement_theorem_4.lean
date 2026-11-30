-- Prove2me | solution 1 for NegNetQueue.Meets.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:29:38.932809+00:00
-- url     : https://prove2.me/submissions/332af078-ed9c-4dac-8bfa-c204fd742d43

import Mathlib
import Definitions.hex_48.hex_fa.Def_NegNetQueue_Meets_Supplement_Exposure

set_option autoImplicit false
open scoped ENNReal Matrix

open NegNetQueue
open NegNetQueue.Meets
open NegNetQueue.Meets.Supplement

open MeasureTheory

/-- Theorem 4, all of (8), (12) and the four rows of (13).
No moment, absorption, recurrence or invertibility assertion is assumed. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (lam mu : ℝ) (c n : ℕ)
    (hlam : 0 < lam) (hmu : 0 < mu) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (ε : ℕ → Ω → Bool) (τ : ℕ → Ω → ℝ)
    (hseq : IsHoldingSeq P lam mu c ε τ) :
    IsUnit (Matrix.det (1 - Q n lam mu c)) ∧
    (∀ s : State n,
      0 ≤ ((1 - Q n lam mu c)⁻¹ *ᵥ N n lam mu c) s ∧
      (∫⁻ ω, exposure n s.1.1.val s.1.2.val ε τ ω ∂P) =
        ENNReal.ofReal (((1 - Q n lam mu c)⁻¹ *ᵥ N n lam mu c) s)) ∧
    (∀ (η : ℝ), 0 < η → η ≤ 1 →
      (∀ s : State n,
        Integrable (fun ω => survivalPower η
          (exposure n s.1.1.val s.1.2.val ε τ ω)) P) ∧
      IsUnit (Matrix.det (1 - DG n lam mu c η * Q n lam mu c)) ∧
      GFvec P n ε τ η =
        (1 - DG n lam mu c η * Q n lam mu c)⁻¹ *ᵥ
          (DG n lam mu c η *ᵥ ((1 - Q n lam mu c) *ᵥ (fun _ => 1))) ∧
      GFvec P n ε τ η =
        DG n lam mu c η *ᵥ
          (Q n lam mu c *ᵥ GFvec P n ε τ η +
            (1 - Q n lam mu c) *ᵥ (fun _ => 1)) ∧
      totalGF P n 1 n ε τ η = localGF n lam mu c η n ∧
      (∀ k : ℕ, 1 ≤ k → k < n →
        totalGF P n 1 k ε τ η = localGF n lam mu c η k *
          (lam / (lam + c * mu) * totalGF P n 1 (k + 1) ε τ η +
            qComp lam mu c)) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ n →
        totalGF P n j n ε τ η = localGF n lam mu c η n *
          totalGF P n (j - 1) (n - 1) ε τ η) ∧
      (∀ j k : ℕ, 2 ≤ j → j ≤ k → k < n →
        totalGF P n j k ε τ η = localGF n lam mu c η k *
          (lam / (lam + c * mu) * totalGF P n j (k + 1) ε τ η +
            qComp lam mu c * totalGF P n (j - 1) (k - 1) ε τ η))) := by
              set_option maxHeartbeats 4000000 in
                classical
                letI : IsProbabilityMeasure P := hseq.events.isProb
                have hcmu : 0 < (c : ℝ) * mu := mul_pos (by exact_mod_cast hc) hmu
                have hrate : 0 < lam + (c : ℝ) * mu := add_pos hlam hcmu
                have hq : 0 ≤ qComp lam mu c := by
                  exact div_nonneg hcmu.le hrate.le
                have hp : 0 ≤ lam / (lam + (c : ℝ) * mu) := div_nonneg hlam.le hrate.le
                have hdown : ∀ s u : State n, Q n lam mu c s u ≠ 0 →
                    u.1.1.val < s.1.1.val ∨
                      (u.1.1.val = s.1.1.val ∧ s.1.2.val < u.1.2.val) := by
                  intro s u h
                  by_cases hfull : s.1.2.val = n
                  · simp only [Q, if_pos hfull] at h
                    by_cases hh : 2 ≤ s.1.1.val ∧ u.1.1.val = s.1.1.val - 1 ∧ u.1.2.val = n - 1
                    · left; omega
                    · simp [hh] at h
                  · simp only [Q, if_neg hfull] at h
                    by_cases ha : u.1.1.val = s.1.1.val ∧ u.1.2.val = s.1.2.val + 1
                    · right; omega
                    · by_cases hb : 2 ≤ s.1.1.val ∧ u.1.1.val = s.1.1.val - 1 ∧
                          u.1.2.val = s.1.2.val - 1
                      · left; omega
                      · simp [ha, hb] at h
                have hQnonneg : ∀ s u : State n, 0 ≤ Q n lam mu c s u := by
                  intro s u
                  unfold Q
                  split_ifs <;> positivity
                have hinv : ∀ A : Matrix (State n) (State n) ℝ,
                    (∀ s u, A s u ≠ 0 → u.1.1.val < s.1.1.val ∨
                      (u.1.1.val = s.1.1.val ∧ s.1.2.val < u.1.2.val)) →
                    IsUnit (Matrix.det (1 - A)) := by
                  intro A hA
                  apply (Matrix.isUnit_iff_isUnit_det _).mp
                  apply Matrix.mulVec_injective_iff_isUnit.mp
                  intro x y hxy
                  have hh : ∀ j m (s : State n), s.1.1.val = j → n - s.1.2.val = m → x s = y s := by
                    intro j
                    induction j using Nat.strong_induction_on with
                    | h j hj =>
                      intro m
                      induction m using Nat.strong_induction_on with
                      | h m hm =>
                        intro s hs hsm
                        have he := congrFun hxy s
                        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at he
                        have heq : (A *ᵥ x) s = (A *ᵥ y) s := by
                          apply Finset.sum_congr rfl
                          intro u hu
                          by_cases hsu : A s u = 0
                          · simp [hsu]
                          · rcases hA s u hsu with hlt | ⟨heq, hlt⟩
                            · rw [hj u.1.1.val (by omega) (n - u.1.2.val) u rfl rfl]
                            · rw [hm (n - u.1.2.val) (by have := u.1.2.isLt; omega) u
                                (by omega) rfl]
                        linarith only [he, heq]
                  exact funext fun s => hh _ _ s rfl rfl
                have hInvQ : IsUnit (Matrix.det (1 - Q n lam mu c)) := hinv _ hdown
                have hInvDG : ∀ η : ℝ,
                    IsUnit (Matrix.det (1 - DG n lam mu c η * Q n lam mu c)) := by
                  intro η
                  apply hinv
                  intro s u h
                  simp only [DG, Matrix.diagonal_mul] at h
                  exact hdown s u (fun hzero => h (by simp [hzero]))
                have hNnonneg : ∀ s : State n, 0 ≤ N n lam mu c s := by
                  intro s
                  have hj : (1 : ℝ) ≤ (s.1.2.val : ℝ) := by exact_mod_cast (le_trans s.2.1 s.2.2)
                  have hnn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                  unfold N localMean
                  split_ifs <;> positivity
                have hInvNonneg : ∀ b : State n → ℝ, (∀ s, 0 ≤ b s) →
                    ∀ s, 0 ≤ ((1 - Q n lam mu c)⁻¹ *ᵥ b) s := by
                  intro b hb
                  let x := (1 - Q n lam mu c)⁻¹ *ᵥ b
                  have hsolve : (1 - Q n lam mu c) *ᵥ x = b := by
                    dsimp [x]
                    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hInvQ, Matrix.one_mulVec]
                  have hh : ∀ j m (s : State n), s.1.1.val = j → n - s.1.2.val = m → 0 ≤ x s := by
                    intro j
                    induction j using Nat.strong_induction_on with
                    | h j hj =>
                      intro m
                      induction m using Nat.strong_induction_on with
                      | h m hm =>
                        intro s hs hsm
                        have he := congrFun hsolve s
                        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at he
                        have hsum : 0 ≤ (Q n lam mu c *ᵥ x) s := by
                          apply Finset.sum_nonneg
                          intro u hu
                          by_cases hsu : Q n lam mu c s u = 0
                          · simp [hsu]
                          · apply mul_nonneg (hQnonneg s u)
                            rcases hdown s u hsu with hlt | ⟨heq, hlt⟩
                            · exact hj u.1.1.val (by omega) (n - u.1.2.val) u rfl rfl
                            · exact hm (n - u.1.2.val) (by have := u.1.2.isLt; omega) u (by omega) rfl
                        linarith only [he, hsum, hb s]
                  intro s
                  exact hh _ _ s rfl rfl
                have hmeanNonneg := hInvNonneg (N n lam mu c) hNnonneg
                have hstepPos : ∀ (s : TagState) (e : Bool), (step n s e).pos =
                    if s.pos = 0 then s.pos else if e then s.pos - 1 else s.pos := by
                  intro s e
                  unfold step
                  split_ifs <;> rfl
                have hstepLen : ∀ (s : TagState) (e : Bool), (step n s e).len =
                    if s.pos = 0 then s.len else if e then s.len - 1 else if s.len < n then s.len + 1 else s.len := by
                  intro s e
                  unfold step
                  split_ifs <;> rfl
                have hrunMeas : ∀ j k t : ℕ,
                    Measurable (fun ω => (run n ⟨j, k, 0, 0⟩ (fun t => ε t ω) t).pos) ∧
                    Measurable (fun ω => (run n ⟨j, k, 0, 0⟩ (fun t => ε t ω) t).len) := by
                  intro j k t
                  induction t with
                  | zero => exact ⟨measurable_const, measurable_const⟩
                  | succ t ht =>
                    have he := hseq.events.meas t
                    simp only [run, hstepPos, hstepLen]
                    have hpos := ht.1
                    have hlen := ht.2
                    constructor
                    · exact Measurable.ite (hpos (measurableSet_singleton 0)) hpos
                        (Measurable.ite (he (measurableSet_singleton true)) (hpos.sub_const 1) hpos)
                    · exact Measurable.ite (hpos (measurableSet_singleton 0)) hlen
                        (Measurable.ite (he (measurableSet_singleton true)) (hlen.sub_const 1)
                          (Measurable.ite (measurableSet_lt hlen measurable_const) (hlen.add_const 1) hlen))
                have hexpMeas : ∀ j k : ℕ, Measurable (exposure n j k ε τ) := by
                  intro j k
                  apply Measurable.ennreal_tsum
                  intro t
                  have hpos := (hrunMeas j k t).1
                  have hlen := (hrunMeas j k t).2
                  have ht := hseq.clocks.meas t
                  change Measurable (fun ω => if (run n ⟨j, k, 0, 0⟩ (fun t => ε t ω) t).pos = 0
                    then 0 else ((run n ⟨j, k, 0, 0⟩ (fun t => ε t ω) t).len - 1 : ℕ) * ENNReal.ofReal (τ t ω))
                  apply Measurable.ite (hpos (measurableSet_singleton 0)) measurable_const
                  have hsub := hlen.sub_const 1
                  fun_prop
                have hsurvMeas : ∀ η : ℝ, 0 < η → Measurable (survivalPower η) := by
                  intro η hη
                  unfold survivalPower
                  apply Measurable.ite (measurableSet_singleton ⊤)
                  · exact measurable_const
                  · exact (Real.continuous_const_rpow hη.ne').measurable.comp ENNReal.measurable_toReal
                have hsurvBound : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ T : ℝ≥0∞,
                    0 ≤ survivalPower η T ∧ survivalPower η T ≤ 1 := by
                  intro η hη hη1 T
                  unfold survivalPower
                  split_ifs <;> try norm_num
                  exact ⟨Real.rpow_nonneg hη.le _, Real.rpow_le_one hη.le hη1 ENNReal.toReal_nonneg⟩
                have hGFint : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ j k,
                    Integrable (fun ω => survivalPower η (exposure n j k ε τ ω)) P := by
                  intro η hη hη1 j k
                  apply Integrable.of_bound ((hsurvMeas η hη).comp (hexpMeas j k)).aestronglyMeasurable 1
                  exact Filter.Eventually.of_forall fun ω => by
                    dsimp only [Function.comp_def]
                    rw [Real.norm_eq_abs, abs_of_nonneg (hsurvBound η hη hη1 _).1]
                    exact (hsurvBound η hη hη1 _).2
                have hrunCongr : ∀ (s s' : TagState) (ev : ℕ → Bool) (t : ℕ),
                    s.pos = s'.pos → s.len = s'.len →
                    (run n s ev t).pos = (run n s' ev t).pos ∧
                    (run n s ev t).len = (run n s' ev t).len := by
                  intro s s' ev t hp hl
                  induction t with
                  | zero => exact ⟨hp, hl⟩
                  | succ t ht =>
                    simp only [run, hstepPos, hstepLen, ht.1, ht.2]
                    trivial
                have hrunShift : ∀ (s : TagState) (ev : ℕ → Bool) (t : ℕ),
                    run n s ev (t + 1) = run n (step n s (ev 0)) (fun t => ev (t + 1)) t := by
                  intro s ev t
                  induction t with
                  | zero => rfl
                  | succ t ht =>
                    change step n (run n s ev (t + 1)) (ev (t + 1)) =
                      step n (run n (step n s (ev 0)) (fun t => ev (t + 1)) t) (ev (t + 1))
                    rw [ht]
                have hexpZero : ∀ (j k : ℕ), j = 0 → exposure n j k ε τ = 0 := by
                  intro j k hj
                  subst j
                  funext ω
                  have hr : ∀ t, run n ⟨0, k, 0, 0⟩ (fun t => ε t ω) t = ⟨0, k, 0, 0⟩ := by
                    intro t
                    induction t with
                    | zero => rfl
                    | succ t ht => simp [run, ht, step]
                  simp [exposure, hr]
                have hexpStep : ∀ j k : ℕ, j ≠ 0 → ∀ ω,
                    exposure n j k ε τ ω = (k - 1 : ℕ) * ENNReal.ofReal (τ 0 ω) +
                      if ε 0 ω then
                        exposure n (j - 1) (k - 1) (fun t => ε (t + 1)) (fun t => τ (t + 1)) ω
                      else if k < n then
                        exposure n j (k + 1) (fun t => ε (t + 1)) (fun t => τ (t + 1)) ω
                      else exposure n j k (fun t => ε (t + 1)) (fun t => τ (t + 1)) ω := by
                  intro j k hj ω
                  unfold exposure
                  rw [tsum_eq_zero_add' ENNReal.summable]
                  simp only [run.eq_1, hj, ↓reduceIte]
                  congr 1
                  split_ifs with he hk
                  · apply tsum_congr
                    intro t
                    have hh := hrunCongr (step n ⟨j, k, 0, 0⟩ (ε 0 ω)) ⟨j - 1, k - 1, 0, 0⟩
                      (fun t => ε (t + 1) ω) t
                      (by simp [step, hj, he]) (by simp [step, hj, he])
                    simpa only [hrunShift] using congrArg
                      (fun p : ℕ × ℕ => if p.1 = 0 then (0 : ℝ≥0∞)
                        else (p.2 - 1 : ℕ) * ENNReal.ofReal (τ (t + 1) ω)) (congrArg₂ Prod.mk hh.1 hh.2)
                  · apply tsum_congr
                    intro t
                    have hh := hrunCongr (step n ⟨j, k, 0, 0⟩ (ε 0 ω)) ⟨j, k + 1, 0, 0⟩
                      (fun t => ε (t + 1) ω) t
                      (by simp [step, hj, he, hk]) (by simp [step, hj, he, hk])
                    simpa only [hrunShift] using congrArg
                      (fun p : ℕ × ℕ => if p.1 = 0 then (0 : ℝ≥0∞)
                        else (p.2 - 1 : ℕ) * ENNReal.ofReal (τ (t + 1) ω)) (congrArg₂ Prod.mk hh.1 hh.2)
                  · apply tsum_congr
                    intro t
                    have hh := hrunCongr (step n ⟨j, k, 0, 0⟩ (ε 0 ω)) ⟨j, k, 0, 0⟩
                      (fun t => ε (t + 1) ω) t
                      (by simp [step, hj, he, hk]) (by simp [step, hj, he, hk])
                    simpa only [hrunShift] using congrArg
                      (fun p : ℕ × ℕ => if p.1 = 0 then (0 : ℝ≥0∞)
                        else (p.2 - 1 : ℕ) * ENNReal.ofReal (τ (t + 1) ω)) (congrArg₂ Prod.mk hh.1 hh.2)
                have hindTail : ∀ {α : Type} [MeasurableSpace α] (X : ℕ → Ω → α),
                    (∀ i, Measurable (X i)) → ProbabilityTheory.iIndepFun X P →
                    ProbabilityTheory.IndepFun (X 0) (fun ω i => X (i + 1) ω) P := by
                  intro α mα X hX hi
                  apply ProbabilityTheory.IndepFun.indepFun_process (hX 0) (fun i => hX (i + 1))
                  intro I
                  have hdis : Disjoint ({0} : Finset ℕ) (I.image Nat.succ) := by
                    simp [Finset.disjoint_left]
                  have hh := hi.indepFun_finset {0} (I.image Nat.succ) hdis hX
                  let f : ({i // i ∈ ({0} : Finset ℕ)} → α) → α := fun a => a ⟨0, by simp⟩
                  let g : ({i // i ∈ I.image Nat.succ} → α) → (I → α) :=
                    fun a i => a ⟨i.val + 1, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
                  exact hh.comp (φ := f) (ψ := g) (by fun_prop) (by fun_prop)
                have heTail := hindTail ε hseq.events.meas hseq.events.indep
                have htTail := hindTail τ hseq.clocks.meas hseq.clocks.indep
                have heMap : ∀ i : ℕ, P.map (ε i) = P.map (ε 0) := by
                  intro i
                  have htrue : (P.map (ε i)) {true} = (P.map (ε 0)) {true} := by
                    simp only [Measure.map_apply (hseq.events.meas _) (measurableSet_singleton true)]
                    exact (hseq.events.law i).trans (hseq.events.law 0).symm
                  apply Measure.ext_of_singleton
                  intro b
                  cases b with
                  | true => exact htrue
                  | false =>
                    have hfalse : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
                      ext b; cases b <;> simp
                    letI : IsProbabilityMeasure (P.map (ε i)) := Measure.isProbabilityMeasure_map (hseq.events.meas i).aemeasurable
                    letI : IsProbabilityMeasure (P.map (ε 0)) := Measure.isProbabilityMeasure_map (hseq.events.meas 0).aemeasurable
                    rw [hfalse, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
                      measure_compl (measurableSet_singleton true) (measure_ne_top _ _), htrue]
                    rw [measure_univ, measure_univ]
                have heShift : ProbabilityTheory.IdentDistrib (fun ω i => ε (i + 1) ω)
                    (fun ω i => ε i ω) P P := by
                  apply ProbabilityTheory.IdentDistrib.pi
                    (fun i => ⟨(hseq.events.meas _).aemeasurable, (hseq.events.meas _).aemeasurable,
                      (heMap _).trans (heMap _).symm⟩)
                    (ProbabilityTheory.iIndepFun.precomp (fun a b h => Nat.add_right_cancel h) hseq.events.indep)
                    hseq.events.indep
                have htShift : ProbabilityTheory.IdentDistrib (fun ω i => τ (i + 1) ω)
                    (fun ω i => τ i ω) P P := by
                  apply ProbabilityTheory.IdentDistrib.pi
                    (fun i => ⟨(hseq.clocks.meas _).aemeasurable, (hseq.clocks.meas _).aemeasurable,
                      (hseq.clocks.law _).trans (hseq.clocks.law _).symm⟩)
                    (ProbabilityTheory.iIndepFun.precomp (fun a b h => Nat.add_right_cancel h) hseq.clocks.indep)
                    hseq.clocks.indep
                let B := P.map (ε 0)
                let M := P.map (fun ω i => ε i ω)
                let C := P.map (fun ω i => τ i ω)
                let R := ProbabilityTheory.expMeasure (lam + (c : ℝ) * mu)
                let S := fun ω => ((ε 0 ω, fun i => ε (i + 1) ω), (τ 0 ω, fun i => τ (i + 1) ω))
                have hSmeas : Measurable S := by
                  dsimp [S]
                  exact ((hseq.events.meas 0).prodMk (measurable_pi_lambda _ (fun i => hseq.events.meas _))).prodMk
                    ((hseq.clocks.meas 0).prodMk (measurable_pi_lambda _ (fun i => hseq.clocks.meas _)))
                have hSmap : P.map S = (B.prod M).prod (R.prod C) := by
                  have hInd := hseq.clocks.independent_marks.comp
                    (φ := fun x : ℕ → Bool => (x 0, fun i => x (i + 1)))
                    (ψ := fun x : ℕ → ℝ => (x 0, fun i => x (i + 1))) (by fun_prop) (by fun_prop)
                  have hPairMap := hInd.map_prod_eq_prod_map_map hSmeas.fst.aemeasurable hSmeas.snd.aemeasurable
                  change P.map (fun ω => ((ε 0 ω, fun i => ε (i + 1) ω), (τ 0 ω, fun i => τ (i + 1) ω))) = _
                  rw [hPairMap]
                  rw [heTail.map_prod_eq_prod_map_map (hseq.events.meas 0).aemeasurable
                    (measurable_pi_lambda _ (fun i => hseq.events.meas _)).aemeasurable,
                    htTail.map_prod_eq_prod_map_map (hseq.clocks.meas 0).aemeasurable
                    (measurable_pi_lambda _ (fun i => hseq.clocks.meas _)).aemeasurable,
                    heShift.map_eq, htShift.map_eq, hseq.clocks.law 0]
                have hWholeMap : P.map (fun ω => ((fun i => ε i ω), (fun i => τ i ω))) = M.prod C := by
                  exact hseq.clocks.independent_marks.map_prod_eq_prod_map_map
                    (measurable_pi_lambda _ (fun i => hseq.events.meas _)).aemeasurable
                    (measurable_pi_lambda _ (fun i => hseq.clocks.meas _)).aemeasurable
                let E : ℕ → ℕ → ((ℕ → Bool) × (ℕ → ℝ)) → ℝ≥0∞ :=
                  fun j k z => exposure n j k (fun t z => z.1 t) (fun t z => z.2 t) z
                have hEmeas : ∀ j k, Measurable (E j k) := by
                  intro j k
                  have hr : ∀ t,
                      Measurable (fun z : (ℕ → Bool) × (ℕ → ℝ) => (run n ⟨j, k, 0, 0⟩ z.1 t).pos) ∧
                      Measurable (fun z : (ℕ → Bool) × (ℕ → ℝ) => (run n ⟨j, k, 0, 0⟩ z.1 t).len) := by
                    intro t
                    induction t with
                    | zero => exact ⟨measurable_const, measurable_const⟩
                    | succ t ht =>
                      simp only [run, hstepPos, hstepLen]
                      have he : Measurable (fun z : (ℕ → Bool) × (ℕ → ℝ) => z.1 t) := by fun_prop
                      have hpos := ht.1
                      have hlen := ht.2
                      constructor
                      · exact Measurable.ite (hpos (measurableSet_singleton 0)) hpos
                          (Measurable.ite (he (measurableSet_singleton true)) (hpos.sub_const 1) hpos)
                      · exact Measurable.ite (hpos (measurableSet_singleton 0)) hlen
                          (Measurable.ite (he (measurableSet_singleton true)) (hlen.sub_const 1)
                            (Measurable.ite (measurableSet_lt hlen measurable_const) (hlen.add_const 1) hlen))
                  apply Measurable.ennreal_tsum
                  intro t
                  change Measurable (fun z : (ℕ → Bool) × (ℕ → ℝ) =>
                    if (run n ⟨j, k, 0, 0⟩ z.1 t).pos = 0 then 0
                    else ((run n ⟨j, k, 0, 0⟩ z.1 t).len - 1 : ℕ) * ENNReal.ofReal (z.2 t))
                  apply Measurable.ite ((hr t).1 (measurableSet_singleton 0)) measurable_const
                  have hsub := (hr t).2.sub_const 1
                  fun_prop
                letI : IsProbabilityMeasure B := Measure.isProbabilityMeasure_map (hseq.events.meas 0).aemeasurable
                letI : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map
                  (measurable_pi_lambda _ (fun i => hseq.events.meas _)).aemeasurable
                letI : IsProbabilityMeasure C := Measure.isProbabilityMeasure_map
                  (measurable_pi_lambda _ (fun i => hseq.clocks.meas _)).aemeasurable
                letI : IsProbabilityMeasure R := ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
                have hFactor : ∀ (g : ℝ → ℝ≥0∞) (H : Bool × ((ℕ → Bool) × (ℕ → ℝ)) → ℝ≥0∞),
                    Measurable g → Measurable H → (∫⁻ x, g x ∂ R) ≠ ⊤ →
                    (∫⁻ ω, g (τ 0 ω) * H (ε 0 ω, (fun i => ε (i + 1) ω), (fun i => τ (i + 1) ω)) ∂P) =
                      (∫⁻ x, g x ∂ R) * ∫⁻ b, ∫⁻ ω, H (b, (fun i => ε i ω), (fun i => τ i ω)) ∂P ∂B := by
                  intro g H hg hH hfin
                  let F : (Bool × (ℕ → Bool)) × (ℝ × (ℕ → ℝ)) → ℝ≥0∞ :=
                    fun z => g z.2.1 * H (z.1.1, z.1.2, z.2.2)
                  have hF : Measurable F := hg.comp (measurable_fst.comp measurable_snd) |>.mul
                    (hH.comp (by fun_prop))
                  change (∫⁻ ω, F (S ω) ∂P) = _
                  rw [← lintegral_map hF hSmeas, hSmap, lintegral_prod _ hF.aemeasurable]
                  simp only [F]
                  rw [lintegral_prod _ (by fun_prop)]
                  conv_lhs =>
                    arg 2
                    ext b
                    arg 2
                    ext ev
                    rw [lintegral_prod _ (by fun_prop)]
                    arg 2
                    ext x
                    dsimp only [Prod.fst, Prod.snd]
                    rw [lintegral_const_mul _ (by fun_prop)]
                  simp_rw [lintegral_mul_const _ hg]
                  simp_rw [lintegral_const_mul' (∫⁻ x, g x ∂ R) _ hfin]
                  congr 1
                  apply lintegral_congr
                  intro b
                  have hbmeas : Measurable (fun z : (ℕ → Bool) × (ℕ → ℝ) => H (b, z)) :=
                    hH.comp (measurable_const.prodMk measurable_id)
                  rw [← lintegral_prod (μ := M) (ν := C) (fun z => H (b, z)) hbmeas.aemeasurable,
                    ← hWholeMap, lintegral_map hbmeas
                      (measurable_pi_lambda _ (fun i => hseq.events.meas _ ) |>.prodMk
                        (measurable_pi_lambda _ (fun i => hseq.clocks.meas _)))]
                have hClockMean : (∫⁻ x, ENNReal.ofReal x ∂ R) =
                    ENNReal.ofReal (1 / (lam + (c : ℝ) * mu)) := by
                  change (∫⁻ x, ENNReal.ofReal x ∂ (volume.withDensity
                    (ProbabilityTheory.exponentialPDF (lam + (c : ℝ) * mu)))) = _
                  have hpdf : Measurable (ProbabilityTheory.exponentialPDF (lam + (c : ℝ) * mu)) :=
                    (ProbabilityTheory.measurable_exponentialPDFReal _).ennreal_ofReal
                  rw [lintegral_withDensity_eq_lintegral_mul volume hpdf (by fun_prop)]
                  have heq : ∀ x : ℝ,
                      ProbabilityTheory.exponentialPDF (lam + (c : ℝ) * mu) x * ENNReal.ofReal x =
                      ENNReal.ofReal (1 / (lam + (c : ℝ) * mu)) *
                        ProbabilityTheory.gammaPDF 2 (lam + (c : ℝ) * mu) x := by
                    intro x
                    by_cases hx : 0 ≤ x
                    · simp only [ProbabilityTheory.exponentialPDF_of_nonneg hx,
                        ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal, if_pos hx]
                      norm_num only [Real.Gamma_two, Real.rpow_two, Real.rpow_one, div_one,
                        show (2 : ℝ) - 1 = 1 by norm_num]
                      rw [← ENNReal.ofReal_mul (mul_nonneg hrate.le (Real.exp_pos _).le),
                        ← ENNReal.ofReal_mul (one_div_nonneg.mpr hrate.le)]
                      congr 1
                      field_simp [hrate.ne']
                      <;> ring
                    · simp [ProbabilityTheory.exponentialPDF_eq, ProbabilityTheory.gammaPDF,
                        ProbabilityTheory.gammaPDFReal, hx]
                  simp only [Pi.mul_apply, heq]
                  have hpdf2 : Measurable (ProbabilityTheory.gammaPDF 2 (lam + (c : ℝ) * mu)) :=
                    (ProbabilityTheory.measurable_gammaPDFReal _ _).ennreal_ofReal
                  rw [lintegral_const_mul _ hpdf2,
                    ProbabilityTheory.lintegral_gammaPDF_eq_one (by norm_num) hrate, mul_one]
                have hClockLaplace : ∀ a : ℝ, 0 ≤ a →
                    (∫⁻ x, ENNReal.ofReal (Real.exp (-a * (ENNReal.ofReal x).toReal)) ∂ R) =
                      ENNReal.ofReal ((lam + (c : ℝ) * mu) / (lam + (c : ℝ) * mu + a)) := by
                  intro a ha
                  change (∫⁻ x, ENNReal.ofReal (Real.exp (-a * (ENNReal.ofReal x).toReal))
                    ∂ (volume.withDensity (ProbabilityTheory.exponentialPDF (lam + (c : ℝ) * mu)))) = _
                  have hpdf : Measurable (ProbabilityTheory.exponentialPDF (lam + (c : ℝ) * mu)) :=
                    (ProbabilityTheory.measurable_exponentialPDFReal _).ennreal_ofReal
                  rw [lintegral_withDensity_eq_lintegral_mul volume hpdf (by fun_prop)]
                  have heq : ∀ x : ℝ,
                      ProbabilityTheory.exponentialPDF (lam + (c : ℝ) * mu) x *
                        ENNReal.ofReal (Real.exp (-a * (ENNReal.ofReal x).toReal)) =
                      ENNReal.ofReal ((lam + (c : ℝ) * mu) / (lam + (c : ℝ) * mu + a)) *
                        ProbabilityTheory.exponentialPDF (lam + (c : ℝ) * mu + a) x := by
                    intro x
                    by_cases hx : 0 ≤ x
                    · rw [ProbabilityTheory.exponentialPDF_of_nonneg hx,
                        ProbabilityTheory.exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal hx,
                        ← ENNReal.ofReal_mul (mul_nonneg hrate.le (Real.exp_pos _).le),
                        ← ENNReal.ofReal_mul (div_nonneg hrate.le (by linarith))]
                      congr 1
                      rw [mul_assoc, ← Real.exp_add]
                      have hh : -((lam + (c : ℝ) * mu) * x) + -a * x =
                          -((lam + (c : ℝ) * mu + a) * x) := by ring
                      rw [hh]
                      field_simp [show lam + (c : ℝ) * mu + a ≠ 0 by linarith]
                    · simp [ProbabilityTheory.exponentialPDF_eq, hx]
                  simp only [Pi.mul_apply, heq]
                  have hpdfa : Measurable (ProbabilityTheory.exponentialPDF (lam + (c : ℝ) * mu + a)) :=
                    (ProbabilityTheory.measurable_exponentialPDFReal _).ennreal_ofReal
                  rw [lintegral_const_mul _ hpdfa,
                    ProbabilityTheory.lintegral_exponentialPDF_eq_one (by linarith), mul_one]
                have hpq : lam / (lam + (c : ℝ) * mu) + qComp lam mu c = 1 := by
                  unfold qComp
                  rw [← add_div, div_self hrate.ne']
                have hBtrue : B {true} = ENNReal.ofReal (qComp lam mu c) := by
                  exact (Measure.map_apply (hseq.events.meas 0) (measurableSet_singleton true)).trans
                    (hseq.events.law 0)
                have hBfalse : B {false} = ENNReal.ofReal (lam / (lam + (c : ℝ) * mu)) := by
                  have hfalse : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
                    ext b; cases b <;> simp
                  rw [hfalse, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
                    measure_univ, hBtrue, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq]
                  congr 1
                  linarith only [hpq]
                have hsurvMul : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ T U : ℝ≥0∞,
                    survivalPower η (T + U) = survivalPower η T * survivalPower η U := by
                  intro η hη hη1 T U
                  by_cases hηeq : η = 1
                  · subst η
                    simp [survivalPower]
                  · by_cases hT : T = ⊤
                    · simp [survivalPower, hT, hηeq]
                    · by_cases hU : U = ⊤
                      · simp [survivalPower, hU, hηeq]
                      · rw [survivalPower, if_neg (ENNReal.add_ne_top.mpr ⟨hT, hU⟩),
                          survivalPower, if_neg hT, survivalPower, if_neg hU,
                          ENNReal.toReal_add hT hU, Real.rpow_add hη]
                have hGFnonneg : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ j k,
                    0 ≤ totalGF P n j k ε τ η := by
                  intro η hη hη1 j k
                  exact integral_nonneg fun ω => (hsurvBound η hη hη1 _).1
                have hGFlintegral : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ j k,
                    (∫⁻ ω, ENNReal.ofReal (survivalPower η (exposure n j k ε τ ω)) ∂P) =
                      ENNReal.ofReal (totalGF P n j k ε τ η) := by
                  intro η hη hη1 j k
                  exact (ofReal_integral_eq_lintegral_ofReal (hGFint η hη hη1 j k)
                    (Filter.Eventually.of_forall fun ω => (hsurvBound η hη hη1 _).1)).symm
                have hGFzero : ∀ η : ℝ, ∀ k, totalGF P n 0 k ε τ η = 1 := by
                  intro η k
                  simp [totalGF, hexpZero 0 k rfl, survivalPower]
                have hClockGF : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k : ℕ,
                    (∫⁻ x, ENNReal.ofReal (survivalPower η ((k - 1 : ℕ) * ENNReal.ofReal x)) ∂ R) =
                      ENNReal.ofReal ((lam + (c : ℝ) * mu) /
                        (lam + (c : ℝ) * mu + (k - 1 : ℕ) * Real.log (1 / η))) := by
                  intro η hη hη1 k
                  have ha : 0 ≤ Real.log (1 / η) := by
                    simp only [one_div, Real.log_inv]
                    exact neg_nonneg.mpr (Real.log_nonpos hη.le hη1)
                  have heq : ∀ x : ℝ, survivalPower η ((k - 1 : ℕ) * ENNReal.ofReal x) =
                      Real.exp (-((k - 1 : ℕ) * Real.log (1 / η)) * (ENNReal.ofReal x).toReal) := by
                    intro x
                    have hfin : (k - 1 : ℕ) * ENNReal.ofReal x ≠ (⊤ : ℝ≥0∞) :=
                      ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
                    rw [survivalPower, if_neg hfin, ENNReal.toReal_mul, ENNReal.toReal_natCast,
                      Real.rpow_def_of_pos hη]
                    simp only [one_div, Real.log_inv]
                    congr 1
                    ring
                  simp_rw [heq]
                  exact hClockLaplace _ (mul_nonneg (Nat.cast_nonneg _) ha)
                have hGFraw : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ j k : ℕ, j ≠ 0 →
                    totalGF P n j k ε τ η =
                      ((lam + (c : ℝ) * mu) /
                        (lam + (c : ℝ) * mu + (k - 1 : ℕ) * Real.log (1 / η))) *
                      (qComp lam mu c * totalGF P n (j - 1) (k - 1) ε τ η +
                        lam / (lam + (c : ℝ) * mu) *
                          (if k < n then totalGF P n j (k + 1) ε τ η else totalGF P n j k ε τ η)) := by
                  intro η hη hη1 j k hj
                  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (survivalPower η ((k - 1 : ℕ) * ENNReal.ofReal x))
                  let H : Bool × ((ℕ → Bool) × (ℕ → ℝ)) → ℝ≥0∞ := fun z =>
                    if z.1 then ENNReal.ofReal (survivalPower η (E (j - 1) (k - 1) z.2))
                    else if k < n then ENNReal.ofReal (survivalPower η (E j (k + 1) z.2))
                    else ENNReal.ofReal (survivalPower η (E j k z.2))
                  have hg : Measurable g := (hsurvMeas η hη).comp
                    (measurable_const.mul measurable_id.ennreal_ofReal) |>.ennreal_ofReal
                  have hH : Measurable H := by
                    apply Measurable.ite (measurable_fst (measurableSet_singleton true))
                      ((hsurvMeas η hη).comp ((hEmeas _ _).comp measurable_snd) |>.ennreal_ofReal)
                    split_ifs <;> exact (hsurvMeas η hη).comp ((hEmeas _ _).comp measurable_snd) |>.ennreal_ofReal
                  have hfin : (∫⁻ x, g x ∂ R) ≠ ⊤ := by
                    change (∫⁻ x, ENNReal.ofReal (survivalPower η ((k - 1 : ℕ) * ENNReal.ofReal x)) ∂ R) ≠ ⊤
                    rw [hClockGF η hη hη1 k]
                    exact ENNReal.ofReal_ne_top
                  have hstep : (∫⁻ ω, ENNReal.ofReal (survivalPower η (exposure n j k ε τ ω)) ∂P) =
                      (∫⁻ x, g x ∂ R) * ∫⁻ b, ∫⁻ ω, H (b, (fun i => ε i ω), (fun i => τ i ω)) ∂P ∂B := by
                    rw [← hFactor g H hg hH hfin]
                    apply lintegral_congr
                    intro ω
                    rw [hexpStep j k hj ω, hsurvMul η hη hη1,
                      ENNReal.ofReal_mul (hsurvBound η hη hη1 _).1]
                    dsimp only [g, H, E]
                    split_ifs <;> rfl
                  have heval : (∫⁻ b, ∫⁻ ω, H (b, (fun i => ε i ω), (fun i => τ i ω)) ∂P ∂B) =
                      ENNReal.ofReal (qComp lam mu c * totalGF P n (j - 1) (k - 1) ε τ η +
                        lam / (lam + (c : ℝ) * mu) *
                          (if k < n then totalGF P n j (k + 1) ε τ η else totalGF P n j k ε τ η)) := by
                    have hi : ∀ b : Bool, (∫⁻ ω, H (b, (fun i => ε i ω), (fun i => τ i ω)) ∂P) =
                        if b then ENNReal.ofReal (totalGF P n (j - 1) (k - 1) ε τ η)
                        else if k < n then ENNReal.ofReal (totalGF P n j (k + 1) ε τ η)
                        else ENNReal.ofReal (totalGF P n j k ε τ η) := by
                      intro b
                      cases b <;> simp only [H, Bool.false_eq_true, ↓reduceIte] <;>
                        (try split_ifs) <;> exact hGFlintegral η hη hη1 _ _
                    simp_rw [hi]
                    rw [lintegral_fintype, Fintype.sum_bool]
                    simp only [Bool.false_eq_true, ↓reduceIte, hBtrue, hBfalse]
                    split_ifs <;>
                      rw [ENNReal.ofReal_add (mul_nonneg hq (hGFnonneg η hη hη1 _ _))
                        (mul_nonneg hp (hGFnonneg η hη hη1 _ _)),
                        ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hp] <;> ac_rfl
                  rw [hGFlintegral η hη hη1, heval] at hstep
                  change ENNReal.ofReal (totalGF P n j k ε τ η) =
                    (∫⁻ x, ENNReal.ofReal (survivalPower η ((k - 1 : ℕ) * ENNReal.ofReal x)) ∂ R) * _ at hstep
                  rw [hClockGF η hη hη1 k, ← ENNReal.ofReal_mul (div_nonneg hrate.le (by
                    have ha : 0 ≤ Real.log (1 / η) := by
                      simp only [one_div, Real.log_inv]
                      exact neg_nonneg.mpr (Real.log_nonpos hη.le hη1)
                    positivity))] at hstep
                  have hcoef : 0 ≤ (lam + (c : ℝ) * mu) /
                      (lam + (c : ℝ) * mu + (k - 1 : ℕ) * Real.log (1 / η)) := by
                    have ha : 0 ≤ Real.log (1 / η) := by
                      simp only [one_div, Real.log_inv]
                      exact neg_nonneg.mpr (Real.log_nonpos hη.le hη1)
                    positivity
                  have hnonneg : 0 ≤ ((lam + (c : ℝ) * mu) /
                      (lam + (c : ℝ) * mu + (k - 1 : ℕ) * Real.log (1 / η))) *
                      (qComp lam mu c * totalGF P n (j - 1) (k - 1) ε τ η +
                        lam / (lam + (c : ℝ) * mu) *
                          (if k < n then totalGF P n j (k + 1) ε τ η else totalGF P n j k ε τ η)) := by
                    apply mul_nonneg hcoef
                    apply add_nonneg (mul_nonneg hq (hGFnonneg η hη hη1 _ _))
                    apply mul_nonneg hp
                    split_ifs <;> exact hGFnonneg η hη hη1 _ _
                  have hreal := congrArg ENNReal.toReal hstep
                  simpa only [ENNReal.toReal_ofReal (hGFnonneg η hη hη1 j k),
                    ENNReal.toReal_ofReal hnonneg] using hreal
                let mkState : ∀ (j k : ℕ), 1 ≤ j ∧ j ≤ k ∧ k ≤ n → State n :=
                  fun j k h => ⟨(⟨j, by omega⟩, ⟨k, by omega⟩), h.1, h.2.1⟩
                have hstateEq : ∀ s u : State n, s = u ↔
                    s.1.1.val = u.1.1.val ∧ s.1.2.val = u.1.2.val := by
                  intro s u
                  constructor
                  · intro h; subst u; exact ⟨rfl, rfl⟩
                  · rintro ⟨hj, hk⟩
                    apply Subtype.ext
                    exact Prod.ext (Fin.ext hj) (Fin.ext hk)
                have hsumState : ∀ (F : ℕ → ℕ → ℝ) (a : ℝ) (j k : ℕ)
                    (h : 1 ≤ j ∧ j ≤ k ∧ k ≤ n),
                    (∑ u : State n, (if u.1.1.val = j ∧ u.1.2.val = k then a else 0) *
                      F u.1.1.val u.1.2.val) = a * F j k := by
                  intro F a j k h
                  have heq : ∀ u : State n, (u.1.1.val = j ∧ u.1.2.val = k) ↔ u = mkState j k h := by
                    intro u
                    exact (hstateEq u (mkState j k h)).symm
                  simp only [heq, ite_mul, zero_mul]
                  simp [mkState]
                have hQaction : ∀ (F : ℕ → ℕ → ℝ), (∀ k, F 0 k = 0) → ∀ s : State n,
                    (Q n lam mu c *ᵥ (fun u => F u.1.1.val u.1.2.val)) s =
                      if s.1.2.val = n then F (s.1.1.val - 1) (s.1.2.val - 1)
                      else lam / (lam + (c : ℝ) * mu) * F s.1.1.val (s.1.2.val + 1) +
                        qComp lam mu c * F (s.1.1.val - 1) (s.1.2.val - 1) := by
                  intro F hF s
                  have hj1 := s.2.1
                  have hjk := s.2.2
                  have hkn : s.1.2.val ≤ n := by have := s.1.2.isLt; omega
                  change (∑ u : State n, Q n lam mu c s u * F u.1.1.val u.1.2.val) = _
                  by_cases hk : s.1.2.val = n
                  · rw [if_pos hk]
                    by_cases hj : 2 ≤ s.1.1.val
                    · simp only [Q, if_pos hk, hj, true_and]
                      rw [hsumState F 1 (s.1.1.val - 1) (n - 1) (by omega), one_mul, hk]
                    · have hjeq : s.1.1.val = 1 := by omega
                      simp [Q, hk, hj, hjeq, hF]
                  · rw [if_neg hk]
                    simp only [Q, if_neg hk, add_mul, Finset.sum_add_distrib]
                    rw [hsumState F _ s.1.1.val (s.1.2.val + 1) (by omega)]
                    by_cases hj : 2 ≤ s.1.1.val
                    · simp only [hj, true_and]
                      rw [hsumState F _ (s.1.1.val - 1) (s.1.2.val - 1) (by omega)]
                    · have hjeq : s.1.1.val = 1 := by omega
                      simp [hj, hjeq, hF]
                have hGFrows : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ j k : ℕ,
                    1 ≤ j → j ≤ k → k ≤ n →
                    totalGF P n j k ε τ η = localGF n lam mu c η k *
                      (if k = n then totalGF P n (j - 1) (k - 1) ε τ η
                       else lam / (lam + (c : ℝ) * mu) * totalGF P n j (k + 1) ε τ η +
                         qComp lam mu c * totalGF P n (j - 1) (k - 1) ε τ η) := by
                  intro η hη hη1 j k hj hjk hkn
                  have hlog : 0 ≤ Real.log (1 / η) := by
                    simp only [one_div, Real.log_inv]
                    exact neg_nonneg.mpr (Real.log_nonpos hη.le hη1)
                  have hkreal : (k - 1 : ℕ) = (k : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
                  have hd : 0 < lam + (c : ℝ) * mu + (k - 1 : ℕ) * Real.log (1 / η) := by positivity
                  have hdc : 0 < (c : ℝ) * mu + (k - 1 : ℕ) * Real.log (1 / η) := by positivity
                  have heq := hGFraw η hη hη1 j k (by omega)
                  by_cases hk : k = n
                  · have hnot : ¬ k < n := by omega
                    rw [if_neg hnot] at heq
                    rw [if_pos hk]
                    unfold localGF localMean
                    rw [if_pos hk, show (n : ℝ) - 1 = (k - 1 : ℕ) by rw [hkreal, hk]]
                    unfold qComp at heq
                    have hden : 1 + (k - 1 : ℕ) / ((c : ℝ) * mu) * Real.log (1 / η) ≠ 0 := by positivity
                    field_simp [hrate.ne', hd.ne'] at heq
                    field_simp [hcmu.ne', hden]
                    nlinarith only [heq]
                  · rw [if_pos (by omega : k < n)] at heq
                    rw [if_neg hk]
                    unfold localGF localMean
                    rw [if_neg hk, ← hkreal]
                    have hden : 1 + (k - 1 : ℕ) / (lam + (c : ℝ) * mu) * Real.log (1 / η) ≠ 0 := by positivity
                    field_simp [hrate.ne', hd.ne'] at heq
                    field_simp [hrate.ne', hden]
                    nlinarith only [heq]
                have hGFBellman : ∀ η : ℝ, 0 < η → η ≤ 1 →
                    GFvec P n ε τ η = DG n lam mu c η *ᵥ
                      (Q n lam mu c *ᵥ GFvec P n ε τ η +
                        (1 - Q n lam mu c) *ᵥ (fun _ => 1)) := by
                  intro η hη hη1
                  have hzero : ∀ k, totalGF P n 0 k ε τ η - 1 = 0 := by simp [hGFzero]
                  have hact := hQaction (fun j k => totalGF P n j k ε τ η - 1) hzero
                  have hvec : Q n lam mu c *ᵥ GFvec P n ε τ η +
                      (1 - Q n lam mu c) *ᵥ (fun _ => 1) =
                      (fun _ => 1) + Q n lam mu c *ᵥ (GFvec P n ε τ η - (fun _ => 1)) := by
                    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
                    abel
                  rw [hvec]
                  funext s
                  have heq := hGFrows η hη hη1 s.1.1.val s.1.2.val s.2.1 s.2.2 (by
                    have := s.1.2.isLt; omega)
                  simp only [DG, Matrix.mulVec_diagonal, Pi.mul_apply, Pi.add_apply]
                  change totalGF P n s.1.1.val s.1.2.val ε τ η = localGF n lam mu c η s.1.2.val *
                    (1 + (Q n lam mu c *ᵥ (fun u => totalGF P n u.1.1.val u.1.2.val ε τ η - 1)) s)
                  rw [hact]
                  split_ifs at heq ⊢ with hk
                  · simpa using heq
                  · rw [show 1 + (lam / (lam + (c : ℝ) * mu) *
                        (totalGF P n s.1.1.val (s.1.2.val + 1) ε τ η - 1) +
                        qComp lam mu c * (totalGF P n (s.1.1.val - 1) (s.1.2.val - 1) ε τ η - 1)) =
                        lam / (lam + (c : ℝ) * mu) * totalGF P n s.1.1.val (s.1.2.val + 1) ε τ η +
                        qComp lam mu c * totalGF P n (s.1.1.val - 1) (s.1.2.val - 1) ε τ η by linarith only [hpq]]
                    exact heq
                have hGFmatrix : ∀ η : ℝ, 0 < η → η ≤ 1 →
                    GFvec P n ε τ η = (1 - DG n lam mu c η * Q n lam mu c)⁻¹ *ᵥ
                      (DG n lam mu c η *ᵥ ((1 - Q n lam mu c) *ᵥ (fun _ => 1))) := by
                  intro η hη hη1
                  have heq := hGFBellman η hη hη1
                  have hlin : (1 - DG n lam mu c η * Q n lam mu c) *ᵥ GFvec P n ε τ η =
                      DG n lam mu c η *ᵥ ((1 - Q n lam mu c) *ᵥ (fun _ => 1)) := by
                    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
                    rw [Matrix.mulVec_add] at heq
                    linear_combination heq
                  rw [← hlin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hInvDG η), Matrix.one_mulVec]
                have hMeanIntegrate : ∀ (k : ℕ) (F F₁ F₂ : ((ℕ → Bool) × (ℕ → ℝ)) → ℝ≥0∞),
                    Measurable F₁ → Measurable F₂ →
                    (∀ ω, F ((fun i => ε i ω), (fun i => τ i ω)) =
                      (k - 1 : ℕ) * ENNReal.ofReal (τ 0 ω) +
                        if ε 0 ω then F₁ ((fun i => ε (i + 1) ω), (fun i => τ (i + 1) ω))
                        else F₂ ((fun i => ε (i + 1) ω), (fun i => τ (i + 1) ω))) →
                    (∫⁻ ω, F ((fun i => ε i ω), (fun i => τ i ω)) ∂P) =
                      (k - 1 : ℕ) * ENNReal.ofReal (1 / (lam + (c : ℝ) * mu)) +
                        (ENNReal.ofReal (qComp lam mu c) * ∫⁻ ω, F₁ ((fun i => ε i ω), (fun i => τ i ω)) ∂P) +
                        (ENNReal.ofReal (lam / (lam + (c : ℝ) * mu)) *
                          ∫⁻ ω, F₂ ((fun i => ε i ω), (fun i => τ i ω)) ∂P) := by
                  intro k F F₁ F₂ h₁ h₂ hrec
                  let H : Bool × ((ℕ → Bool) × (ℕ → ℝ)) → ℝ≥0∞ :=
                    fun z => if z.1 then F₁ z.2 else F₂ z.2
                  have hH : Measurable H := Measurable.ite (measurable_fst (measurableSet_singleton true))
                    (h₁.comp measurable_snd) (h₂.comp measurable_snd)
                  have hfac := hFactor (fun _ => 1) H measurable_const hH (by simp)
                  simp only [lintegral_const, measure_univ, one_mul, mul_one] at hfac
                  have hwhole : Measurable (fun ω => ((fun i => ε i ω), (fun i => τ i ω))) :=
                    (measurable_pi_lambda _ (fun i => hseq.events.meas _)).prodMk
                      (measurable_pi_lambda _ (fun i => hseq.clocks.meas _))
                  have htail : Measurable (fun ω => (ε 0 ω, (fun i => ε (i + 1) ω), (fun i => τ (i + 1) ω))) :=
                    (hseq.events.meas 0).prodMk
                      ((measurable_pi_lambda _ (fun i => hseq.events.meas _)).prodMk
                        (measurable_pi_lambda _ (fun i => hseq.clocks.meas _)))
                  calc
                    _ = (∫⁻ ω, (k - 1 : ℕ) * ENNReal.ofReal (τ 0 ω) +
                        H (ε 0 ω, (fun i => ε (i + 1) ω), (fun i => τ (i + 1) ω)) ∂P) :=
                      lintegral_congr hrec
                    _ = (k - 1 : ℕ) * (∫⁻ ω, ENNReal.ofReal (τ 0 ω) ∂P) +
                        ∫⁻ b, ∫⁻ ω, H (b, (fun i => ε i ω), (fun i => τ i ω)) ∂P ∂B := by
                      rw [lintegral_add_left (show Measurable (fun ω => (k - 1 : ℕ) * ENNReal.ofReal (τ 0 ω)) by
                          exact measurable_const.mul (hseq.clocks.meas 0).ennreal_ofReal) _,
                        lintegral_const_mul _ (hseq.clocks.meas 0).ennreal_ofReal, hfac]
                    _ = _ := by
                      have hc : (∫⁻ ω, ENNReal.ofReal (τ 0 ω) ∂P) =
                          ENNReal.ofReal (1 / (lam + (c : ℝ) * mu)) := by
                        rw [← lintegral_map (by fun_prop) (hseq.clocks.meas 0), hseq.clocks.law 0]
                        exact hClockMean
                      rw [hc, lintegral_fintype, Fintype.sum_bool]
                      simp only [H, Bool.false_eq_true, ↓reduceIte, hBtrue, hBfalse]
                      ac_rfl
                let V : ℕ → ℕ → ℝ := fun j k =>
                  if h : 1 ≤ j ∧ j ≤ k ∧ k ≤ n then ((1 - Q n lam mu c)⁻¹ *ᵥ N n lam mu c) (mkState j k h)
                  else 0
                have hVnonneg : ∀ j k, 0 ≤ V j k := by
                  intro j k
                  dsimp [V]
                  split_ifs <;> first | exact hmeanNonneg _ | exact le_rfl
                have hVzero : ∀ k, V 0 k = 0 := by simp [V]
                have hVstate : ∀ s : State n, V s.1.1.val s.1.2.val =
                    ((1 - Q n lam mu c)⁻¹ *ᵥ N n lam mu c) s := by
                  intro s
                  have hv : 1 ≤ s.1.1.val ∧ s.1.1.val ≤ s.1.2.val ∧ s.1.2.val ≤ n :=
                    ⟨s.2.1, s.2.2, by have := s.1.2.isLt; omega⟩
                  dsimp [V]
                  rw [dif_pos hv]
                have hVraw : ∀ j k : ℕ, 1 ≤ j → j ≤ k → k ≤ n →
                    V j k = (k - 1 : ℕ) * (1 / (lam + (c : ℝ) * mu)) +
                      qComp lam mu c * V (j - 1) (k - 1) +
                      lam / (lam + (c : ℝ) * mu) * (if k < n then V j (k + 1) else V j k) := by
                  intro j k hj hjk hkn
                  have hsolve : (1 - Q n lam mu c) *ᵥ (fun s => V s.1.1.val s.1.2.val) = N n lam mu c := by
                    simp only [hVstate]
                    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hInvQ, Matrix.one_mulVec]
                  have heq := congrFun hsolve (mkState j k ⟨hj, hjk, hkn⟩)
                  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hQaction V hVzero] at heq
                  change V j k - (if k = n then V (j - 1) (k - 1) else
                    lam / (lam + (c : ℝ) * mu) * V j (k + 1) + qComp lam mu c * V (j - 1) (k - 1)) =
                      localMean n lam mu c k at heq
                  have hkreal : (k - 1 : ℕ) = (k : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
                  by_cases hk : k = n
                  · rw [if_pos hk] at heq
                    rw [if_neg (by omega : ¬ k < n)]
                    unfold localMean at heq
                    rw [if_pos hk, ← hk, ← hkreal] at heq
                    unfold qComp
                    field_simp [hcmu.ne'] at heq
                    field_simp [hrate.ne']
                    nlinarith only [heq]
                  · rw [if_neg hk] at heq
                    rw [if_pos (by omega : k < n)]
                    unfold localMean at heq
                    rw [if_neg hk, ← hkreal] at heq
                    simp only [div_eq_mul_inv, one_div] at heq ⊢
                    linarith only [heq]
                let W : ℕ → ℕ → ℕ → ((ℕ → Bool) × (ℕ → ℝ)) → ℝ≥0∞ :=
                  fun T j k z => ∑ t ∈ Finset.range T,
                    let r := run n ⟨j, k, 0, 0⟩ z.1 t
                    if r.pos = 0 then 0 else (r.len - 1 : ℕ) * ENNReal.ofReal (z.2 t)
                have hWmeas : ∀ T j k, Measurable (W T j k) := by
                  intro T j k
                  have hr : ∀ t,
                      Measurable (fun z : (ℕ → Bool) × (ℕ → ℝ) => (run n ⟨j, k, 0, 0⟩ z.1 t).pos) ∧
                      Measurable (fun z : (ℕ → Bool) × (ℕ → ℝ) => (run n ⟨j, k, 0, 0⟩ z.1 t).len) := by
                    intro t
                    induction t with
                    | zero => exact ⟨measurable_const, measurable_const⟩
                    | succ t ht =>
                      simp only [run, hstepPos, hstepLen]
                      have he : Measurable (fun z : (ℕ → Bool) × (ℕ → ℝ) => z.1 t) := by fun_prop
                      have hpos := ht.1
                      have hlen := ht.2
                      constructor
                      · exact Measurable.ite (hpos (measurableSet_singleton 0)) hpos
                          (Measurable.ite (he (measurableSet_singleton true)) (hpos.sub_const 1) hpos)
                      · exact Measurable.ite (hpos (measurableSet_singleton 0)) hlen
                          (Measurable.ite (he (measurableSet_singleton true)) (hlen.sub_const 1)
                            (Measurable.ite (measurableSet_lt hlen measurable_const) (hlen.add_const 1) hlen))
                  apply Finset.measurable_sum
                  intro t ht
                  apply Measurable.ite ((hr t).1 (measurableSet_singleton 0)) measurable_const
                  have hsub := (hr t).2.sub_const 1
                  fun_prop
                have hWzero : ∀ T k z, W T 0 k z = 0 := by
                  intro T k z
                  have hr : ∀ t, run n ⟨0, k, 0, 0⟩ z.1 t = ⟨0, k, 0, 0⟩ := by
                    intro t
                    induction t with
                    | zero => rfl
                    | succ t ht => simp [run, ht, step]
                  simp [W, hr]
                have hWrec : ∀ T j k, j ≠ 0 → ∀ z,
                    W (T + 1) j k z = (k - 1 : ℕ) * ENNReal.ofReal (z.2 0) +
                      if z.1 0 then W T (j - 1) (k - 1) ((fun i => z.1 (i + 1)), (fun i => z.2 (i + 1)))
                      else if k < n then W T j (k + 1) ((fun i => z.1 (i + 1)), (fun i => z.2 (i + 1)))
                      else W T j k ((fun i => z.1 (i + 1)), (fun i => z.2 (i + 1))) := by
                  intro T j k hj z
                  dsimp only [W]
                  rw [Finset.sum_range_succ', add_comm]
                  simp only [run.eq_1, hj, ↓reduceIte]
                  congr 1
                  split_ifs with he hk
                  · apply Finset.sum_congr rfl
                    intro t ht
                    have hh := hrunCongr (step n ⟨j, k, 0, 0⟩ (z.1 0)) ⟨j - 1, k - 1, 0, 0⟩
                      (fun t => z.1 (t + 1)) t
                      (by simp [step, hj, he]) (by simp [step, hj, he])
                    simpa only [hrunShift] using congrArg
                      (fun p : ℕ × ℕ => if p.1 = 0 then (0 : ℝ≥0∞)
                        else (p.2 - 1 : ℕ) * ENNReal.ofReal (z.2 (t + 1))) (congrArg₂ Prod.mk hh.1 hh.2)
                  · apply Finset.sum_congr rfl
                    intro t ht
                    have hh := hrunCongr (step n ⟨j, k, 0, 0⟩ (z.1 0)) ⟨j, k + 1, 0, 0⟩
                      (fun t => z.1 (t + 1)) t
                      (by simp [step, hj, he, hk]) (by simp [step, hj, he, hk])
                    simpa only [hrunShift] using congrArg
                      (fun p : ℕ × ℕ => if p.1 = 0 then (0 : ℝ≥0∞)
                        else (p.2 - 1 : ℕ) * ENNReal.ofReal (z.2 (t + 1))) (congrArg₂ Prod.mk hh.1 hh.2)
                  · apply Finset.sum_congr rfl
                    intro t ht
                    have hh := hrunCongr (step n ⟨j, k, 0, 0⟩ (z.1 0)) ⟨j, k, 0, 0⟩
                      (fun t => z.1 (t + 1)) t
                      (by simp [step, hj, he, hk]) (by simp [step, hj, he, hk])
                    simpa only [hrunShift] using congrArg
                      (fun p : ℕ × ℕ => if p.1 = 0 then (0 : ℝ≥0∞)
                        else (p.2 - 1 : ℕ) * ENNReal.ofReal (z.2 (t + 1))) (congrArg₂ Prod.mk hh.1 hh.2)
                have hWmean : ∀ T j k, j ≠ 0 →
                    (∫⁻ ω, W (T + 1) j k ((fun i => ε i ω), (fun i => τ i ω)) ∂P) =
                      (k - 1 : ℕ) * ENNReal.ofReal (1 / (lam + (c : ℝ) * mu)) +
                        ENNReal.ofReal (qComp lam mu c) *
                          (∫⁻ ω, W T (j - 1) (k - 1) ((fun i => ε i ω), (fun i => τ i ω)) ∂P) +
                        ENNReal.ofReal (lam / (lam + (c : ℝ) * mu)) *
                          (if k < n then (∫⁻ ω, W T j (k + 1) ((fun i => ε i ω), (fun i => τ i ω)) ∂P)
                           else (∫⁻ ω, W T j k ((fun i => ε i ω), (fun i => τ i ω)) ∂P)) := by
                  intro T j k hj
                  by_cases hk : k < n
                  · simpa only [if_pos hk] using hMeanIntegrate k (W (T + 1) j k)
                      (W T (j - 1) (k - 1)) (W T j (k + 1)) (hWmeas _ _ _) (hWmeas _ _ _)
                      (fun ω => by simpa only [if_pos hk] using hWrec T j k hj ((fun i => ε i ω), (fun i => τ i ω)))
                  · simpa only [if_neg hk] using hMeanIntegrate k (W (T + 1) j k)
                      (W T (j - 1) (k - 1)) (W T j k) (hWmeas _ _ _) (hWmeas _ _ _)
                      (fun ω => by simpa only [if_neg hk] using hWrec T j k hj ((fun i => ε i ω), (fun i => τ i ω)))
                have hVrawE : ∀ j k, 1 ≤ j → j ≤ k → k ≤ n →
                    ENNReal.ofReal (V j k) =
                      (k - 1 : ℕ) * ENNReal.ofReal (1 / (lam + (c : ℝ) * mu)) +
                        ENNReal.ofReal (qComp lam mu c) * ENNReal.ofReal (V (j - 1) (k - 1)) +
                        ENNReal.ofReal (lam / (lam + (c : ℝ) * mu)) *
                          (if k < n then ENNReal.ofReal (V j (k + 1)) else ENNReal.ofReal (V j k)) := by
                  intro j k hj hjk hkn
                  conv_lhs => rw [hVraw j k hj hjk hkn]
                  rw [ENNReal.ofReal_add (add_nonneg (by positivity) (mul_nonneg hq (hVnonneg _ _)))
                      (mul_nonneg hp (by split_ifs <;> exact hVnonneg _ _)),
                    ENNReal.ofReal_add (by positivity) (mul_nonneg hq (hVnonneg _ _)),
                    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hp]
                  split_ifs <;> simp
                have hWbound : ∀ T j k, 1 ≤ j → j ≤ k → k ≤ n →
                    (∫⁻ ω, W T j k ((fun i => ε i ω), (fun i => τ i ω)) ∂P) ≤ ENNReal.ofReal (V j k) := by
                  intro T
                  induction T with
                  | zero => intro j k hj hjk hkn; simp [W]
                  | succ T hT =>
                    intro j k hj hjk hkn
                    rw [hWmean T j k (by omega), hVrawE j k hj hjk hkn]
                    have hcomp : (∫⁻ ω, W T (j - 1) (k - 1) ((fun i => ε i ω), (fun i => τ i ω)) ∂P) ≤
                        ENNReal.ofReal (V (j - 1) (k - 1)) := by
                      by_cases hj2 : 2 ≤ j
                      · exact hT _ _ (by omega) (by omega) (by omega)
                      · have hjeq : j = 1 := by omega
                        simp [hjeq, hWzero, hVzero]
                    have harr : (if k < n then (∫⁻ ω, W T j (k + 1) ((fun i => ε i ω), (fun i => τ i ω)) ∂P)
                        else (∫⁻ ω, W T j k ((fun i => ε i ω), (fun i => τ i ω)) ∂P)) ≤
                        (if k < n then ENNReal.ofReal (V j (k + 1)) else ENNReal.ofReal (V j k)) := by
                      split_ifs with hk
                      · exact hT _ _ hj (by omega) (by omega)
                      · exact hT _ _ hj hjk hkn
                    gcongr
                have hwholeMeas : Measurable (fun ω => ((fun i => ε i ω), (fun i => τ i ω))) :=
                  (measurable_pi_lambda _ (fun i => hseq.events.meas _)).prodMk
                    (measurable_pi_lambda _ (fun i => hseq.clocks.meas _))
                have hWmono : ∀ j k, Monotone (fun T ω => W T j k ((fun i => ε i ω), (fun i => τ i ω))) := by
                  intro j k T U hTU ω
                  dsimp only [W]
                  exact Finset.sum_le_sum_of_subset (Finset.range_mono hTU)
                have hEbound : ∀ j k, 1 ≤ j → j ≤ k → k ≤ n →
                    (∫⁻ ω, exposure n j k ε τ ω ∂P) ≤ ENNReal.ofReal (V j k) := by
                  intro j k hj hjk hkn
                  have heq : exposure n j k ε τ =
                      fun ω => ⨆ T, W T j k ((fun i => ε i ω), (fun i => τ i ω)) := by
                    funext ω
                    exact ENNReal.tsum_eq_iSup_nat
                  rw [heq]
                  change (∫⁻ ω, ⨆ T, W T j k ((fun i => ε i ω), (fun i => τ i ω)) ∂P) ≤ ENNReal.ofReal (V j k)
                  rw [lintegral_iSup (f := fun T ω => W T j k ((fun i => ε i ω), (fun i => τ i ω)))
                    (fun T => (hWmeas T j k).comp hwholeMeas) (hWmono j k)]
                  exact iSup_le fun T => hWbound T j k hj hjk hkn
                let A : ℕ → ℕ → ℝ≥0∞ := fun j k => ∫⁻ ω, exposure n j k ε τ ω ∂P
                have hAzero : ∀ k, A 0 k = 0 := by simp [A, hexpZero 0 _ rfl]
                have hAfinite : ∀ j k, j = 0 ∨ (1 ≤ j ∧ j ≤ k ∧ k ≤ n) → A j k ≠ ⊤ := by
                  intro j k h
                  rcases h with h | ⟨hj, hjk, hkn⟩
                  · subst j; simp [hAzero]
                  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hEbound j k hj hjk hkn)
                have hAraw : ∀ j k, j ≠ 0 →
                    A j k = (k - 1 : ℕ) * ENNReal.ofReal (1 / (lam + (c : ℝ) * mu)) +
                      ENNReal.ofReal (qComp lam mu c) * A (j - 1) (k - 1) +
                      ENNReal.ofReal (lam / (lam + (c : ℝ) * mu)) *
                        (if k < n then A j (k + 1) else A j k) := by
                  intro j k hj
                  by_cases hk : k < n
                  · simpa only [A, E, exposure, if_pos hk] using hMeanIntegrate k (E j k)
                      (E (j - 1) (k - 1)) (E j (k + 1)) (hEmeas _ _) (hEmeas _ _)
                      (fun ω => by simpa only [E, exposure, if_pos hk] using hexpStep j k hj ω)
                  · simpa only [A, E, exposure, if_neg hk] using hMeanIntegrate k (E j k)
                      (E (j - 1) (k - 1)) (E j k) (hEmeas _ _) (hEmeas _ _)
                      (fun ω => by simpa only [E, exposure, if_neg hk] using hexpStep j k hj ω)
                let m : ℕ → ℕ → ℝ := fun j k => (A j k).toReal
                have hmzero : ∀ k, m 0 k = 0 := by simp [m, hAzero]
                have hmraw : ∀ j k, 1 ≤ j → j ≤ k → k ≤ n →
                    m j k = (k - 1 : ℕ) * (1 / (lam + (c : ℝ) * mu)) +
                      qComp lam mu c * m (j - 1) (k - 1) +
                      lam / (lam + (c : ℝ) * mu) * (if k < n then m j (k + 1) else m j k) := by
                  intro j k hj hjk hkn
                  have hc : A (j - 1) (k - 1) ≠ ⊤ := hAfinite _ _ (by omega)
                  have hs : A j k ≠ ⊤ := hAfinite _ _ (by omega)
                  have hr : (if k < n then A j (k + 1) else A j k) ≠ ⊤ := by
                    split_ifs with hk
                    · exact hAfinite _ _ (by omega)
                    · exact hs
                  have heq := congrArg ENNReal.toReal (hAraw j k (by omega))
                  rw [ENNReal.toReal_add
                    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top,
                      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc⟩)
                    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr),
                    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
                      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)] at heq
                  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity :
                    0 ≤ 1 / (lam + (c : ℝ) * mu)), ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal hp] at heq
                  split_ifs at heq ⊢ <;> exact heq
                have hmrows : ∀ j k, 1 ≤ j → j ≤ k → k ≤ n →
                    m j k = localMean n lam mu c k +
                      (if k = n then m (j - 1) (k - 1) else
                        lam / (lam + (c : ℝ) * mu) * m j (k + 1) + qComp lam mu c * m (j - 1) (k - 1)) := by
                  intro j k hj hjk hkn
                  have heq := hmraw j k hj hjk hkn
                  have hkreal : (k - 1 : ℕ) = (k : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
                  by_cases hk : k = n
                  · rw [if_neg (by omega : ¬ k < n)] at heq
                    rw [if_pos hk]
                    unfold localMean
                    rw [if_pos hk, show (n : ℝ) - 1 = (k - 1 : ℕ) by rw [hkreal, hk]]
                    unfold qComp at heq
                    field_simp [hrate.ne'] at heq
                    field_simp [hcmu.ne']
                    nlinarith only [heq]
                  · rw [if_pos (by omega : k < n)] at heq
                    rw [if_neg hk]
                    unfold localMean
                    rw [if_neg hk, ← hkreal]
                    simp only [div_eq_mul_inv, one_div] at heq ⊢
                    linarith only [heq]
                have hmSolve : (1 - Q n lam mu c) *ᵥ (fun s : State n => m s.1.1.val s.1.2.val) = N n lam mu c := by
                  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
                  funext s
                  simp only [Pi.sub_apply, hQaction m hmzero]
                  have heq := hmrows s.1.1.val s.1.2.val s.2.1 s.2.2 (by have := s.1.2.isLt; omega)
                  change m s.1.1.val s.1.2.val - _ = localMean n lam mu c s.1.2.val
                  linarith only [heq]
                have hmMatrix : (fun s : State n => m s.1.1.val s.1.2.val) = (1 - Q n lam mu c)⁻¹ *ᵥ N n lam mu c := by
                  rw [← hmSolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hInvQ, Matrix.one_mulVec]
                have hMean : ∀ s : State n, (∫⁻ ω, exposure n s.1.1.val s.1.2.val ε τ ω ∂P) =
                    ENNReal.ofReal (((1 - Q n lam mu c)⁻¹ *ᵥ N n lam mu c) s) := by
                  intro s
                  have hs : A s.1.1.val s.1.2.val ≠ ⊤ := hAfinite _ _ (by
                    right; exact ⟨s.2.1, s.2.2, by have := s.1.2.isLt; omega⟩)
                  rw [← hmMatrix]
                  exact (ENNReal.ofReal_toReal hs).symm
                refine ⟨hInvQ, ?_, ?_⟩
                · intro s
                  refine ⟨hmeanNonneg s, ?_⟩
                  exact hMean s
                · intro η hη hη1
                  refine ⟨fun s => hGFint η hη hη1 _ _, hInvDG η, hGFmatrix η hη hη1,
                    hGFBellman η hη hη1, ?_, ?_, ?_, ?_⟩
                  · simpa [hGFzero] using hGFrows η hη hη1 1 n (by omega) hn (le_refl n)
                  · intro k hk hkn
                    simpa [hGFzero, show k ≠ n by omega] using
                      hGFrows η hη hη1 1 k (by omega) hk (by omega)
                  · intro j hj hjn
                    simpa using hGFrows η hη hη1 j n (by omega) hjn (le_refl n)
                  · intro j k hj hjk hkn
                    simpa [show k ≠ n by omega] using hGFrows η hη hη1 j k (by omega) hjk (by omega)
