-- Prove2me | solution 1 for LargeBSP.Homog.Supplement.lemma_A2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:07.408487+00:00
-- url     : https://prove2.me/submissions/696bdf06-7064-4570-80b4-936d4d8ae4c2

import Mathlib
import Definitions.hex_27.hex_17.Def_LargeBSP_Homog_Supplement_PureBundle

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open LargeBSP
open LargeBSP.Homog
open LargeBSP.Homog.Supplement

/-- Lemma A2 for every selection of optimal pure-bundle prices and every real beta>1/2.
The standard deviation is required positive; the zero law refutes the unqualified statement. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hXm : ∀ i, Measurable (X i)) (hXi : iIndepFun X P)
    (hXlaw : ∀ i, Measure.map (X i) P = ν)
    (hν0 : ν (Set.Iio 0) = 0) (hν1 : Integrable id ν) (hν2 : MemLp id 2 ν)
    (hσ : 0 < sd ν) (hcramer : CramerCondition ν)
    (pstar : ℕ → ℝ) (hp : ∀ N, 0 < N → IsPureOptimum P X N (pstar N)) :
    Tendsto (fun N : ℕ => discount ν pstar N / Real.sqrt N) atTop atTop ∧
    ∀ β : ℝ, 1 / 2 < β →
      Asymptotics.IsLittleO atTop (discount ν pstar) (fun N : ℕ => (N : ℝ) ^ β) := by
        set μ : ℝ := ∫ x, x ∂ν with hμdef
        set S : ℕ → Ω → ℝ := fun N ω => ∑ i ∈ Finset.range N, X i ω with hSdef
        have hV : ∀ N ω, V (fun i => X i ω) N N = S N ω := by
          intro N ω
          simp only [V, topSet, hSdef]
          congr 1
          apply Finset.filter_true_of_mem
          intro i hi
          simp only [rank]
          have hsub : (Finset.range N).filter (fun j => X i ω < X j ω ∨ (X j ω = X i ω ∧ j < i))
              ⊆ (Finset.range N).erase i := by
            intro j hj
            simp only [Finset.mem_filter] at hj
            simp only [Finset.mem_erase]
            refine ⟨?_, hj.1⟩
            rintro rfl
            rcases hj.2 with h | h
            · exact lt_irrefl _ h
            · exact lt_irrefl _ h.2
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi, Finset.card_range] at this
          have : i < N := Finset.mem_range.1 hi
          omega
        have hνae : ∀ᵐ x ∂ν, 0 ≤ x := by
          rw [ae_iff]
          convert hν0 using 2
          ext x; simp
        have hXae : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω := by
          intro i
          have := (hXlaw i) ▸ hνae
          exact ae_of_ae_map (hXm i).aemeasurable this
        have hXint : ∀ i, Integrable (X i) P := by
          intro i
          have : Integrable id (P.map (X i)) := by rw [hXlaw i]; exact hν1
          exact (integrable_map_measure (by fun_prop) (hXm i).aemeasurable).1 this
        have hXmean : ∀ i, ∫ ω, X i ω ∂P = μ := by
          intro i
          rw [hμdef, ← hXlaw i, integral_map (hXm i).aemeasurable (by fun_prop)]
        have hSm : ∀ N, Measurable (S N) := by
          intro N
          exact Finset.measurable_sum _ (fun i _ => hXm i)
        have hSint : ∀ N, Integrable (S N) P := fun N => integrable_finsetSum _ (fun i _ => hXint i)
        have hSmean : ∀ N, ∫ ω, S N ω ∂P = N * μ := by
          intro N
          simp only [hSdef]
          rw [integral_finsetSum _ (fun i _ => hXint i)]
          simp [hXmean]
        have hSae : ∀ N, ∀ᵐ ω ∂P, 0 ≤ S N ω := by
          intro N
          have := ae_all_iff.2 hXae
          filter_upwards [this] with ω hω
          exact Finset.sum_nonneg (fun i _ => hω i)
        set m2 : ℝ := ∫ x, x ^ 2 ∂ν with hm2def
        have hm2 : 0 ≤ m2 := integral_nonneg (fun x => sq_nonneg x)
        set K : ℝ := m2 + 1 with hKdef
        have hK : 0 < K := by linarith
        have hexp : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
          intro u hu
          have h := Real.sum_le_exp_of_nonneg hu 4
          simp [Finset.sum_range_succ, Nat.factorial] at h
          have hA : 0 < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
          have h2 : 1 ≤ (1 - u + u ^ 2 / 2) * Real.exp u := by
            have : 1 ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
              nlinarith [sq_nonneg (u - 1), sq_nonneg u, mul_nonneg hu (sq_nonneg u), mul_nonneg (mul_nonneg hu hu) (sq_nonneg u), mul_nonneg hu (sq_nonneg (u-1))]
            calc (1:ℝ) ≤ _ := this
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ hA.le
                linarith
          calc Real.exp (-u) = Real.exp (-u) * 1 := by ring
            _ ≤ Real.exp (-u) * ((1 - u + u ^ 2 / 2) * Real.exp u) :=
                mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
            _ = (1 - u + u ^ 2 / 2) * (Real.exp (-u) * Real.exp u) := by ring
            _ = 1 - u + u ^ 2 / 2 := by rw [← Real.exp_add]; simp
        have hν1' : Integrable (fun x : ℝ => x) ν := hν1
        have hνsq : Integrable (fun x : ℝ => x ^ 2) ν := hν2.integrable_sq
        have hmgf1 : ∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-s * x) ∂ν ≤ Real.exp (-s * μ + s ^ 2 * K / 2) := by
          intro s hs
          have hint : Integrable (fun x : ℝ => Real.exp (-s * x)) ν := by
            refine Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop) ?_
            filter_upwards [hνae] with x hx
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            apply Real.exp_le_one_iff.2
            nlinarith
          have hint2 : Integrable (fun x : ℝ => 1 - s * x + s ^ 2 / 2 * x ^ 2) ν :=
            ((integrable_const (1:ℝ)).sub (hν1'.const_mul s)).add (hνsq.const_mul (s ^ 2 / 2))
          have h1 : ∫ x, Real.exp (-s * x) ∂ν ≤ ∫ x, (1 - s * x + s ^ 2 / 2 * x ^ 2) ∂ν := by
            apply integral_mono_ae hint hint2
            filter_upwards [hνae] with x hx
            have := hexp (s * x) (mul_nonneg hs hx)
            calc Real.exp (-s * x) = Real.exp (-(s * x)) := by ring_nf
              _ ≤ _ := this
              _ = _ := by ring
          have h2 : ∫ x, (1 - s * x + s ^ 2 / 2 * x ^ 2) ∂ν = 1 - s * μ + s ^ 2 / 2 * m2 := by
            have hA : Integrable (fun x : ℝ => 1 - s * x) ν := (integrable_const (1:ℝ)).sub (hν1'.const_mul s)
            rw [integral_add (f := fun x : ℝ => 1 - s * x) (g := fun x : ℝ => s ^ 2 / 2 * x ^ 2) hA (hνsq.const_mul (s ^ 2 / 2)),
              integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => s * x) (integrable_const (1:ℝ)) (hν1'.const_mul s), integral_const_mul, integral_const_mul]
            simp [hμdef, hm2def]
          rw [h2] at h1
          refine h1.trans ?_
          have := Real.add_one_le_exp (-s * μ + s ^ 2 * K / 2)
          have : s ^ 2 / 2 * m2 ≤ s ^ 2 * K / 2 := by
            rw [hKdef]; nlinarith [sq_nonneg s]
          linarith
        have hmgfX : ∀ i t, mgf (X i) P t = ∫ x, Real.exp (t * x) ∂ν := by
          intro i t
          rw [mgf, ← hXlaw i, integral_map (hXm i).aemeasurable (by fun_prop)]
        have hchern : ∀ N : ℕ, 0 < N → ∀ a : ℝ, 0 ≤ a →
            P.real {ω | S N ω ≤ N * μ - a} ≤ Real.exp (-(a ^ 2) / (2 * N * K)) := by
          intro N hN a ha
          have hNr : (0:ℝ) < N := by exact_mod_cast hN
          set s : ℝ := a / (N * K) with hsdef
          have hs : 0 ≤ s := by positivity
          have hint : Integrable (fun ω => Real.exp (-s * S N ω)) P := by
            refine Integrable.mono' (integrable_const (1:ℝ)) ((hSm N).const_mul _).exp.aestronglyMeasurable ?_
            filter_upwards [hSae N] with ω hω
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            apply Real.exp_le_one_iff.2
            nlinarith
          have h1 := measure_le_le_exp_mul_mgf (μ := P) (X := S N) (t := -s) (N * μ - a) (by linarith) hint
          have hSfun : S N = ∑ i ∈ Finset.range N, X i := by
            ext ω; simp [hSdef, Finset.sum_apply]
          have h2 : mgf (S N) P (-s) ≤ Real.exp (N * (-s * μ + s ^ 2 * K / 2)) := by
            rw [hSfun, hXi.mgf_sum hXm, Real.exp_nat_mul]
            rw [← Finset.card_range N, ← Finset.prod_const]
            rw [Finset.card_range]
            apply Finset.prod_le_prod (fun i _ => mgf_nonneg)
            intro i _
            rw [hmgfX]
            exact hmgf1 s hs
          refine h1.trans ?_
          calc Real.exp (-(-s) * (N * μ - a)) * mgf (S N) P (-s)
              ≤ Real.exp (-(-s) * (N * μ - a)) * Real.exp (N * (-s * μ + s ^ 2 * K / 2)) :=
                mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
            _ = Real.exp (-(a ^ 2) / (2 * N * K)) := by
                rw [← Real.exp_add]
                congr 1
                rw [hsdef]
                field_simp
                ring
        have hR : ∀ N p, pureRevenue P X N p = p * P.real {ω | p ≤ S N ω} := by
          intro N p
          simp only [pureRevenue, hV, measureReal_def]
        have hRle : ∀ N p, 0 ≤ p → pureRevenue P X N p ≤ p := by
          intro N p hp0
          rw [hR]
          calc p * P.real {ω | p ≤ S N ω} ≤ p * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hp0
            _ = p := mul_one p
        have hL : ∀ N : ℕ, 0 < N → ∀ a : ℝ, 0 ≤ a → a ≤ N * μ →
            N * μ - a - N * μ * Real.exp (-(a ^ 2) / (2 * N * K)) ≤ pureRevenue P X N (N * μ - a) := by
          intro N hN a ha haN
          rw [hR]
          set q := (N:ℝ) * μ - a with hq
          have hq0 : 0 ≤ q := by linarith
          have h1 : 1 ≤ P.real {ω | q ≤ S N ω} + P.real {ω | S N ω ≤ q} := by
            calc (1:ℝ) = P.real Set.univ := by simp
              _ ≤ P.real ({ω | q ≤ S N ω} ∪ {ω | S N ω ≤ q}) := by
                refine measureReal_mono ?_ (measure_ne_top _ _)
                intro ω _
                rcases le_total q (S N ω) with h | h
                · exact Or.inl h
                · exact Or.inr h
              _ ≤ _ := measureReal_union_le _ _
          have h2 := hchern N hN a ha
          have h3 : q * P.real {ω | S N ω ≤ q} ≤ N * μ * Real.exp (-(a ^ 2) / (2 * N * K)) :=
            mul_le_mul (by linarith) h2 measureReal_nonneg (by linarith)
          nlinarith
        have hpstar : ∀ N : ℕ, 0 < N → ∀ q : ℝ, 0 ≤ q → pureRevenue P X N q ≤ pstar N := by
          intro N hN q hq0
          exact ((hp N hN).2 q hq0).trans (hRle N _ (hp N hN).1)
        have hU : ∀ (N : ℕ) (c p : ℝ), c ≤ p → pureRevenue P X N p ≤
            N * μ - (N * μ / 2) * P.real {ω | N * μ / 2 ≤ S N ω ∧ S N ω < c} := by
          intro N c p hcp
          set A := {ω | N * μ / 2 ≤ S N ω ∧ S N ω < c} with hA
          set B := {ω | p ≤ S N ω} with hB
          have hmA : MeasurableSet A :=
            (measurableSet_le measurable_const (hSm N)).inter (measurableSet_lt (hSm N) measurable_const)
          have hmB : MeasurableSet B := measurableSet_le measurable_const (hSm N)
          rw [hR]
          have e1 : p * P.real B = ∫ ω, B.indicator (fun _ => p) ω ∂P := by
            rw [integral_indicator_const _ hmB]; simp [smul_eq_mul, mul_comm]
          have e2 : ∫ ω, (S N ω - A.indicator (fun _ => (N:ℝ) * μ / 2) ω) ∂P
              = N * μ - (N * μ / 2) * P.real A := by
            rw [integral_sub (hSint N) ((integrable_const _).indicator hmA), integral_indicator_const _ hmA,
              hSmean]
            simp [smul_eq_mul, mul_comm]
          rw [e1, ← e2]
          apply integral_mono_ae ((integrable_const _).indicator hmB)
            ((hSint N).sub ((integrable_const _).indicator hmA))
          filter_upwards [hSae N] with ω hω
          show B.indicator (fun _ => p) ω ≤ S N ω - A.indicator (fun _ => (N:ℝ) * μ / 2) ω
          by_cases hb : ω ∈ B
          · have hna : ω ∉ A := by
              intro ha
              simp only [hA, hB, Set.mem_ofPred_eq] at ha hb
              linarith [ha.2]
            rw [Set.indicator_of_mem hb, Set.indicator_of_notMem hna]
            simp only [hB, Set.mem_ofPred_eq] at hb
            linarith
          · rw [Set.indicator_of_notMem hb]
            by_cases ha : ω ∈ A
            · rw [Set.indicator_of_mem ha]
              simp only [hA, Set.mem_ofPred_eq] at ha
              linarith [ha.1]
            · rw [Set.indicator_of_notMem ha]
              linarith
        have hμpos : 0 < μ := by
          have hμ0 : 0 ≤ μ := integral_nonneg_of_ae hνae
          rcases hμ0.lt_or_eq with h | h
          · exact h
          exfalso
          have h0 : (fun x : ℝ => x) =ᵐ[ν] 0 :=
            (integral_eq_zero_iff_of_nonneg_ae hνae hν1').1 (by rw [← hμdef, h])
          have : sd ν = 0 := by
            unfold sd
            rw [← hμdef, ← h]
            have : ∫ x, (x - 0) ^ 2 ∂ν = 0 := by
              apply integral_eq_zero_of_ae
              filter_upwards [h0] with x hx
              simp at hx; simp [hx]
            rw [this, Real.sqrt_zero]
          linarith
        have hclt : ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
            ∀ᶠ N : ℕ in atTop, δ ≤ P.real {ω | S N ω < N * μ - M * Real.sqrt N} := by
          intro M hM
          have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
            ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hXlaw, hXlaw]⟩
          have hX0 : MemLp (X 0) 2 P := by
            have : MemLp id 2 (P.map (X 0)) := by rw [hXlaw 0]; exact hν2
            exact (memLp_map_measure_iff (by fun_prop) (hXm 0).aemeasurable).1 this
          have hv : 0 < Var[X 0; P] := by
            rw [← variance_id_map (hXm 0).aemeasurable, hXlaw 0, variance_eq_integral measurable_id.aemeasurable]
            have : 0 < ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν := Real.sqrt_pos.1 hσ
            simpa using this
          have hv' : Var[X 0; P].toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
          set G := gaussianReal 0 Var[X 0; P].toNNReal with hG
          have T := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := G) (Y := id) HasLaw.id hX0 hXi hident
          have L := ProbabilityMeasure.le_liminf_measure_open_of_tendsto T.tendsto (isOpen_Iio (a := -M))
          simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at L
          have hGpos : 0 < G (Set.Iio (-M)) := by
            apply pos_iff_ne_zero.2
            intro h
            have := gaussianReal_absolutelyContinuous' 0 hv' h
            simp at this
          have hlt : G (Set.Iio (-M)) / 2 < G (Set.Iio (-M)) :=
            ENNReal.half_lt_self hGpos.ne' (measure_ne_top _ _)
          have hev := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt L)
          refine ⟨(G (Set.Iio (-M)) / 2).toReal, ?_, ?_⟩
          · apply ENNReal.toReal_pos
            · exact (ENNReal.half_pos hGpos.ne').ne'
            · exact ENNReal.div_ne_top (measure_ne_top _ _) (by norm_num)
          filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
          have hZm : Measurable (fun ω => (√(N:ℝ))⁻¹ * (∑ k ∈ Finset.range N, X k ω - N * P[X 0])) := by
            have := hSm N
            simp only [hSdef] at this
            fun_prop
          rw [Measure.map_apply hZm measurableSet_Iio] at hN
          have hset : (fun ω => (√(N:ℝ))⁻¹ * (∑ k ∈ Finset.range N, X k ω - N * P[X 0])) ⁻¹' Set.Iio (-M)
              = {ω | S N ω < N * μ - M * Real.sqrt N} := by
            ext ω
            have hsq : 0 < √(N:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN0)
            simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, hSdef]
            rw [show P[X 0] = μ from hXmean 0]
            rw [inv_mul_lt_iff₀ hsq]
            constructor <;> intro h <;> nlinarith
          rw [hset] at hN
          rw [measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) hN.le
        have hexpN : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Real.exp (-(c * N)) < ε := by
          intro c hc ε hε
          have h : Tendsto (fun N : ℕ => Real.exp (-(c * N))) atTop (𝓝 0) :=
            Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
          exact (tendsto_order.1 h).2 ε hε
        have hA : Tendsto (fun N : ℕ => discount ν pstar N / Real.sqrt N) atTop atTop := by
          rw [tendsto_atTop]
          intro M0
          set M := max M0 1 with hMdef
          have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
          obtain ⟨δ, hδ, hev⟩ := hclt M hM
          set η := μ * δ / 8 with hη
          have hηpos : 0 < η := by positivity
          filter_upwards [hev, eventually_gt_atTop 0, hexpN (η^2/(2*K)) (by positivity) (δ/8) (by positivity),
            hexpN (μ^2/(8*K)) (by positivity) (δ/8) (by positivity)] with N hN hN0 he1 he2
          have hNr : (0:ℝ) < N := by exact_mod_cast hN0
          have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
          have hδ1 : δ ≤ 1 := hN.trans measureReal_le_one
          have hημ : η ≤ μ := by rw [hη]; nlinarith
          have hpc : pstar N ≤ N * μ - M * Real.sqrt N := by
            by_contra hcon
            push Not at hcon
            have hU1 := hU N (N * μ - M * Real.sqrt N) (pstar N) hcon.le
            have hL1 := hL N hN0 (η * N) (by positivity) (by nlinarith)
            have hq := (hp N hN0).2 (N * μ - η * N) (by nlinarith)
            have hunion : P.real {ω | S N ω < N * μ - M * Real.sqrt N} ≤
                P.real {ω | N * μ / 2 ≤ S N ω ∧ S N ω < N * μ - M * Real.sqrt N} +
                P.real {ω | S N ω ≤ N * μ - N * μ / 2} := by
              refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
              intro ω hω
              simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
              by_cases h : N * μ / 2 ≤ S N ω
              · exact Or.inl ⟨h, hω⟩
              · right; linarith
            have hc2 := hchern N hN0 (N * μ / 2) (by positivity)
            have e1 : -((η * N) ^ 2) / (2 * N * K) = -(η ^ 2 / (2 * K) * N) := by field_simp <;> ring
            have e2 : -((N * μ / 2) ^ 2) / (2 * N * K) = -(μ ^ 2 / (8 * K) * N) := by field_simp <;> ring
            rw [e1] at hL1
            rw [e2] at hc2
            have key : N * μ - η * N - N * μ * Real.exp (-(η ^ 2 / (2 * K) * N)) ≤
                N * μ - N * μ / 2 * (δ - Real.exp (-(μ ^ 2 / (8 * K) * N))) := by
              have := hL1.trans (hq.trans hU1)
              have hPA : δ - Real.exp (-(μ ^ 2 / (8 * K) * N)) ≤
                  P.real {ω | N * μ / 2 ≤ S N ω ∧ S N ω < N * μ - M * Real.sqrt N} := by linarith
              nlinarith [mul_le_mul_of_nonneg_left hPA (by positivity : (0:ℝ) ≤ N * μ / 2)]
            have h3 : η + μ * Real.exp (-(η ^ 2 / (2 * K) * N)) + μ * Real.exp (-(μ ^ 2 / (8 * K) * N)) / 2
                < μ * δ / 2 := by
              rw [hη]; linarith [mul_lt_mul_of_pos_left he1 hμpos, mul_lt_mul_of_pos_left he2 hμpos]
            linarith [mul_lt_mul_of_pos_left h3 hNr]
          have : M ≤ discount ν pstar N / Real.sqrt N := by
            rw [le_div_iff₀ hsq]
            unfold discount
            linarith
          exact (le_max_left _ _).trans this
        refine ⟨hA, ?_⟩
        intro β hβ
        set β' := min β (3/4) with hβ'def
        have hβ'1 : 1/2 < β' := lt_min hβ (by norm_num)
        have hββ : β' ≤ β := min_le_left _ _
        set d := 2 * β' - 1 with hddef
        have hd : 0 < d := by rw [hddef]; linarith
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        have hnn : ∀ᶠ N : ℕ in atTop, 0 ≤ discount ν pstar N := by
          filter_upwards [(tendsto_atTop.1 hA) 0, eventually_gt_atTop 0] with N hN hN0
          have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN0)
          by_contra h
          push Not at h
          have := div_neg_of_neg_of_pos h hsq
          linarith
        set c := (ε / 2) ^ 2 / (2 * K) with hcdef
        have hc : 0 < c := by positivity
        have hT : Tendsto (fun N : ℕ => (N:ℝ) * Real.exp (-(c * (N:ℝ) ^ d))) atTop (𝓝 0) := by
          have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / d) c hc
          have h2 : Tendsto (fun N : ℕ => (N:ℝ) ^ d) atTop atTop :=
            (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
          refine (h1.comp h2).congr' ?_
          filter_upwards with N
          simp only [Function.comp]
          rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_one_div_cancel hd.ne', Real.rpow_one, neg_mul]
        have hev := (tendsto_order.1 hT).2 (ε / (2 * μ)) (by positivity)
        filter_upwards [hnn, hev, eventually_gt_atTop 0] with N hN1 hN2 hN0
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN1,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        have hN1r : (1:ℝ) ≤ N := by exact_mod_cast hN0
        have hNr : (0:ℝ) < N := by linarith
        have hpow : (N:ℝ) ^ β' ≤ (N:ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hN1r hββ
        have hpow1 : 1 ≤ (N:ℝ) ^ β' := Real.one_le_rpow hN1r (by linarith)
        suffices hs : discount ν pstar N ≤ ε * (N:ℝ) ^ β' by
          have := mul_le_mul_of_nonneg_left hpow hε.le
          linarith
        set a := ε / 2 * (N:ℝ) ^ β' with hadef
        have hp0 := (hp N hN0).1
        unfold discount
        rw [← hμdef]
        by_cases haN : a ≤ N * μ
        · have hL1 := hL N hN0 a (by positivity) haN
          have hq := (hp N hN0).2 (N * μ - a) (by linarith)
          have hR1 := hRle N (pstar N) hp0
          have hsq : ((N:ℝ) ^ β') ^ 2 = (N:ℝ) ^ d * N := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_add_one hNr.ne' d]
            congr 1; rw [hddef]; push_cast; ring
          have hexpo : -(a ^ 2) / (2 * N * K) = -(c * (N:ℝ) ^ d) := by
            rw [hadef, mul_pow, hsq, hcdef]
            field_simp
          rw [hexpo] at hL1
          have h4 : μ * ((N:ℝ) * Real.exp (-(c * (N:ℝ) ^ d))) < μ * (ε / (2 * μ)) :=
            mul_lt_mul_of_pos_left hN2 hμpos
          have h5 : μ * (ε / (2 * μ)) = ε / 2 := by field_simp
          have h6 : ε / 2 * 1 ≤ ε / 2 * (N:ℝ) ^ β' := mul_le_mul_of_nonneg_left hpow1 (by positivity)
          have : N * μ * Real.exp (-(c * (N:ℝ) ^ d)) = μ * ((N:ℝ) * Real.exp (-(c * (N:ℝ) ^ d))) := by ring
          linarith
        · push Not at haN
          have : a ≤ ε * (N:ℝ) ^ β' := by
            rw [hadef]; linarith [mul_pos hε (lt_of_lt_of_le one_pos hpow1)]
          linarith
