-- Prove2me | solution 1 for HedgePSNV.Supplement.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:35:58.431825+00:00
-- url     : https://prove2.me/submissions/a70fde65-7df3-4601-9514-68039e4dc66f

import Mathlib
import Definitions.hex_ae.hex_a4.Def_HedgePSNV_Model
import Definitions.hex_62.hex_d8.Def_StochasticOrders_Usual_UsualOrder

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace HedgePSNV.Supplement

open HedgePSNV

/-- Proposition 6, arXiv:2201.01026v4, p.23: suppose Assumptions 1–5 hold (Table EC.3, p.ec2)
and `C_T ⪯ C^M_T`. Let `(P^NV, R^NV)` be the solution of problem (2) (a maximizer of
`E[H_T(P,R)]` over the decision domain at which Assumptions 2 and 3 hold). Then (i) every
maximizer `(P^NV(M), R^NV(M))` of `V_0(P,R) = E^M[H_T(P,R)]` over the decision domain satisfies
`P^NV ≤ P^NV(M)` and `R^NV ≤ R^NV(M)`; and `E[H_T(P,R)] ≤ V_0(P,R)` for all `(P,R)` with
`P ≥ s` (in particular on the decision domain, where `P ≥ c > s`).

**Formalization Note** `C_T ⪯ C^M_T` is `UsualOrder P P^M C_T C_T` (the law of `C_T` under `P`
is below its law under `P^M`). Assumption 1 is imposed on the law of `A_T` under `P` and under
`P^M`. The second clause is printed without the label "(ii)"; it is stated. "For all (P,R)" is
read over the decision domain (p.9) and stated on the larger set `P ≥ s`, as in the published
Proposition 4; for `P < s` the payoff decreases in the market size and the inequality
reverses. No integrability under `P^M` is assumed: `E[H_T(P^NV,R^NV)] > 0` (Assumption 2) forces
`E[(C_T)^−] < ∞`, and under `C_T ⪯ C^M_T` the negative part is smaller under `P^M`. -/
theorem proposition_6_p2o_stage3 (p : Params) {Ω : Type*} [MeasurableSpace Ω] (M : Model p Ω)
    (hM : M.Standing) (h4 : M.Assumption4) (h5 : M.Assumption5)
    (h1P : Assumption1 (M.P.map M.AT)) (h1M : Assumption1 (M.PM.map M.AT))
    (PNV RNV : ℝ) (hNV : IsNVMaximizer p M.P M.AT PNV RNV)
    (h2 : Assumption2 p M.P M.AT PNV RNV) (h3 : Assumption3 p M.P M.AT PNV RNV)
    (hneg : StochasticOrders.Usual.UsualOrder M.P M.PM (M.C p.T) (M.C p.T)) :
    (∀ P' R' : ℝ, IsNVMaximizer p M.PM M.AT P' R' → PNV ≤ P' ∧ RNV ≤ R') ∧
    ∀ P R : ℝ, p.s ≤ P → nvValue p M.P M.AT P R ≤ M.V0 P R := by
      have L_PMprob : IsProbabilityMeasure M.PM := by
        have := hM.prob
        have hI0 : M.I 0 =ᵐ[M.P] fun _ => (0 : ℝ) := by
          obtain ⟨a, -, -, -, hconv⟩ := hM.I_ito.2 0
          have hzero : (fun n => EthierKurtz.itoStepSum M.B 0 n (a n)) = fun _ _ => (0 : ℝ) := by
            funext n ω
            simp [EthierKurtz.itoStepSum]
          rw [hzero] at hconv
          have hc : TendstoInMeasure M.P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) Filter.atTop
              (fun _ => (0 : ℝ)) :=
            tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
              (Filter.Eventually.of_forall fun _ => tendsto_const_nhds)
          exact tendstoInMeasure_ae_unique hconv hc
        have hZ0 : M.Z 0 =ᵐ[M.P] fun _ => (1 : ℝ) := by
          filter_upwards [hI0] with ω hω
          simp [Model.Z, hω]
        have hint : ∫ ω, M.Z p.T ω ∂M.P = 1 := by
          have hce := h5.1.2.2 0 p.T (by positivity) le_rfl
          have h1 : ∫ ω, M.Z p.T ω ∂M.P = ∫ ω, M.Z 0 ω ∂M.P := by
            rw [← integral_condExp (M.F.le 0)]
            exact integral_congr_ae hce
          rw [h1, integral_congr_ae hZ0]
          simp
        have hZint : Integrable (M.Z p.T) M.P := h5.1.2.1 p.T le_rfl
        have hZnn : 0 ≤ᵐ[M.P] M.Z p.T := Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
        constructor
        unfold Model.PM
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hZint hZnn, hint]
        simp
      have L_indep : IndepFun (fun ω => (M.C p.T ω, M.Z p.T ω)) (M.Bt p.T) M.P := by
        -- measurability of Z T wrt G T
        have hZmeas : Measurable[M.G p.T] (M.Z p.T) := by
          have hI : Measurable[M.G p.T] (M.I p.T) := (hM.I_adapted p.T).measurable
          let g : ℝ → Ω → ℝ := fun u ω => M.η ((min u (p.T : ℝ)).toNNReal) ω ^ 2
          have hgc : ∀ ω, Continuous fun u => g u ω := by
            intro ω
            have hc : Continuous fun u : ℝ => (min u (p.T : ℝ)).toNNReal :=
              continuous_real_toNNReal.comp (continuous_id.min continuous_const)
            have h1 := (hM.μ_cont ω).comp hc
            have h2 := (hM.σ_cont ω).comp hc
            refine Continuous.pow ?_ 2
            exact h1.div h2 (fun u => (hM.σ_pos _ ω).ne')
          have hgm : ∀ u, Measurable[M.G p.T] (g u) := by
            intro u
            have hle : (min u (p.T : ℝ)).toNNReal ≤ p.T := by
              rw [Real.toNNReal_le_iff_le_coe]; exact min_le_right _ _
            have hmu : Measurable[M.G p.T] (M.μ ((min u (p.T : ℝ)).toNNReal)) :=
              ((hM.μ_adapted _).mono (M.G.mono hle)).measurable
            have hsig : Measurable[M.G p.T] (M.σ ((min u (p.T : ℝ)).toNNReal)) :=
              ((hM.σ_adapted _).mono (M.G.mono hle)).measurable
            exact (hmu.div hsig).pow_const 2
          have hunc : @Measurable (ℝ × Ω) ℝ (@Prod.instMeasurableSpace ℝ Ω _ (M.G p.T)) _
              (Function.uncurry g) :=
            @measurable_uncurry_of_continuous_of_measurable Ω ℝ ℝ _ _ _ _ _ _ _ _ _ (M.G p.T) g hgc hgm
          have hint : Measurable[M.G p.T] (fun ω => ∫ u, g u ω ∂(volume.restrict (Set.Ioc 0 (p.T : ℝ)))) := by
            have := @StronglyMeasurable.integral_prod_left ℝ Ω ℝ _ (M.G p.T)
              (volume.restrict (Set.Ioc 0 (p.T : ℝ))) _ _ _ g hunc.stronglyMeasurable
            exact this.measurable
          have heq : (fun ω => ∫ u in (0 : ℝ)..(p.T : ℝ), M.η u.toNNReal ω ^ 2) =
              fun ω => ∫ u, g u ω ∂(volume.restrict (Set.Ioc 0 (p.T : ℝ))) := by
            funext ω
            rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
            refine setIntegral_congr_fun measurableSet_Ioc ?_
            intro u hu
            simp only [g, min_eq_left hu.2]
          have hZ : M.Z p.T = fun ω => Real.exp (-(M.I p.T ω) - (1 / 2) *
              ∫ u, g u ω ∂(volume.restrict (Set.Ioc 0 (p.T : ℝ)))) := by
            funext ω
            simp only [Model.Z]
            rw [show (∫ u in (0 : ℝ)..(p.T : ℝ), M.η u.toNNReal ω ^ 2) = _ from congrFun heq ω]
          rw [hZ]
          exact (hI.neg.sub (hint.const_mul _)).exp
        have := hM.prob
        have hBmeas : ∀ t, Measurable (M.B t) := by
          intro t
          have h1 : MeasurableSpace.comap (M.B t) inferInstance ≤ M.G t := by
            rw [hM.filtG t]
            exact le_sup_of_le_left (le_iSup₂_of_le t le_rfl le_rfl)
          exact Measurable.of_comap_le (h1.trans (M.G.le t))
        have hBtmeas : Measurable (M.Bt p.T) := by
          have h1 : MeasurableSpace.comap (fun ω => (M.B p.T ω, M.Bt p.T ω)) inferInstance ≤ M.F p.T := by
            rw [hM.filtF p.T]
            exact le_sup_of_le_left (le_iSup₂_of_le p.T le_rfl le_rfl)
          exact measurable_snd.comp (Measurable.of_comap_le (h1.trans (M.F.le p.T)))
        let Bpath : Ω → (ℝ≥0 → ℝ) := fun ω t => M.B t ω
        let Btpath : Ω → (ℝ≥0 → ℝ) := fun ω t => M.Bt t ω
        have hmB : MeasurableSpace.comap Bpath MeasurableSpace.pi ≤ ‹MeasurableSpace Ω› :=
          Measurable.comap_le (measurable_pi_iff.mpr hBmeas)
        let Np : Set Ω → Prop := fun n => MeasurableSet n ∧ (M.P n = 0 ∨ M.P nᶜ = 0)
        let p1 : Set (Set Ω) := {u | ∃ s n, MeasurableSet[MeasurableSpace.comap Bpath MeasurableSpace.pi] s ∧ Np n ∧ u = s ∩ n}
        have hp1 : IsPiSystem p1 := by
          rintro _ ⟨s1, n1, hs1, hn1, rfl⟩ _ ⟨s2, n2, hs2, hn2, rfl⟩ _
          refine ⟨s1 ∩ s2, n1 ∩ n2, hs1.inter hs2, ⟨hn1.1.inter hn2.1, ?_⟩, by
            ext x; simp only [Set.mem_inter_iff]; tauto⟩
          rcases hn1.2 with h | h
          · exact Or.inl (measure_mono_null Set.inter_subset_left h)
          rcases hn2.2 with h' | h'
          · exact Or.inl (measure_mono_null Set.inter_subset_right h')
          · right; rw [Set.compl_inter]; exact measure_union_null h h'
        have hp1m : ∀ u ∈ p1, MeasurableSet u := by
          rintro _ ⟨s, n, hs, hn, rfl⟩
          exact (hmB _ hs).inter hn.1
        have hGle : M.G p.T ≤ MeasurableSpace.generateFrom p1 := by
          rw [hM.filtG p.T]
          refine sup_le ?_ ?_
          · refine iSup₂_le fun t _ => ?_
            intro u hu
            have hu' : MeasurableSet[MeasurableSpace.comap Bpath MeasurableSpace.pi] u := by
              rcases hu with ⟨v, hv, rfl⟩
              exact ⟨(fun f => f t) ⁻¹' v, measurable_pi_apply t hv, rfl⟩
            refine MeasurableSpace.measurableSet_generateFrom ⟨u, Set.univ, hu',
              ⟨MeasurableSet.univ, Or.inr (by simp)⟩, (Set.inter_univ u).symm⟩
          · refine MeasurableSpace.generateFrom_le fun N hN => ?_
            exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, N, MeasurableSet.univ,
              ⟨hN.1, Or.inl hN.2⟩, (Set.univ_inter N).symm⟩
        have hind0 : Indep (MeasurableSpace.comap Bpath MeasurableSpace.pi) (MeasurableSpace.comap (M.Bt p.T) inferInstance) M.P := by
          have h := (IndepFun_iff_Indep Bpath Btpath M.P).mp hM.indep
          refine indep_of_indep_of_le_right h ?_
          have : M.Bt p.T = (fun f : ℝ≥0 → ℝ => f p.T) ∘ Btpath := rfl
          rw [this, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_pi_apply p.T).comap_le
        have hind1 : Indep (MeasurableSpace.generateFrom p1)
            (MeasurableSpace.comap (M.Bt p.T) inferInstance) M.P := by
          refine IndepSets.indep (MeasurableSpace.generateFrom_le hp1m) hBtmeas.comap_le hp1
            (@MeasurableSpace.isPiSystem_measurableSet Ω (MeasurableSpace.comap (M.Bt p.T) inferInstance)) rfl
            (@MeasurableSpace.generateFrom_measurableSet Ω
              (MeasurableSpace.comap (M.Bt p.T) inferInstance)).symm ?_
          rw [IndepSets_iff]
          rintro _ t ⟨s, n, hs, hn, rfl⟩ ht
          have hst := (Indep_iff _ _ _).mp hind0 s t hs ht
          rcases hn.2 with h | h
          · rw [measure_mono_null (fun x hx => hx.1.2) h, measure_mono_null Set.inter_subset_right h,
              zero_mul]
          · rw [measure_inter_conull h,
              show s ∩ n ∩ t = (s ∩ t) ∩ n by ext x; simp only [Set.mem_inter_iff]; tauto,
              measure_inter_conull h, hst]
        have hpair : Measurable[M.G p.T] (fun ω => (M.C p.T ω, M.Z p.T ω)) :=
          ((hM.C_adapted p.T).measurable).prodMk hZmeas
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_left hind1 (hpair.comap_le.trans hGle)
      have L_cdf (hPM : IsProbabilityMeasure M.PM) (hind : IndepFun (fun ω => (M.C p.T ω, M.Z p.T ω)) (M.Bt p.T) M.P) : ∀ x : ℝ, M.PM {ω | M.AT ω ≤ x} ≤ M.P {ω | M.AT ω ≤ x} := by
        classical
        have := hM.prob
        have hCm : Measurable (M.C p.T) :=
          ((hM.C_adapted p.T).mono (M.G.le p.T)).measurable
        have hWm : Measurable (M.Bt p.T) := by
          have h0 : MeasurableSpace.comap (fun ω => (M.B p.T ω, M.Bt p.T ω)) inferInstance ≤
              M.F p.T := by
            rw [hM.filtF p.T]
            refine le_sup_of_le_left ?_
            exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ p.T) =>
              MeasurableSpace.comap (fun ω => (M.B s ω, M.Bt s ω)) inferInstance) p.T le_rfl
          have h1 : Measurable (fun ω => (M.B p.T ω, M.Bt p.T ω)) :=
            Measurable.of_comap_le (h0.trans (M.F.le p.T))
          exact h1.snd
        have hIm : Measurable (M.I p.T) :=
          ((hM.I_adapted p.T).mono (M.G.le p.T)).measurable
        have hηm : ∀ t, Measurable (M.η t) := fun t =>
          (((hM.μ_adapted t).mono (M.G.le t)).measurable).div
            (((hM.σ_adapted t).mono (M.G.le t)).measurable)
        have hjoint : Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) => M.η u.toNNReal ω ^ 2) := by
          apply measurable_uncurry_of_continuous_of_measurable
          · intro ω
            have h1 : Continuous fun t => M.μ t ω / M.σ t ω :=
              (hM.μ_cont ω).div (hM.σ_cont ω) (fun t => (hM.σ_pos t ω).ne')
            exact (h1.comp continuous_real_toNNReal).pow 2
          · intro u; exact (hηm _).pow_const 2
        have hintm : Measurable (fun ω => ∫ u in (0:ℝ)..(p.T:ℝ), M.η u.toNNReal ω ^ 2) := by
          have hsw : StronglyMeasurable
              (Function.uncurry fun (ω : Ω) (u : ℝ) => M.η u.toNNReal ω ^ 2) :=
            (hjoint.comp measurable_swap).stronglyMeasurable
          simp only [intervalIntegral]
          exact ((hsw.integral_prod_right (ν := volume.restrict (Set.Ioc 0 (p.T:ℝ)))).measurable).sub
            ((hsw.integral_prod_right (ν := volume.restrict (Set.Ioc (p.T:ℝ) 0))).measurable)
        have hZm : Measurable (M.Z p.T) := by
          unfold Model.Z
          exact Real.measurable_exp.comp (hIm.neg.sub (hintm.const_mul _))
        set V : Ω → ℝ × ℝ := fun ω => (M.C p.T ω, M.Z p.T ω) with hV
        have hVm : Measurable V := hCm.prodMk hZm
        have hmap := (indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hWm.aemeasurable).1 hind
        have key : ∀ (g : (ℝ × ℝ) × ℝ → ℝ≥0∞), Measurable g →
            ∫⁻ ω, g (V ω, M.Bt p.T ω) ∂M.P =
              ∫⁻ w, ∫⁻ v, g (v, w) ∂(M.P.map V) ∂(M.P.map (M.Bt p.T)) := by
          intro g hg
          rw [← lintegral_prod_symm' _ hg, ← hmap, lintegral_map hg (hVm.prodMk hWm)]
        have hord : ∀ v : ℝ, M.PM {ω | M.C p.T ω ≤ v} ≤ M.P {ω | M.C p.T ω ≤ v} := by
          intro v
          have hs : MeasurableSet {ω | v < M.C p.T ω} := measurableSet_lt measurable_const hCm
          have e : {ω | M.C p.T ω ≤ v} = {ω | v < M.C p.T ω}ᶜ := by
            ext ω; simp
          rw [e, prob_compl_eq_one_sub hs, prob_compl_eq_one_sub hs]
          exact tsub_le_tsub_left (hneg v) 1
        intro x
        have hAm : Measurable M.AT := by unfold Model.AT; fun_prop
        have hS : MeasurableSet {ω | M.AT ω ≤ x} := measurableSet_le hAm measurable_const
        let g : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q =>
          if q.1.1 + p.σt * q.2 ≤ x then ENNReal.ofReal q.1.2 else 0
        let g' : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q =>
          if q.1.1 + p.σt * q.2 ≤ x then 1 else 0
        have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 + p.σt * q.2 ≤ x} :=
          measurableSet_le (by fun_prop) measurable_const
        have hg : Measurable g :=
          Measurable.ite hset (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const
        have hg' : Measurable g' := Measurable.ite hset measurable_const measurable_const
        have e1 : M.PM {ω | M.AT ω ≤ x} = ∫⁻ ω, g (V ω, M.Bt p.T ω) ∂M.P := by
          unfold Model.PM
          rw [withDensity_apply _ hS, ← lintegral_indicator hS]
          congr 1
        have e2 : M.P {ω | M.AT ω ≤ x} = ∫⁻ ω, g' (V ω, M.Bt p.T ω) ∂M.P := by
          rw [← lintegral_indicator_one hS]
          congr 1
        rw [e1, e2, key g hg, key g' hg']
        apply lintegral_mono
        intro w
        have hTw : MeasurableSet {ω | M.C p.T ω ≤ x - p.σt * w} :=
          measurableSet_le hCm measurable_const
        have i1 : ∫⁻ v, g (v, w) ∂(M.P.map V) = M.PM {ω | M.C p.T ω ≤ x - p.σt * w} := by
          rw [lintegral_map (f := fun v => g (v, w)) (hg.comp (measurable_id.prodMk measurable_const)) hVm]
          unfold Model.PM
          rw [withDensity_apply _ hTw, ← lintegral_indicator hTw]
          congr 1; funext ω
          simp only [Set.indicator, Set.mem_setOf_eq, g, V, Function.comp]
          congr 1
          apply propext; constructor <;> intro h <;> linarith
        have i2 : ∫⁻ v, g' (v, w) ∂(M.P.map V) = M.P {ω | M.C p.T ω ≤ x - p.σt * w} := by
          rw [lintegral_map (f := fun v => g' (v, w)) (hg'.comp (measurable_id.prodMk measurable_const)) hVm,
            ← lintegral_indicator_one hTw]
          congr 1; funext ω
          simp only [Set.indicator, Set.mem_setOf_eq, g', V, Function.comp, Pi.one_apply]
          congr 1
          apply propext; constructor <;> intro h <;> linarith
        exact i1.trans_le ((hord _).trans_eq i2.symm)
      have L_cmp (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Ω → ℝ) (hA : Measurable A) (hle : ∀ x : ℝ, Q {ω | A ω ≤ x} ≤ P {ω | A ω ≤ x}) (hint : ∀ R : ℝ, Integrable (fun ω => max (R - A ω) 0) P) : (∀ R : ℝ, Integrable (fun ω => max (R - A ω) 0) Q) ∧ (∀ R : ℝ, ∫ ω, max (R - A ω) 0 ∂Q ≤ ∫ ω, max (R - A ω) 0 ∂P) ∧ (∀ R R' : ℝ, R ≤ R' → ∫ ω, max (R' - A ω) 0 ∂P - ∫ ω, max (R - A ω) 0 ∂P ≥ ∫ ω, max (R' - A ω) 0 ∂Q - ∫ ω, max (R - A ω) 0 ∂Q) := by
        have H : ∀ g : ℝ → ℝ, Measurable g → (∀ a, 0 ≤ g a) →
            (∀ t : ℝ, 0 < t → Q {ω | t ≤ g (A ω)} ≤ P {ω | t ≤ g (A ω)}) →
            Integrable (fun ω => g (A ω)) P →
            Integrable (fun ω => g (A ω)) Q ∧ ∫ ω, g (A ω) ∂Q ≤ ∫ ω, g (A ω) ∂P := by
          intro g hg hnn hset hP
          have hm : Measurable (fun ω => g (A ω)) := hg.comp hA
          have hlin : ∫⁻ ω, ENNReal.ofReal (g (A ω)) ∂Q ≤ ∫⁻ ω, ENNReal.ofReal (g (A ω)) ∂P := by
            rw [lintegral_eq_lintegral_meas_le Q (Filter.Eventually.of_forall fun ω => hnn (A ω))
                hm.aemeasurable,
              lintegral_eq_lintegral_meas_le P (Filter.Eventually.of_forall fun ω => hnn (A ω))
                hm.aemeasurable]
            exact setLIntegral_mono' measurableSet_Ioi (fun t ht => hset t ht)
          have hPfin : ∫⁻ ω, ENNReal.ofReal (g (A ω)) ∂P < ∞ :=
            (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => hnn (A ω))).1
              hP.hasFiniteIntegral
          have hQ : Integrable (fun ω => g (A ω)) Q :=
            ⟨hm.aestronglyMeasurable,
              (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => hnn (A ω))).2
                (lt_of_le_of_lt hlin hPfin)⟩
          refine ⟨hQ, ?_⟩
          rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hnn (A ω))
              hm.aestronglyMeasurable,
            integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hnn (A ω))
              hm.aestronglyMeasurable]
          exact ENNReal.toReal_mono hPfin.ne hlin
        have H1 : ∀ R : ℝ, Integrable (fun ω => max (R - A ω) 0) Q ∧
            ∫ ω, max (R - A ω) 0 ∂Q ≤ ∫ ω, max (R - A ω) 0 ∂P := by
          intro R
          refine H (fun a => max (R - a) 0) (by fun_prop) (fun a => le_max_right _ _) ?_ (hint R)
          intro t ht
          have : ∀ ω, (t ≤ max (R - A ω) 0 ↔ A ω ≤ R - t) := by
            intro ω
            constructor
            · intro h
              rcases le_total (R - A ω) 0 with h' | h'
              · rw [max_eq_right h'] at h; linarith
              · rw [max_eq_left h'] at h; linarith
            · intro h; exact le_trans (by linarith) (le_max_left _ _)
          simp only [this]
          exact hle (R - t)
        refine ⟨fun R => (H1 R).1, fun R => (H1 R).2, ?_⟩
        intro R R' hRR
        have hd : ∀ a : ℝ, max (R' - a) 0 - max (R - a) 0 = min (R' - R) (max (R' - a) 0) := by
          intro a
          rcases le_total a R with h | h
          · rw [max_eq_left (by linarith : (0:ℝ) ≤ R' - a), max_eq_left (by linarith : (0:ℝ) ≤ R - a),
              min_eq_left (by linarith)]
            ring
          · rw [max_eq_right (by linarith : R - a ≤ 0)]
            rcases le_total a R' with h2 | h2
            · rw [max_eq_left (by linarith : (0:ℝ) ≤ R' - a), min_eq_right (by linarith)]; ring
            · rw [max_eq_right (by linarith : R' - a ≤ 0), min_eq_right (by linarith)]; ring
        have key := H (fun a => min (R' - R) (max (R' - a) 0)) (by fun_prop)
          (fun a => le_min (by linarith) (le_max_right _ _)) ?_ ?_
        · rw [ge_iff_le, ← integral_sub (H1 R').1 (H1 R).1, ← integral_sub (hint R') (hint R)]
          simp only [hd]
          exact key.2
        · intro t ht
          by_cases htR : t ≤ R' - R
          · have : ∀ ω, (t ≤ min (R' - R) (max (R' - A ω) 0) ↔ A ω ≤ R' - t) := by
              intro ω
              rw [le_min_iff]
              constructor
              · rintro ⟨-, h⟩
                rcases le_total (R' - A ω) 0 with h' | h'
                · rw [max_eq_right h'] at h; linarith
                · rw [max_eq_left h'] at h; linarith
              · intro h; exact ⟨htR, le_trans (by linarith) (le_max_left _ _)⟩
            simp only [this]
            exact hle (R' - t)
          · have : ∀ ω, ¬ (t ≤ min (R' - R) (max (R' - A ω) 0)) := by
              intro ω h; exact htR (le_trans h (min_le_left _ _))
            simp [this]
        · have := (hint R').sub (hint R)
          refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
          simp only [Pi.sub_apply]
          exact hd (A ω)
      have L_deriv (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → ℝ) (hA : Measurable A) (hint : ∀ R : ℝ, Integrable (fun ω => max (R - A ω) 0) P) (hcont : Continuous (fun x : ℝ => (P {ω | A ω ≤ x}).toReal)) (R : ℝ) : HasDerivAt (fun R => ∫ ω, max (R - A ω) 0 ∂P) ((P {ω | A ω ≤ R}).toReal) R := by
        set F : ℝ → ℝ := fun x => (P {ω | A ω ≤ x}).toReal with hFdef
        set φ : ℝ → ℝ := fun R => ∫ ω, max (R - A ω) 0 ∂P with hφdef
        have hind : ∀ (x c : ℝ), ∫ ω, c * Set.indicator {ω | A ω ≤ x} (fun _ => (1:ℝ)) ω ∂P
            = c * F x := by
          intro x c
          rw [integral_const_mul, integral_indicator_const (1:ℝ) (measurableSet_le hA measurable_const)]
          simp [hFdef, Measure.real]
        have hintind : ∀ (x c : ℝ),
            Integrable (fun ω => c * Set.indicator {ω | A ω ≤ x} (fun _ => (1:ℝ)) ω) P := by
          intro x c
          exact ((integrable_const (1:ℝ)).indicator (measurableSet_le hA measurable_const)).const_mul c
        have hbd : ∀ h : ℝ, h * F R ≤ φ (R + h) - φ R ∧ φ (R + h) - φ R ≤ h * F (R + h) := by
          intro h
          have hdiff : φ (R + h) - φ R = ∫ ω, (max (R + h - A ω) 0 - max (R - A ω) 0) ∂P := by
            simp only [hφdef]; rw [integral_sub (hint _) (hint _)]
          rw [hdiff, ← hind, ← hind]
          constructor
          · refine integral_mono (hintind _ _) ((hint _).sub (hint _)) (fun ω => ?_)
            simp only [Set.indicator, Set.mem_setOf_eq]
            split_ifs with h1
            · rcases le_total 0 h with hh | hh
              · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
              · rw [max_eq_left (by linarith : (0:ℝ) ≤ R - A ω)]
                rcases le_total (R + h - A ω) 0 with h3 | h3
                · rw [max_eq_right h3]; linarith
                · rw [max_eq_left h3]; linarith
            · push_neg at h1
              rw [max_eq_right (by linarith : R - A ω ≤ 0)]
              simp only [mul_zero, sub_zero]; exact le_max_right _ _
          · refine integral_mono ((hint _).sub (hint _)) (hintind _ _) (fun ω => ?_)
            simp only [Set.indicator, Set.mem_setOf_eq]
            split_ifs with h1
            · rw [max_eq_left (by linarith : (0:ℝ) ≤ R + h - A ω)]
              rcases le_total (R - A ω) 0 with h3 | h3
              · rw [max_eq_right h3]; linarith
              · rw [max_eq_left h3]; linarith
            · push_neg at h1
              rw [max_eq_right (by linarith : R + h - A ω ≤ 0)]
              simp only [mul_zero, zero_sub, neg_nonpos]; exact le_max_right _ _
        rw [hasDerivAt_iff_tendsto_slope_zero]
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hlim : Filter.Tendsto (fun t : ℝ => |F (R + t) - F R|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
          have : Filter.Tendsto (fun t : ℝ => |F (R + t) - F R|) (nhds 0) (nhds (|F (R + 0) - F R|)) :=
            ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const).abs.tendsto 0
              |>.congr (fun _ => rfl)
          simp only [add_zero, sub_self, abs_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ht
        obtain ⟨b1, b2⟩ := hbd t
        rw [Real.norm_eq_abs, smul_eq_mul]
        rcases lt_or_gt_of_ne ht0 with hneg | hpos
        · have hs : φ (R + t) - φ R = t * (t⁻¹ * (φ (R + t) - φ R)) := by field_simp
          rw [hs] at b1 b2
          have e1 : F (R + t) ≤ t⁻¹ * (φ (R + t) - φ R) := (mul_le_mul_left_of_neg hneg).1 b2
          have e2 : t⁻¹ * (φ (R + t) - φ R) ≤ F R := (mul_le_mul_left_of_neg hneg).1 b1
          rw [abs_le]; constructor
          · linarith [neg_abs_le (F (R + t) - F R), le_abs_self (F (R + t) - F R)]
          · linarith [neg_abs_le (F (R + t) - F R)]
        · have e1 : F R ≤ t⁻¹ * (φ (R + t) - φ R) := by
            rw [le_inv_mul_iff₀ hpos]; linarith
          have e2 : t⁻¹ * (φ (R + t) - φ R) ≤ F (R + t) := by
            rw [inv_mul_le_iff₀ hpos]; linarith
          rw [abs_le]; constructor
          · linarith [abs_nonneg (F (R + t) - F R)]
          · linarith [le_abs_self (F (R + t) - F R)]
      have L_Flt1 (F f r r' : ℝ → ℝ) (hFmono : Monotone F) (hF1 : ∀ a, F a ≤ 1) (hr : ∀ a, r a = f a / (1 - F a)) (hr' : ∀ a, HasDerivAt r (r' a) a) (hpos : ∀ a, 0 < 2 * r a ^ 2 + r' a) : ∀ a, F a < 1 := by
        intro a
        by_contra hlt
        have ha : F a = 1 := le_antisymm (hF1 a) (not_lt.mp hlt)
        have hz : ∀ x, a ≤ x → r x = 0 := by
          intro x hx
          have : F x = 1 := le_antisymm (hF1 x) (ha ▸ hFmono hx)
          rw [hr x, this]; simp
        have hev : r =ᶠ[nhds (a + 1)] fun _ => (0:ℝ) := by
          filter_upwards [eventually_gt_nhds (show a < a + 1 by linarith)] with x hx
          exact hz x hx.le
        have hd : HasDerivAt r 0 (a + 1) := (hasDerivAt_const (a + 1) (0:ℝ)).congr_of_eventuallyEq hev
        have h0 : r' (a + 1) = 0 := (hr' (a + 1)).unique hd
        have := hpos (a + 1)
        rw [h0, hz (a + 1) (by linarith)] at this
        norm_num at this
      have L_unique (b c s : ℝ) (hb : 0 < b) (hsc : s < c) (φ F f r r' : ℝ → ℝ) (hφ : ∀ R, HasDerivAt φ (F R) R) (hφnn : ∀ R, 0 ≤ φ R) (hF : ∀ a, HasDerivAt F (f a) a) (hF1 : ∀ a, F a < 1) (hr : ∀ a, r a = f a / (1 - F a)) (hr' : ∀ a, HasDerivAt r (r' a) a) (hpos : ∀ a, 0 < 2 * r a ^ 2 + r' a) (P1 R1 P2 R2 : ℝ) (hmax : ∀ P R, c ≤ P → b * P ≤ R → (P - c) * (R - b * P) - (P - s) * φ R ≤ (P1 - c) * (R1 - b * P1) - (P1 - s) * φ R1) (hposv : 0 < (P1 - c) * (R1 - b * P1) - (P1 - s) * φ R1) (hc2 : c ≤ P2) (hb2 : b * P2 ≤ R2) (hP : P2 ≤ P1) (hR : R2 ≤ R1) (heq : (P2 - c) * (R2 - b * P2) - (P2 - s) * φ R2 = (P1 - c) * (R1 - b * P1) - (P1 - s) * φ R1) : P2 = P1 ∧ R2 = R1 := by
        set V := (P1 - c) * (R1 - b * P1) - (P1 - s) * φ R1 with hV
        have hpF : ∀ a, 0 < 1 - F a := fun a => by linarith [hF1 a]
        -- FOC at any maximizer
        have hfoc : ∀ P R, c ≤ P → b * P ≤ R → (P - c) * (R - b * P) - (P - s) * φ R = V →
            c < P ∧ b * P < R ∧ R + b * c - φ R = 2 * b * P ∧ P - c = (P - s) * F R := by
          intro P R hcP hbP hGV
          have hcP' : c < P := by
            rcases hcP.lt_or_eq with h | h
            · exact h
            · exfalso
              have : (P - s) * φ R ≥ 0 := mul_nonneg (by linarith) (hφnn R)
              rw [← h] at hGV this
              nlinarith
          have hbP' : b * P < R := by
            rcases hbP.lt_or_eq with h | h
            · exact h
            · exfalso
              have : (P - s) * φ R ≥ 0 := mul_nonneg (by linarith) (hφnn _)
              rw [← h] at hGV this
              nlinarith
          refine ⟨hcP', hbP', ?_, ?_⟩
          · -- derivative in P
            have hloc : IsLocalMax (fun t => (t - c) * (R - b * t) - (t - s) * φ R) P := by
              have hPR : P < R / b := by rw [lt_div_iff₀ hb]; linarith
              filter_upwards [eventually_gt_nhds hcP', eventually_lt_nhds hPR] with t ht1 ht2
              have : b * t ≤ R := by rw [lt_div_iff₀ hb] at ht2; linarith
              rw [hGV]; exact hmax t R ht1.le this
            have hd : HasDerivAt (fun t => (t - c) * (R - b * t) - (t - s) * φ R)
                (1 * (R - b * P) + (P - c) * (0 - b * 1) - 1 * φ R) P := by
              have h1 := ((hasDerivAt_id' P).sub_const c).mul
                ((hasDerivAt_const P R).sub ((hasDerivAt_id' P).const_mul b))
              have h2 := ((hasDerivAt_id' P).sub_const s).mul_const (φ R)
              exact h1.sub h2
            have := hloc.hasDerivAt_eq_zero hd
            linarith
          · have hloc : IsLocalMax (fun t => (P - c) * (t - b * P) - (P - s) * φ t) R := by
              filter_upwards [eventually_gt_nhds hbP'] with t ht
              rw [hGV]; exact hmax P t hcP ht.le
            have hd : HasDerivAt (fun t => (P - c) * (t - b * P) - (P - s) * φ t)
                ((P - c) * 1 - (P - s) * F R) R := by
              have h1 := ((hasDerivAt_id' R).sub_const (b * P)).const_mul (P - c)
              have h2 := (hφ R).const_mul (P - s)
              exact h1.sub h2
            have := hloc.hasDerivAt_eq_zero hd
            linarith
        have hc1 : c ≤ P1 := hc2.trans hP
        have hb1 : b * P1 ≤ R1 := by
          by_contra hcon
          push Not at hcon
          have e1 : (P1 - c) * (b * P1 - R1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
          have e2 : (P1 - s) * φ R1 ≥ 0 := mul_nonneg (by linarith) (hφnn _)
          nlinarith
        obtain ⟨hc1', hb1', hu1, hF1'⟩ := hfoc P1 R1 hc1 hb1 rfl
        obtain ⟨hc2', hb2', hu2, hF2'⟩ := hfoc P2 R2 hc2 hb2 heq
        -- R2 = R1
        have hRR : R2 = R1 := by
          by_contra hne
          have hlt : R2 < R1 := lt_of_le_of_ne hR hne
          set u : ℝ → ℝ := fun R => R + b * c - φ R with hu
          set h : ℝ → ℝ := fun R => u R / (2 * b) - s - (c - s) / (1 - F R) with hh
          set h' : ℝ → ℝ := fun R => (1 - F R) / (2 * b) - (c - s) * f R / (1 - F R) ^ 2 with hh'
          have hud : ∀ R, HasDerivAt u (1 - F R) R := by
            intro R
            exact (((hasDerivAt_id' R).add_const (b * c)).sub (hφ R)).congr_deriv (by ring)
          have hhd : ∀ R, HasDerivAt h (h' R) R := by
            intro R
            have h1 := (hud R).div_const (2 * b)
            have hG : HasDerivAt (fun x => 1 - F x) (-(f R)) R :=
              ((hasDerivAt_const R (1:ℝ)).sub (hF R)).congr_deriv (by ring)
            have h2 := (hasDerivAt_const R (c - s)).div hG (hpF R).ne'
            refine ((h1.sub_const s).sub h2).congr_deriv ?_
            simp only [hh']
            have hne := (hpF R).ne'
            field_simp
            ring
          have hzero : ∀ P R, R + b * c - φ R = 2 * b * P → P - c = (P - s) * F R → h R = 0 := by
            intro P R e1 e2
            simp only [hh, hu]
            rw [e1]
            have hne := (hpF R).ne'
            have : (c - s) / (1 - F R) = P - s := by
              rw [div_eq_iff hne]; linarith
            rw [this]; field_simp; ring
          have hz1 := hzero P1 R1 hu1 hF1'
          have hz2 := hzero P2 R2 hu2 hF2'
          -- w strictly increasing
          set w : ℝ → ℝ := fun R => r R / (1 - F R) ^ 2 with hw
          have hwd : ∀ R, HasDerivAt w ((r' R + 2 * r R ^ 2) / (1 - F R) ^ 2) R := by
            intro R
            have hne := (hpF R).ne'
            have hG : HasDerivAt (fun x => 1 - F x) (-(f R)) R :=
              ((hasDerivAt_const R (1:ℝ)).sub (hF R)).congr_deriv (by ring)
            have h1 := (hr' R).div (hG.pow 2) (pow_ne_zero 2 hne)
            refine h1.congr_deriv ?_
            have hf : f R = r R * (1 - F R) := by rw [hr R]; field_simp
            simp only [Pi.pow_apply]
            rw [hf]
            field_simp
            ring
          have hwmono : StrictMono w := strictMono_of_hasDerivAt_pos hwd
            (fun R => div_pos (by linarith [hpos R]) (pow_pos (hpF R) 2))
          -- relation h' and w
          have hh'w : ∀ R, h' R = (1 - F R) / (2 * b) * (1 - 2 * b * (c - s) * w R) := by
            intro R
            have hne := (hpF R).ne'
            simp only [hh', hw]
            have hf : f R = r R * (1 - F R) := by rw [hr R]; field_simp
            rw [hf]
            field_simp
          obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hlt
            (fun x _ => (hhd x).continuousAt.continuousWithinAt) (hz2.trans hz1.symm)
            (fun x _ => hhd x)
          have hwξ : 2 * b * (c - s) * w ξ = 1 := by
            rw [hh'w] at hξ0
            have : (1 - F ξ) / (2 * b) ≠ 0 := (div_pos (hpF ξ) (by linarith)).ne'
            have := (mul_eq_zero.mp hξ0).resolve_left this
            linarith
          have hh'pos : ∀ R, R < ξ → 0 < h' R := by
            intro R hRξ
            rw [hh'w]
            have := hwmono hRξ
            have hk : 0 < 2 * b * (c - s) := by have : 0 < c - s := by linarith
                                                positivity
            have : 2 * b * (c - s) * w R < 1 := by nlinarith
            exact mul_pos (div_pos (hpF R) (by linarith)) (by linarith)
          have hhmono : StrictMonoOn h (Set.Iic ξ) := by
            apply strictMonoOn_of_deriv_pos (convex_Iic ξ)
              (fun x _ => (hhd x).continuousAt.continuousWithinAt)
            intro x hx
            rw [interior_Iic] at hx
            rw [(hhd x).deriv]; exact hh'pos x hx
          have hhneg : ∀ R, R < R2 → h R < 0 := by
            intro R hR2
            have := hhmono (show R ∈ Set.Iic ξ from by simp; linarith [hξ.1])
              (show R2 ∈ Set.Iic ξ from by simp; linarith [hξ.1]) hR2
            linarith
          -- profile
          set Pf : ℝ → ℝ := fun R => u R ^ 2 / (4 * b) - c * R + s * φ R with hPf
          have hPfd : ∀ R, HasDerivAt Pf ((1 - F R) * h R) R := by
            intro R
            have h1 := ((hud R).pow 2).div_const (4 * b)
            have h2 := (hasDerivAt_id' R).const_mul c
            have h3 := (hφ R).const_mul s
            refine ((h1.sub h2).add h3).congr_deriv ?_
            have hne := (hpF R).ne'
            simp only [hh]
            field_simp
            ring
          have hPfanti : StrictAntiOn Pf (Set.Iic R2) := by
            apply strictAntiOn_of_deriv_neg (convex_Iic R2)
              (fun x _ => (hPfd x).continuousAt.continuousWithinAt)
            intro x hx
            rw [interior_Iic] at hx
            rw [(hPfd x).deriv]
            exact mul_neg_of_pos_of_neg (hpF x) (hhneg x hx)
          have hGPf : ∀ R, (u R / (2 * b) - c) * (R - b * (u R / (2 * b))) - (u R / (2 * b) - s) * φ R
              = Pf R := by
            intro R
            simp only [hPf, hu]
            field_simp
            ring
          have hP2u : u R2 / (2 * b) = P2 := by
            simp only [hu]; rw [hu2]; field_simp
          have hucont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hud x).continuousAt
          have hev1 : ∀ᶠ R in nhds R2, c < u R / (2 * b) := by
            have : ContinuousAt (fun R => u R / (2 * b)) R2 := (hucont.div_const _).continuousAt
            exact this.eventually (eventually_gt_nhds (show c < u R2 / (2 * b) by rw [hP2u]; exact hc2'))
          have hev2 : ∀ᶠ R in nhds R2, b * (u R / (2 * b)) < R := by
            have : ContinuousAt (fun R => R - b * (u R / (2 * b))) R2 :=
              (continuous_id.sub (continuous_const.mul (hucont.div_const _))).continuousAt
            have := this.eventually (eventually_gt_nhds (show (0:ℝ) < R2 - b * (u R2 / (2 * b)) by
              rw [hP2u]; linarith))
            filter_upwards [this] with R hR
            linarith
          have hev : ∀ᶠ R in nhdsWithin R2 (Set.Iio R2),
              (c < u R / (2 * b) ∧ b * (u R / (2 * b)) < R) ∧ R ∈ Set.Iio R2 :=
            Filter.Eventually.and (nhdsWithin_le_nhds (hev1.and hev2)) self_mem_nhdsWithin
          obtain ⟨R, ⟨hRa, hRb⟩, hRc⟩ := hev.exists
          have hgt : Pf R2 < Pf R := hPfanti (show R ∈ Set.Iic R2 from Set.mem_Iic.mpr (le_of_lt hRc))
            (show R2 ∈ Set.Iic R2 from Set.mem_Iic.mpr (le_refl R2)) hRc
          have hle := hmax (u R / (2 * b)) R hRa.le hRb.le
          rw [hGPf R] at hle
          have hPf2 : Pf R2 = V := by rw [← hGPf R2, hP2u]; exact heq
          linarith
        refine ⟨?_, hRR⟩
        subst hRR
        have : 2 * b * P2 = 2 * b * P1 := by rw [← hu1, ← hu2]
        have hb2' : (2 * b) ≠ 0 := by positivity
        exact mul_left_cancel₀ hb2' this
      have hPprob : IsProbabilityMeasure M.P := hM.prob
      have hPMprob : IsProbabilityMeasure M.PM := L_PMprob
      have hind := L_indep
      have hle := L_cdf hPMprob hind
      have hA : Measurable M.AT := by
        have hC : Measurable (M.C p.T) :=
          ((hM.C_adapted p.T).mono (M.G.le p.T)).measurable
        have hBt : Measurable (M.Bt p.T) := by
          have h0 : Measurable[M.F p.T] (fun ω => (M.B p.T ω, M.Bt p.T ω)) := by
            rw [hM.filtF p.T]
            refine Measurable.of_comap_le (le_sup_of_le_left ?_)
            exact le_iSup₂_of_le p.T le_rfl le_rfl
          exact (measurable_snd.comp (h0.mono (M.F.le p.T) le_rfl))
        unfold Model.AT
        exact hC.add (hBt.const_mul _)
      -- integrability of the shortage under P
      have hintP : ∀ R : ℝ, Integrable (fun ω => max (R - M.AT ω) 0) M.P := by
        have hI : Integrable (fun ω => payoff p PNV RNV (M.AT ω)) M.P := by
          by_contra hni
          have := h2.2.2
          unfold nvValue at this
          rw [integral_undef hni] at this
          exact lt_irrefl _ this
        have hps : 0 < PNV - p.s := by linarith [h2.1, p.hsc]
        have h0 : Integrable (fun ω => max (RNV - M.AT ω) 0) M.P := by
          have : (fun ω => max (RNV - M.AT ω) 0) = fun ω =>
              ((PNV - p.c) * (RNV - p.b * PNV) - payoff p PNV RNV (M.AT ω)) / (PNV - p.s) := by
            funext ω; unfold payoff; field_simp; ring
          rw [this]
          exact ((integrable_const _).sub hI).div_const _
        intro R
        refine Integrable.mono' (h0.add (integrable_const |R - RNV|)) ?_ ?_
        · exact (((measurable_const.sub hA).max measurable_const)).aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun ω => ?_)
          simp only [Real.norm_eq_abs, Pi.add_apply]
          rw [abs_of_nonneg (le_max_right _ _)]
          have := le_abs_self (R - RNV)
          rcases le_total (R - M.AT ω) 0 with h | h
          · rw [max_eq_right h]; positivity
          · rw [max_eq_left h]
            linarith [le_max_left (RNV - M.AT ω) 0]
      obtain ⟨hintM, hφle, hψ⟩ := L_cmp M.P M.PM M.AT hA hle hintP
      set φP : ℝ → ℝ := fun R => ∫ ω, max (R - M.AT ω) 0 ∂M.P with hφP
      set φM : ℝ → ℝ := fun R => ∫ ω, max (R - M.AT ω) 0 ∂M.PM with hφM
      have hform : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q],
          (∀ R : ℝ, Integrable (fun ω => max (R - M.AT ω) 0) Q) → ∀ P R : ℝ,
          nvValue p Q M.AT P R = (P - p.c) * (R - p.b * P) - (P - p.s) *
            ∫ ω, max (R - M.AT ω) 0 ∂Q := by
        intro Q _ hQ P R
        unfold nvValue payoff
        rw [integral_sub (integrable_const _) ((hQ R).const_mul _), integral_const,
          integral_const_mul]
        simp
      have hGP := hform M.P hintP
      have hGM := hform M.PM hintM
      have hV0 : ∀ P R, M.V0 P R = nvValue p M.PM M.AT P R := fun _ _ => rfl
      refine ⟨?_, ?_⟩
      swap
      · intro P R hP
        rw [hV0, hGP, hGM]
        have := hφle R
        nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.mpr hP)]
      intro P' R' hNV'
      -- properties of φP
      have hφmono : ∀ Ra Rb, Ra ≤ Rb → φP Ra ≤ φP Rb := by
        intro Ra Rb h
        exact integral_mono (hintP Ra) (hintP Rb) (fun ω => max_le_max (by linarith) le_rfl)
      have hφlip : ∀ Ra Rb, Ra ≤ Rb → φP Rb - φP Ra ≤ Rb - Ra := by
        intro Ra Rb h
        have : φP Rb ≤ ∫ ω, (max (Ra - M.AT ω) 0 + (Rb - Ra)) ∂M.P :=
          integral_mono (hintP Rb) ((hintP Ra).add (integrable_const _)) (fun ω => by
            simp only
            rcases le_total (Rb - M.AT ω) 0 with h' | h'
            · rw [max_eq_right h']; linarith [le_max_right (Ra - M.AT ω) 0]
            · rw [max_eq_left h']; linarith [le_max_left (Ra - M.AT ω) 0])
        rw [integral_add (hintP Ra) (integrable_const _), integral_const] at this
        simp at this
        linarith
      -- cdf link
      have hcdf : ∀ x, cdf (M.P.map M.AT) x = (M.P {ω | M.AT ω ≤ x}).toReal := by
        intro x
        have : IsProbabilityMeasure (M.P.map M.AT) := Measure.isProbabilityMeasure_map hA.aemeasurable
        rw [cdf_eq_real, measureReal_def, Measure.map_apply hA measurableSet_Iic]
        rfl
      obtain ⟨f, r, r', hf, hr, hr', hpos, -, -⟩ := h1P
      have hFcont : Continuous (fun x : ℝ => (M.P {ω | M.AT ω ≤ x}).toReal) := by
        have : Continuous (fun x => cdf (M.P.map M.AT) x) :=
          continuous_iff_continuousAt.mpr (fun a => (hf a).continuousAt)
        simpa [hcdf] using this
      have hφder : ∀ R, HasDerivAt φP (cdf (M.P.map M.AT) R) R := by
        intro R
        rw [hcdf]
        exact L_deriv M.P M.AT hA hintP hFcont R
      have hF1 : ∀ a, cdf (M.P.map M.AT) a < 1 :=
        L_Flt1 _ f r r' (monotone_cdf _) (cdf_le_one _) hr hr' hpos
      obtain ⟨⟨hc1, hb1⟩, hmax1⟩ := hNV
      obtain ⟨⟨hc2, hb2⟩, hmax2⟩ := hNV'
      simp only at hc1 hb1 hc2 hb2
      have hmax1' : ∀ P R, p.c ≤ P → p.b * P ≤ R →
          (P - p.c) * (R - p.b * P) - (P - p.s) * φP R ≤
            (PNV - p.c) * (RNV - p.b * PNV) - (PNV - p.s) * φP RNV := by
        intro P R h1 h2'
        have := hmax1 P R ⟨h1, h2'⟩
        rw [hGP, hGP] at this
        exact this
      have hb := p.hb
      have hsc := p.hsc
      have hzc : p.c ≤ min PNV P' := le_min hc1 hc2
      have hzb : p.b * min PNV P' ≤ min RNV R' := by
        rcases le_total PNV P' with h | h
        · rw [min_eq_left h]
          exact le_min hb1 (le_trans (mul_le_mul_of_nonneg_left h hb.le) hb2)
        · rw [min_eq_right h]
          exact le_min (le_trans (mul_le_mul_of_nonneg_left h hb.le) hb1) hb2
      have hwc : p.c ≤ max PNV P' := le_trans hc1 (le_max_left _ _)
      have hwb : p.b * max PNV P' ≤ max RNV R' := by
        rcases le_total PNV P' with h | h
        · rw [max_eq_right h]; exact le_trans hb2 (le_max_right _ _)
        · rw [max_eq_left h]; exact le_trans hb1 (le_max_left _ _)
      have e1 := hmax1' _ _ hzc hzb
      have e2 := hmax2 _ _ ⟨hwc, hwb⟩
      rw [hGM, hGM] at e2
      -- supermodularity of G_P
      have hsup : ((PNV - p.c) * (RNV - p.b * PNV) - (PNV - p.s) * φP RNV) +
          ((P' - p.c) * (R' - p.b * P') - (P' - p.s) * φP R') ≤
          ((min PNV P' - p.c) * (min RNV R' - p.b * min PNV P') - (min PNV P' - p.s) * φP (min RNV R'))
          + ((max PNV P' - p.c) * (max RNV R' - p.b * max PNV P') -
            (max PNV P' - p.s) * φP (max RNV R')) := by
        rcases le_total PNV P' with h | h <;> rcases le_total RNV R' with h' | h'
        · rw [min_eq_left h, min_eq_left h', max_eq_right h, max_eq_right h']; try linarith
        · rw [min_eq_left h, min_eq_right h', max_eq_right h, max_eq_left h']
          have := hφlip R' RNV h'
          nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (show φP RNV - φP R' ≤ RNV - R' from this))]
        · rw [min_eq_right h, min_eq_left h', max_eq_left h, max_eq_right h']
          have := hφlip RNV R' h'
          nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (show φP R' - φP RNV ≤ R' - RNV from this))]
        · rw [min_eq_right h, min_eq_right h', max_eq_left h, max_eq_left h']; try linarith
      -- the difference term
      have hdiff : (max PNV P' - p.s) * (φP (max RNV R') - φM (max RNV R')) ≥
          (P' - p.s) * (φP R' - φM R') := by
        have h1 := hψ R' (max RNV R') (le_max_right _ _)
        have h2' := hφle (max RNV R')
        have h3' : P' ≤ max PNV P' := le_max_right _ _
        have h4' : 0 ≤ P' - p.s := by linarith
        simp only [hφP, hφM] at *
        nlinarith [mul_le_mul_of_nonneg_left h1 h4', mul_nonneg (sub_nonneg.mpr h3') (sub_nonneg.mpr h2')]
      have hzeq : (min PNV P' - p.c) * (min RNV R' - p.b * min PNV P') -
          (min PNV P' - p.s) * φP (min RNV R') =
          (PNV - p.c) * (RNV - p.b * PNV) - (PNV - p.s) * φP RNV := by
        simp only [hφP, hφM] at *
        linarith
      have hposv : 0 < (PNV - p.c) * (RNV - p.b * PNV) - (PNV - p.s) * φP RNV := by
        have := h2.2.2
        rw [hGP] at this
        exact this
      have hφnn : ∀ R, 0 ≤ φP R := fun R => integral_nonneg (fun ω => le_max_right _ _)
      obtain ⟨hPe, hRe⟩ := L_unique p.b p.c p.s hb hsc φP _ f r r' hφder hφnn hf hF1 hr hr' hpos
        PNV RNV (min PNV P') (min RNV R') hmax1' hposv hzc hzb (min_le_left _ _) (min_le_left _ _)
        hzeq
      exact ⟨hPe ▸ min_le_right _ _, hRe ▸ min_le_right _ _⟩

end HedgePSNV.Supplement

theorem solution : type_of% @HedgePSNV.Supplement.proposition_6_p2o_stage3 := @HedgePSNV.Supplement.proposition_6_p2o_stage3
