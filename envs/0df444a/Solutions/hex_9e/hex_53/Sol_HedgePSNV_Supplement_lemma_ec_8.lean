-- Prove2me | solution 1 for HedgePSNV.Supplement.lemma_ec_8
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:36:28.303415+00:00
-- url     : https://prove2.me/submissions/34fed46c-7aeb-4c39-b780-ee61f925017b

import Mathlib
import Definitions.hex_4c.hex_46.Def_HedgePSNV_Supplement_SectionMax
import Definitions.hex_62.hex_d8.Def_StochasticOrders_Usual_UsualOrder

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open HedgePSNV
open HedgePSNV.Supplement

open HedgePSNV

/-- Lemma EC.8, arXiv:2201.01026v4, p.ec51, in the setting of §EC.8.3.1 (p.ec50: the proof of
Theorem 3; Assumptions 1–5, `C_T ⪯ C^M_T`, and `m = E[H_T(P^NV, R^NV)] > 0`). With the
critical values of Definition EC.1 (p.ec50) —
(i) `P1` the smallest solution of `E^M[H_T(P1, R^NV(M)(P1))] = m` (and `R1 := R^NV(M)(P1)`),
(ii) `P2` the solution of `R^NV(M)(P2) = R^NV`, (iii) `P3` the smallest solution of
`V_0(P3, R^NV) = m` — all `P1`, `P2` and `P3` exist, hence by definition they are unique;
`P2 = (c − sP^M(A_T ≤ R^NV))/(1 − P^M(A_T ≤ R^NV)) = s + (c − s)/P^M(A_T ≥ R^NV)` (EC.8.4);
`P3 = P^NV(M)(R^NV) − √((P^NV(M)(R^NV) − P^NV)(P^NV(M)(R^NV) + P^NV − 2s))` (EC.8.5); and
`Pᵢ ≤ P^NV`, `i = 1, 2, 3` (EC.8.6).

Precisely: `P1` is the least element of the set of prices `P` at which some section maximizer
`R` of `V_0(P, ·)` has `V_0(P, R) = m`; the set of `P` at which `R^NV` is a section maximizer of
`V_0(P, ·)` is the singleton `{P2}` with `P2` given by (EC.8.4); `P3` is the least real root of
`V_0(·, R^NV) = m`, and (EC.8.5) holds for every section maximizer `P^NV(M)(R^NV)` of
`V_0(·, R^NV)`.

**Formalization Note** Section maximizers are taken over the sections of the decision domain
(`IsSecMaxP`, `IsSecMaxR`), the convention of the published Lemma EC.7. At a solution of (i)
the unconstrained maximizer `F_M^{-1}((P1 − c)/(P1 − s))` is at least `bP1` (otherwise
`V_0 < 0 < m`), so the two readings define the same `P1` and `P2`. `C_T ⪯ C^M_T` is
`UsualOrder P P^M C_T C_T`; Assumption 1 is imposed on the laws of `A_T` under `P` and `P^M`. -/
theorem solution (p : Params) {Ω : Type*} [MeasurableSpace Ω] (M : Model p Ω)
    (hM : M.Standing) (h4 : M.Assumption4) (h5 : M.Assumption5)
    (h1P : Assumption1 (M.P.map M.AT)) (h1M : Assumption1 (M.PM.map M.AT))
    (PNV RNV : ℝ) (hNV : IsNVMaximizer p M.P M.AT PNV RNV)
    (h2 : Assumption2 p M.P M.AT PNV RNV) (h3 : Assumption3 p M.P M.AT PNV RNV)
    (hneg : StochasticOrders.Usual.UsualOrder M.P M.PM (M.C p.T) (M.C p.T)) :
    (∃ P1 : ℝ, IsLeast {P : ℝ | ∃ R : ℝ, IsSecMaxR M P R ∧
        M.V0 P R = nvValue p M.P M.AT PNV RNV} P1 ∧ P1 ≤ PNV) ∧
    {P : ℝ | IsSecMaxR M P RNV} =
      {(p.c - p.s * (M.PM {ω | M.AT ω ≤ RNV}).toReal) / (1 - (M.PM {ω | M.AT ω ≤ RNV}).toReal)} ∧
    (p.c - p.s * (M.PM {ω | M.AT ω ≤ RNV}).toReal) / (1 - (M.PM {ω | M.AT ω ≤ RNV}).toReal) =
      p.s + (p.c - p.s) / (M.PM {ω | RNV ≤ M.AT ω}).toReal ∧
    (p.c - p.s * (M.PM {ω | M.AT ω ≤ RNV}).toReal) / (1 - (M.PM {ω | M.AT ω ≤ RNV}).toReal) ≤
      PNV ∧
    (∃ P3 : ℝ, IsLeast {P : ℝ | M.V0 P RNV = nvValue p M.P M.AT PNV RNV} P3 ∧ P3 ≤ PNV ∧
      ∀ Po : ℝ, IsSecMaxP M Po RNV →
        P3 = Po - Real.sqrt ((Po - PNV) * (Po + PNV - 2 * p.s))) := by
          haveI hPprob : IsProbabilityMeasure M.P := hM.prob
          -- measurability
          have hFle : ∀ t, M.F t ≤ ‹MeasurableSpace Ω› := fun t => M.F.le t
          have hGle : ∀ t, M.G t ≤ ‹MeasurableSpace Ω› := fun t => M.G.le t
          have hpairmeas : ∀ t, Measurable (fun ω => (M.B t ω, M.Bt t ω)) := by
            intro t
            have h := hM.filtF t
            have : MeasurableSpace.comap (fun ω => (M.B t ω, M.Bt t ω)) inferInstance ≤ M.F t := by
              rw [h]; exact le_sup_of_le_left (le_iSup₂_of_le t le_rfl le_rfl)
            exact Measurable.of_comap_le (this.trans (hFle t))
          have hBm : ∀ t, Measurable (M.B t) := fun t => measurable_fst.comp (hpairmeas t)
          have hBtm : ∀ t, Measurable (M.Bt t) := fun t => measurable_snd.comp (hpairmeas t)
          have hCG : Measurable[M.G p.T] (M.C p.T) := (hM.C_adapted p.T).measurable
          have hCm : Measurable (M.C p.T) := hCG.mono (hGle _) le_rfl
          have hATm : Measurable M.AT := by
            unfold Model.AT; exact hCm.add (measurable_const.mul (hBtm _))
          -- independence of G_T and Bt_T
          have hIndG : Indep (M.G p.T) (MeasurableSpace.comap (M.Bt p.T) inferInstance) M.P := by
            have hind := (IndepFun_iff_Indep _ _ _).1 hM.indep
            have hmBle : (MeasurableSpace.comap (fun ω t => M.B t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) ≤ ‹MeasurableSpace Ω› := Measurable.comap_le (measurable_pi_lambda _ hBm)
            have hmBtle : (MeasurableSpace.comap (fun ω t => M.Bt t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) ≤ ‹MeasurableSpace Ω› := Measurable.comap_le (measurable_pi_lambda _ hBtm)
            have hBtT : MeasurableSpace.comap (M.Bt p.T) inferInstance ≤ (MeasurableSpace.comap (fun ω t => M.Bt t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) := by
              have : M.Bt p.T = (fun f : ℝ≥0 → ℝ => f p.T) ∘ (fun ω t => M.Bt t ω) := rfl
              rw [this, ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono (measurable_pi_apply p.T).comap_le
            have hGT : M.G p.T ≤ (MeasurableSpace.comap (fun ω t => M.B t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet N ∧ M.P N = 0} := by
              rw [hM.filtG p.T]
              refine sup_le_sup_right (iSup₂_le fun s _ => ?_) _
              have : M.B s = (fun f : ℝ≥0 → ℝ => f s) ∘ (fun ω t => M.B t ω) := rfl
              rw [this, ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono (measurable_pi_apply s).comap_le
            have key : Indep ((MeasurableSpace.comap (fun ω t => M.B t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet N ∧ M.P N = 0}) (MeasurableSpace.comap (fun ω t => M.Bt t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) M.P := by
              let p1 : Set (Set Ω) := {S | MeasurableSet[(MeasurableSpace.comap (fun ω t => M.B t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))] S ∨ (MeasurableSet S ∧ M.P S = 0)}
              let p2 : Set (Set Ω) := {S | MeasurableSet[(MeasurableSpace.comap (fun ω t => M.Bt t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))] S}
              have hp1 : IsPiSystem p1 := by
                rintro S (hS | hS) T (hT | hT) _
                · exact Or.inl (hS.inter hT)
                · exact Or.inr ⟨(hmBle _ hS).inter hT.1, measure_mono_null Set.inter_subset_right hT.2⟩
                · exact Or.inr ⟨hS.1.inter (hmBle _ hT), measure_mono_null Set.inter_subset_left hS.2⟩
                · exact Or.inr ⟨hS.1.inter hT.1, measure_mono_null Set.inter_subset_left hS.2⟩
              have hp2 : IsPiSystem p2 := by
                intro S hS T hT _
                simp only [p2, Set.mem_ofPred_eq] at hS hT ⊢
                exact hS.inter hT
              refine IndepSets.indep (sup_le hmBle (MeasurableSpace.generateFrom_le fun s hs => hs.1)) hmBtle hp1 hp2 ?_ (@MeasurableSpace.generateFrom_measurableSet Ω (MeasurableSpace.comap (fun ω t => M.Bt t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))).symm ?_
              · apply le_antisymm
                · refine sup_le (fun s hs => MeasurableSpace.measurableSet_generateFrom (Or.inl hs)) ?_
                  exact MeasurableSpace.generateFrom_mono fun s hs => Or.inr hs
                · refine MeasurableSpace.generateFrom_le ?_
                  rintro s (hs | hs)
                  · exact le_sup_left (α := MeasurableSpace Ω) _ hs
                  · exact le_sup_right (α := MeasurableSpace Ω) _ (MeasurableSpace.measurableSet_generateFrom hs)
              · rw [IndepSets_iff]
                intro S T hS hT
                rcases hS with hS | hS
                · exact (Indep_iff _ _ _).1 hind S T hS hT
                · rw [hS.2, zero_mul]; exact measure_mono_null Set.inter_subset_left hS.2
            exact indep_of_indep_of_le_right (indep_of_indep_of_le_left key hGT) hBtT
          -- Z_T measurable wrt G_T
          have hcontη : ∀ ω, Continuous (fun t => M.η t ω) := by
            intro ω
            unfold Model.η
            exact (hM.μ_cont ω).div (hM.σ_cont ω) (fun t => (hM.σ_pos t ω).ne')
          have hintG : Measurable[M.G p.T] (fun ω => ∫ u in (0 : ℝ)..(p.T : ℝ), M.η u.toNNReal ω ^ 2) := by
            let f : ℝ → Ω → ℝ := fun u ω => M.η (min u.toNNReal p.T) ω ^ 2
            have hfc : ∀ ω, Continuous fun u => f u ω := by
              intro ω
              exact ((hcontη ω).comp (continuous_real_toNNReal.min continuous_const)).pow 2
            have hfm : ∀ u, Measurable[M.G p.T] (f u) := by
              intro u
              have h1 : Measurable[M.G (min u.toNNReal p.T)] (M.μ (min u.toNNReal p.T)) :=
                (hM.μ_adapted _).measurable
              have h2 : Measurable[M.G (min u.toNNReal p.T)] (M.σ (min u.toNNReal p.T)) :=
                (hM.σ_adapted _).measurable
              have h3 := (h1.div h2).pow_const 2
              exact h3.mono (M.G.mono (min_le_right _ _)) le_rfl
            have hjoint : @Measurable (ℝ × Ω) ℝ (@Prod.instMeasurableSpace ℝ Ω _ (M.G p.T)) _ (Function.uncurry f) :=
              @measurable_uncurry_of_continuous_of_measurable Ω ℝ ℝ _ _ _ _ _ _ _ _ _ (M.G p.T) f hfc hfm
            have hsm := @StronglyMeasurable.integral_prod_left ℝ Ω ℝ _ (M.G p.T) (volume.restrict (Set.Ioc 0 (p.T : ℝ))) _ _ _ f hjoint.stronglyMeasurable
            have heq : (fun ω => ∫ u in (0 : ℝ)..(p.T : ℝ), M.η u.toNNReal ω ^ 2) = fun ω => ∫ u, f u ω ∂(volume.restrict (Set.Ioc 0 (p.T : ℝ))) := by
              funext ω
              rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg p.T)]
              refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
              simp only [f]
              congr 2
              rw [min_eq_left]
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1.le]; exact hu.2
            rw [heq]; exact hsm.measurable
          have hZG : Measurable[M.G p.T] (M.Z p.T) := by
            unfold Model.Z
            exact (((hM.I_adapted p.T).measurable.neg).sub (hintG.const_mul _)).exp
          have hZm : Measurable (M.Z p.T) := hZG.mono (hGle _) le_rfl
          have hZpos : ∀ ω, 0 < M.Z p.T ω := fun ω => Real.exp_pos _
          -- E[Z_T] = 1
          have hI0 : M.I 0 =ᵐ[M.P] fun _ => 0 := by
            obtain ⟨a, -, -, -, hconv⟩ := hM.I_ito.2 0
            have h0 : (fun n => EthierKurtz.itoStepSum M.B 0 n (a n)) = fun _ _ => 0 := by
              funext n ω; unfold EthierKurtz.itoStepSum; simp
            rw [h0] at hconv
            have hz : TendstoInMeasure M.P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) Filter.atTop (fun _ => (0 : ℝ)) := by
              intro ε hε
              simp only [dist_self]
              have : {x : Ω | ε = 0} = ∅ := by
                ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hε.ne'
              simp [this]
            exact tendstoInMeasure_ae_unique hconv hz
          have hZ0 : M.Z 0 =ᵐ[M.P] fun _ => 1 := by
            filter_upwards [hI0] with ω hω
            unfold Model.Z; simp [hω]
          have hZint : Integrable (M.Z p.T) M.P := h5.1.2.1 p.T le_rfl
          have hEZ : ∫ ω, M.Z p.T ω ∂M.P = 1 := by
            have hm := h5.1.2.2 0 p.T (zero_le) le_rfl
            rw [← integral_condExp (hFle 0), integral_congr_ae hm, integral_congr_ae hZ0]
            simp
          have hPMdef : ∀ S, MeasurableSet S → M.PM S = ∫⁻ ω, ENNReal.ofReal (M.Z p.T ω) * S.indicator 1 ω ∂M.P := by
            intro S hS
            unfold Model.PM
            rw [withDensity_apply _ hS, ← lintegral_indicator hS]
            congr 1; funext ω
            by_cases h : ω ∈ S <;> simp [Set.indicator, h]
          haveI hPMprob : IsProbabilityMeasure M.PM := by
            constructor
            unfold Model.PM
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
              ← ofReal_integral_eq_lintegral_ofReal hZint (Filter.Eventually.of_forall fun ω => (hZpos ω).le), hEZ]
            simp
          -- usual order for C_T in ≤ form
          have hCle : ∀ y, M.PM {ω | M.C p.T ω ≤ y} ≤ M.P {ω | M.C p.T ω ≤ y} := by
            intro y
            have hs : {ω | M.C p.T ω ≤ y} = {ω | y < M.C p.T ω}ᶜ := by ext ω; simp
            have hm : MeasurableSet {ω | y < M.C p.T ω} := measurableSet_lt measurable_const hCm
            rw [hs, prob_compl_eq_one_sub hm, prob_compl_eq_one_sub hm]
            exact tsub_le_tsub_left (hneg y) 1
          -- Fubini formula
          have hWG : Measurable[M.G p.T] (fun ω => (M.Z p.T ω, M.C p.T ω)) := hZG.prodMk hCG
          have hWm : Measurable (fun ω => (M.Z p.T ω, M.C p.T ω)) := hZm.prodMk hCm
          have hWind : IndepFun (fun ω => (M.Z p.T ω, M.C p.T ω)) (M.Bt p.T) M.P := by
            rw [IndepFun_iff_Indep]
            exact indep_of_indep_of_le_left hIndG hWG.comap_le
          have hfub : ∀ (h : ℝ → ℝ≥0∞), Measurable h → ∀ x : ℝ,
              ∫⁻ ω, h (M.Z p.T ω) * (if M.AT ω ≤ x then 1 else 0) ∂M.P =
                ∫⁻ b, (∫⁻ ω, h (M.Z p.T ω) * (if M.C p.T ω + p.σt * b ≤ x then 1 else 0) ∂M.P)
                  ∂(M.P.map (M.Bt p.T)) := by
            intro h hh x
            let g : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q => h q.1.1 * (if q.1.2 + p.σt * q.2 ≤ x then 1 else 0)
            have hg : Measurable g := by
              refine (hh.comp (measurable_fst.comp measurable_fst)).mul ?_
              refine Measurable.ite ?_ measurable_const measurable_const
              exact measurableSet_le (((measurable_snd.comp measurable_fst)).add (measurable_const.mul measurable_snd)) measurable_const
            have hprod := (indepFun_iff_map_prod_eq_prod_map_map hWm.aemeasurable (hBtm p.T).aemeasurable).1 hWind
            have e1 : ∫⁻ ω, h (M.Z p.T ω) * (if M.AT ω ≤ x then 1 else 0) ∂M.P =
                ∫⁻ q, g q ∂(M.P.map (fun ω => ((M.Z p.T ω, M.C p.T ω), M.Bt p.T ω))) := by
              rw [lintegral_map hg (hWm.prodMk (hBtm p.T))]
              rfl
            rw [e1, hprod, lintegral_prod_symm' _ hg]
            congr 1; funext b
            exact lintegral_map (f := fun w => g (w, b)) (hg.comp (measurable_id.prodMk measurable_const)) hWm
          have hdom : ∀ x, M.PM {ω | M.AT ω ≤ x} ≤ M.P {ω | M.AT ω ≤ x} := by
            intro x
            have hmeasS : ∀ y : ℝ, MeasurableSet {ω | M.C p.T ω + p.σt * y ≤ x} :=
              fun y => measurableSet_le (hCm.add measurable_const) measurable_const
            have eP : ∀ S : Set Ω, MeasurableSet S → M.P S = ∫⁻ ω, (fun _ => (1 : ℝ≥0∞)) (M.Z p.T ω) * S.indicator 1 ω ∂M.P := by
              intro S hS; simp [lintegral_indicator hS]
            have hind : ∀ (S : Set Ω) (ω : Ω) [DecidablePred (· ∈ S)], S.indicator (1 : Ω → ℝ≥0∞) ω = if ω ∈ S then 1 else 0 := by
              intro S ω _; simp [Set.indicator]
            rw [hPMdef _ (measurableSet_le hATm measurable_const), eP _ (measurableSet_le hATm measurable_const)]
            simp only [hind, Set.mem_ofPred_eq]
            rw [hfub _ ENNReal.measurable_ofReal, hfub _ measurable_const]
            refine lintegral_mono fun b => ?_
            have := hPMdef _ (hmeasS b)
            have h2' := eP _ (hmeasS b)
            simp only [hind, Set.mem_ofPred_eq] at this h2'
            rw [← this, ← h2']
            have hs : {ω | M.C p.T ω + p.σt * b ≤ x} = {ω | M.C p.T ω ≤ x - p.σt * b} := by
              ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro <;> linarith
            rw [hs]; exact hCle _
          -- cdf facts from Assumption 1
          have hcdf : ∀ Q : Measure Ω, IsProbabilityMeasure Q → Assumption1 (Q.map M.AT) →
              (∀ y, Q {ω | M.AT ω = y} = 0) ∧ Continuous (fun x => (Q {ω | M.AT ω ≤ x}).toReal) := by
            intro Q hQ h1
            haveI : IsProbabilityMeasure (Q.map M.AT) := Measure.isProbabilityMeasure_map hATm.aemeasurable
            obtain ⟨f, r, r', hf, -⟩ := h1
            have hc : Continuous (fun x => cdf (Q.map M.AT) x) :=
              continuous_iff_continuousAt.2 fun a => (hf a).continuousAt
            have heq : (fun x => (Q {ω | M.AT ω ≤ x}).toReal) = fun x => cdf (Q.map M.AT) x := by
              funext x
              rw [cdf_eq_real, measureReal_def, Measure.map_apply hATm measurableSet_Iic]
              rfl
            refine ⟨fun y => ?_, heq ▸ hc⟩
            have hs : {ω | M.AT ω = y} = M.AT ⁻¹' {y} := rfl
            rw [hs, ← Measure.map_apply hATm (measurableSet_singleton y), ← measure_cdf (Q.map M.AT),
              StieltjesFunction.measure_singleton]
            have hl : Function.leftLim (cdf (Q.map M.AT)) y = cdf (Q.map M.AT) y :=
              ((cdf (Q.map M.AT)).mono.continuousWithinAt_Iio_iff_leftLim_eq).1 (hc.continuousAt.continuousWithinAt)
            rw [hl, sub_self, ENNReal.ofReal_zero]
          obtain ⟨hPat, hFPc⟩ := hcdf M.P hPprob h1P
          obtain ⟨hMat, hFMc⟩ := hcdf M.PM hPMprob h1M
          have hb := p.hb
          have hsc := p.hsc
          obtain ⟨hcP, hQpos, hmpos⟩ := h2
          have hmaxm : ∀ R, Measurable (fun ω => max (R - M.AT ω) 0) :=
            fun R => (measurable_const.sub hATm).max measurable_const
          have hnn : ∀ (Q : Measure Ω) R, 0 ≤ᵐ[Q] fun ω => max (R - M.AT ω) 0 :=
            fun Q R => Filter.Eventually.of_forall fun ω => le_max_right (R - M.AT ω) 0
          -- integrability under P
          have hintP : ∀ R, Integrable (fun ω => max (R - M.AT ω) 0) M.P := by
            have hpay : Integrable (fun ω => payoff p PNV RNV (M.AT ω)) M.P := by
              by_contra hcon
              unfold nvValue at hmpos
              rw [integral_undef hcon] at hmpos
              exact lt_irrefl _ hmpos
            have h0 : Integrable (fun ω => max (RNV - M.AT ω) 0) M.P := by
              have : (fun ω => max (RNV - M.AT ω) 0) =
                  fun ω => ((PNV - p.c) * (RNV - p.b * PNV) - payoff p PNV RNV (M.AT ω)) / (PNV - p.s) := by
                funext ω; unfold payoff
                field_simp [show PNV - p.s ≠ 0 by linarith]
                ring
              rw [this]
              exact ((integrable_const _).sub hpay).div_const _
            intro R
            refine Integrable.mono' (g := fun ω => max (RNV - M.AT ω) 0 + |R - RNV|) (h0.add (integrable_const |R - RNV|)) (hmaxm R).aestronglyMeasurable ?_
            refine Filter.Eventually.of_forall fun ω => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (R - M.AT ω) 0)]
            refine max_le ?_ ?_
            · have := le_max_left (RNV - M.AT ω) 0
              have := le_abs_self (R - RNV)
              linarith
            · have := le_max_right (RNV - M.AT ω) 0
              have := abs_nonneg (R - RNV)
              linarith
          -- comparison of strict-lower probabilities
          have hlt : ∀ y, M.PM {ω | M.AT ω < y} ≤ M.P {ω | M.AT ω < y} := by
            intro y
            have h1 : M.PM {ω | M.AT ω < y} ≤ M.PM {ω | M.AT ω ≤ y} :=
              measure_mono fun ω (h : M.AT ω < y) => (le_of_lt h : M.AT ω ≤ y)
            have h3 : M.P {ω | M.AT ω ≤ y} ≤ M.P {ω | M.AT ω < y} := by
              have : {ω | M.AT ω ≤ y} ⊆ {ω | M.AT ω < y} ∪ {ω | M.AT ω = y} := by
                intro ω (h : M.AT ω ≤ y)
                rcases lt_or_eq_of_le h with h | h
                · exact Or.inl h
                · exact Or.inr h
              calc M.P {ω | M.AT ω ≤ y} ≤ M.P ({ω | M.AT ω < y} ∪ {ω | M.AT ω = y}) := measure_mono this
                _ ≤ M.P {ω | M.AT ω < y} + M.P {ω | M.AT ω = y} := measure_union_le _ _
                _ = M.P {ω | M.AT ω < y} := by rw [hPat y, add_zero]
            exact h1.trans ((hdom y).trans h3)
          have hlc : ∀ R, ∫⁻ ω, ENNReal.ofReal (max (R - M.AT ω) 0) ∂M.PM ≤
              ∫⁻ ω, ENNReal.ofReal (max (R - M.AT ω) 0) ∂M.P := by
            intro R
            rw [lintegral_eq_lintegral_meas_lt M.PM (hnn _ R)
                (hmaxm R).aemeasurable,
              lintegral_eq_lintegral_meas_lt M.P (hnn _ R)
                (hmaxm R).aemeasurable]
            refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
            have hs : {ω | t < max (R - M.AT ω) 0} = {ω | M.AT ω < R - t} := by
              ext ω; simp only [Set.mem_ofPred_eq, lt_max_iff]
              constructor
              · rintro (h | h)
                · linarith
                · linarith
              · intro h; left; linarith
            rw [hs]; exact hlt _
          have hintM : ∀ R, Integrable (fun ω => max (R - M.AT ω) 0) M.PM := by
            intro R
            rw [← lintegral_ofReal_ne_top_iff_integrable (hmaxm R).aestronglyMeasurable
              (hnn _ R)]
            exact ne_top_of_le_ne_top ((lintegral_ofReal_ne_top_iff_integrable (hmaxm R).aestronglyMeasurable
              (hnn _ R)).2 (hintP R)) (hlc R)
          have hGle : ∀ R, ∫ ω, max (R - M.AT ω) 0 ∂M.PM ≤ ∫ ω, max (R - M.AT ω) 0 ∂M.P := by
            intro R
            rw [integral_eq_lintegral_of_nonneg_ae (hnn _ R)
                (hmaxm R).aestronglyMeasurable,
              integral_eq_lintegral_of_nonneg_ae (hnn _ R)
                (hmaxm R).aestronglyMeasurable]
            exact ENNReal.toReal_mono ((lintegral_ofReal_ne_top_iff_integrable (hmaxm R).aestronglyMeasurable
              (hnn _ R)).2 (hintP R)) (hlc R)
          -- closed forms
          have hform : ∀ Q : Measure Ω, IsProbabilityMeasure Q → (∀ R, Integrable (fun ω => max (R - M.AT ω) 0) Q) →
              ∀ P R, nvValue p Q M.AT P R = (P - p.c) * (R - p.b * P) - (P - p.s) * ∫ ω, max (R - M.AT ω) 0 ∂Q := by
            intro Q hQ hint P R
            unfold nvValue payoff
            rw [integral_sub (integrable_const _) ((hint R).const_mul _), integral_const, integral_const_mul]
            simp
          -- subgradient inequality
          have hsub : ∀ Q : Measure Ω, IsProbabilityMeasure Q → (∀ R, Integrable (fun ω => max (R - M.AT ω) 0) Q) →
              ∀ R R', ∫ ω, max (R - M.AT ω) 0 ∂Q + (R' - R) * (Q {ω | M.AT ω ≤ R}).toReal ≤
                ∫ ω, max (R' - M.AT ω) 0 ∂Q := by
            intro Q hQ hint R R'
            have hS : MeasurableSet {ω | M.AT ω ≤ R} := measurableSet_le hATm measurable_const
            have e : (R' - R) * (Q {ω | M.AT ω ≤ R}).toReal =
                ∫ ω, (R' - R) * Set.indicator {ω | M.AT ω ≤ R} (1 : Ω → ℝ) ω ∂Q := by
              rw [integral_const_mul, integral_indicator_one hS, measureReal_def]
            rw [e, ← sub_nonneg, ← integral_add (hint R), ← integral_sub (hint R')]
            · refine integral_nonneg fun ω => ?_
              by_cases h : M.AT ω ≤ R
              · simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true, Pi.one_apply, Pi.zero_apply, mul_one]
                have := le_max_left (R' - M.AT ω) 0
                rw [max_eq_left (by linarith : (0:ℝ) ≤ R - M.AT ω)]
                linarith
              · simp only [Set.indicator, Set.mem_ofPred_eq, h, if_false, Pi.zero_apply, mul_zero, add_zero]
                rw [max_eq_right (by linarith : R - M.AT ω ≤ 0)]
                simp
            · exact (hint R).add ((integrable_const _).indicator hS |>.const_mul _)
            · exact ((integrable_const _).indicator hS).const_mul _
          obtain ⟨GM, hGMdef⟩ : ∃ G : ℝ → ℝ, G = fun R => ∫ ω, max (R - M.AT ω) 0 ∂M.PM := ⟨_, rfl⟩
          obtain ⟨GP, hGPdef⟩ : ∃ G : ℝ → ℝ, G = fun R => ∫ ω, max (R - M.AT ω) 0 ∂M.P := ⟨_, rfl⟩
          obtain ⟨FM, hFMdef⟩ : ∃ F : ℝ → ℝ, F = fun x => (M.PM {ω | M.AT ω ≤ x}).toReal := ⟨_, rfl⟩
          obtain ⟨FP, hFPdef⟩ : ∃ F : ℝ → ℝ, F = fun x => (M.P {ω | M.AT ω ≤ x}).toReal := ⟨_, rfl⟩
          have hV0 : ∀ P R, M.V0 P R = (P - p.c) * (R - p.b * P) - (P - p.s) * GM R := by
            intro P R; rw [hGMdef]; exact hform M.PM hPMprob hintM P R
          have hnvP : ∀ P R, nvValue p M.P M.AT P R = (P - p.c) * (R - p.b * P) - (P - p.s) * GP R := by
            intro P R; rw [hGPdef]; exact hform M.P hPprob hintP P R
          have hGMGP : ∀ R, GM R ≤ GP R := by intro R; rw [hGMdef, hGPdef]; exact hGle R
          have hsubM : ∀ R R', GM R + (R' - R) * FM R ≤ GM R' := by
            intro R R'; rw [hGMdef, hFMdef]; exact hsub M.PM hPMprob hintM R R'
          have hsubP : ∀ R R', GP R + (R' - R) * FP R ≤ GP R' := by
            intro R R'; rw [hGPdef, hFPdef]; exact hsub M.P hPprob hintP R R'
          have hFMcont : Continuous FM := by rw [hFMdef]; exact hFMc
          have hFMnn : ∀ x, 0 ≤ FM x := fun x => by rw [hFMdef]; exact ENNReal.toReal_nonneg
          have hFMle1 : ∀ x, FM x ≤ 1 := fun x => by
            rw [hFMdef]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
          have hFMFP : ∀ x, FM x ≤ FP x := fun x => by
            rw [hFMdef, hFPdef]; exact ENNReal.toReal_mono (measure_ne_top _ _) (hdom x)
          have hFMmono : Monotone FM := fun x y hxy => by
            rw [hFMdef]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω (h : M.AT ω ≤ x) => (h.trans hxy : M.AT ω ≤ y))
          have hFMtop : Filter.Tendsto FM Filter.atTop (nhds 1) := by
            haveI : IsProbabilityMeasure (M.PM.map M.AT) := Measure.isProbabilityMeasure_map hATm.aemeasurable
            have heq : FM = fun x => cdf (M.PM.map M.AT) x := by
              rw [hFMdef]; funext x
              rw [cdf_eq_real, measureReal_def, Measure.map_apply hATm measurableSet_Iic]
              rfl
            rw [heq]; exact tendsto_cdf_atTop _
          have hGMnn : ∀ R, 0 ≤ GM R := fun R => by
            rw [hGMdef]; exact integral_nonneg fun ω => le_max_right _ _
          have hdomi : ∀ P R, (P, R) ∈ decisionDomain p ↔ p.c ≤ P ∧ p.b * P ≤ R := fun _ _ => Iff.rfl
          -- limits
          have hlimL : ∀ (φ : ℝ → ℝ), Continuous φ → ∀ x0 δ k, 0 < δ →
              (∀ h, 0 < h → h < δ → φ (x0 - h) ≤ k) → φ x0 ≤ k := by
            intro φ hφ x0 δ k hδ hh
            have ht : Filter.Tendsto (fun h => φ (x0 - h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ x0)) := by
              have h0 : Filter.Tendsto (fun h => φ (x0 - h)) (nhds 0) (nhds (φ (x0 - 0))) :=
                (hφ.comp (continuous_const.sub continuous_id)).tendsto 0
              rw [show x0 - 0 = x0 by ring] at h0
              exact h0.mono_left nhdsWithin_le_nhds
            refine le_of_tendsto ht ?_
            filter_upwards [Ioo_mem_nhdsGT hδ] with h hh' using hh h hh'.1 hh'.2
          have hlimR : ∀ (φ : ℝ → ℝ), Continuous φ → ∀ x0 k,
              (∀ h, 0 < h → h < 1 → k ≤ φ (x0 + h)) → k ≤ φ x0 := by
            intro φ hφ x0 k hh
            have ht : Filter.Tendsto (fun h => φ (x0 + h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ x0)) := by
              have h0 : Filter.Tendsto (fun h => φ (x0 + h)) (nhds 0) (nhds (φ (x0 + 0))) :=
                (hφ.comp (continuous_const.add continuous_id)).tendsto 0
              rw [show x0 + 0 = x0 by ring] at h0
              exact h0.mono_left nhdsWithin_le_nhds
            refine ge_of_tendsto ht ?_
            filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh' using hh h hh'.1 hh'.2
          set m := nvValue p M.P M.AT PNV RNV with hm_def
          have hm : m = (PNV - p.c) * (RNV - p.b * PNV) - (PNV - p.s) * GP RNV := hnvP PNV RNV
          -- FOC in P under P
          have hF1 : 2 * p.b * PNV = RNV + p.b * p.c - GP RNV := by
            set δ := RNV + p.b * p.c - GP RNV - 2 * p.b * PNV with hδ
            have key : ∀ t, nvValue p M.P M.AT (PNV + t) RNV - m = t * (δ - p.b * t) := by
              intro t; rw [hm, hnvP]; rw [hδ]; ring
            rcases lt_trichotomy δ 0 with hneg' | hzero | hpos
            · exfalso
              set t := min (-δ / (2 * p.b)) ((PNV - p.c) / 2) with ht
              have ht0 : 0 < t := lt_min (div_pos (by linarith) (by linarith)) (by linarith)
              have ht1 : t ≤ -δ / (2 * p.b) := min_le_left _ _
              have ht2 : t ≤ (PNV - p.c) / 2 := min_le_right _ _
              have hbt : p.b * t ≤ -δ / 2 := by
                rw [le_div_iff₀ (by linarith : (0:ℝ) < 2 * p.b)] at ht1; nlinarith
              have h := hNV.2 (PNV + -t) RNV ((hdomi _ _).2 ⟨by linarith, by nlinarith [hNV.1.2]⟩)
              have := key (-t)
              nlinarith
            · linarith
            · exfalso
              set t := min (δ / (2 * p.b)) ((RNV - p.b * PNV) / (2 * p.b)) with ht
              have ht0 : 0 < t := lt_min (div_pos hpos (by linarith)) (div_pos hQpos (by linarith))
              have ht1 : t ≤ δ / (2 * p.b) := min_le_left _ _
              have ht2 : t ≤ (RNV - p.b * PNV) / (2 * p.b) := min_le_right _ _
              rw [le_div_iff₀ (by linarith : (0:ℝ) < 2 * p.b)] at ht1 ht2
              have h := hNV.2 (PNV + t) RNV ((hdomi _ _).2 ⟨by linarith, by nlinarith⟩)
              have := key t
              nlinarith
          -- FOC in R (left) under P, transferred to FM
          set F := FM RNV with hF_def
          have hF2 : (PNV - p.s) * F ≤ PNV - p.c := by
            refine hlimL (fun x => (PNV - p.s) * FM x) (continuous_const.mul hFMcont) RNV (RNV - p.b * PNV) _ hQpos ?_
            intro h hh0 hh1
            have h1 := hNV.2 PNV (RNV - h) ((hdomi _ _).2 ⟨hNV.1.1, by linarith⟩)
            rw [hnvP, hnvP] at h1
            have h2 := hsubP (RNV - h) RNV
            have h3 := hFMFP (RNV - h)
            show (PNV - p.s) * FM (RNV - h) ≤ PNV - p.c
            have h4 : (PNV - p.s) * FP (RNV - h) ≤ PNV - p.c := by nlinarith
            nlinarith
          have hF1lt : F < 1 := by
            by_contra hc; push Not at hc; nlinarith
          have hF0 : 0 ≤ F := hFMnn _
          set P2 := (p.c - p.s * (M.PM {ω | M.AT ω ≤ RNV}).toReal) / (1 - (M.PM {ω | M.AT ω ≤ RNV}).toReal) with hP2_def
          have hP2F : P2 = (p.c - p.s * F) / (1 - F) := by rw [hP2_def, hF_def, hFMdef]
          have hP2eq : P2 * (1 - F) = p.c - p.s * F := by
            rw [hP2F]; field_simp [show (1 - F) ≠ 0 by linarith]
          have hP2le : P2 ≤ PNV := by
            by_contra hc; push Not at hc; nlinarith
          have hP2c : p.c ≤ P2 := by
            by_contra hc; push Not at hc; nlinarith
          have hPNVs : 0 < PNV - p.s := by linarith
          -- item 3
          have hitem3 : P2 = p.s + (p.c - p.s) / (M.PM {ω | RNV ≤ M.AT ω}).toReal := by
            have hge : (M.PM {ω | RNV ≤ M.AT ω}).toReal = 1 - F := by
              have e1 : M.PM {ω | RNV ≤ M.AT ω} = M.PM {ω | RNV < M.AT ω} := by
                apply le_antisymm
                · have : {ω | RNV ≤ M.AT ω} ⊆ {ω | RNV < M.AT ω} ∪ {ω | M.AT ω = RNV} := by
                    intro ω (h : RNV ≤ M.AT ω)
                    rcases lt_or_eq_of_le h with h | h
                    · exact Or.inl h
                    · exact Or.inr h.symm
                  calc M.PM {ω | RNV ≤ M.AT ω} ≤ M.PM ({ω | RNV < M.AT ω} ∪ {ω | M.AT ω = RNV}) := measure_mono this
                    _ ≤ M.PM {ω | RNV < M.AT ω} + M.PM {ω | M.AT ω = RNV} := measure_union_le _ _
                    _ = M.PM {ω | RNV < M.AT ω} := by rw [hMat RNV, add_zero]
                · exact measure_mono fun ω (h : RNV < M.AT ω) => (le_of_lt h : RNV ≤ M.AT ω)
              have e2 : {ω | RNV < M.AT ω} = {ω | M.AT ω ≤ RNV}ᶜ := by ext ω; simp
              rw [e1, e2, prob_compl_eq_one_sub (measurableSet_le hATm measurable_const),
                ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, hF_def, hFMdef]
              simp
            rw [hge, hP2F]
            field_simp [show (1 - F) ≠ 0 by linarith]
            ring
          -- item 2
          have hsecP2 : IsSecMaxR M P2 RNV := by
            refine ⟨(hdomi _ _).2 ⟨hP2c, (mul_le_mul_of_nonneg_left hP2le hb.le).trans (by linarith [hQpos])⟩, fun R' _ => ?_⟩
            rw [hV0, hV0]
            have e : (P2 - p.c) - (P2 - p.s) * F = 0 := by linear_combination hP2eq
            have h1 := hsubM RNV R'
            have h2 : (P2 - p.s) * (GM RNV + (R' - RNV) * F) ≤ (P2 - p.s) * GM R' :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
            have e2 : (R' - RNV) * ((P2 - p.c) - (P2 - p.s) * F) = 0 := by rw [e, mul_zero]
            linarith only [h2, e2]
          have hitem2 : {P : ℝ | IsSecMaxR M P RNV} = {P2} := by
            ext P
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · intro hP
              obtain ⟨⟨hPc, hPb⟩, hmax⟩ := hP
              have hR : P - p.c ≤ (P - p.s) * F := by
                refine hlimR (fun x => (P - p.s) * FM x) (continuous_const.mul hFMcont) RNV _ ?_
                intro h hh0 _
                have h1 := hmax (RNV + h) ((hdomi _ _).2 ⟨hPc, by linarith⟩)
                rw [hV0, hV0] at h1
                have h2 := hsubM (RNV + h) RNV
                have h3 : (P - p.s) * (GM (RNV + h) + (RNV - (RNV + h)) * FM (RNV + h)) ≤ (P - p.s) * GM RNV :=
                  mul_le_mul_of_nonneg_left h2 (by linarith)
                show P - p.c ≤ (P - p.s) * FM (RNV + h)
                have k : h * ((P - p.c) - (P - p.s) * FM (RNV + h)) ≤ 0 := by linarith only [h1, h3]
                by_contra hc; push Not at hc
                linarith [mul_pos hh0 (by linarith : (0:ℝ) < (P - p.c) - (P - p.s) * FM (RNV + h))]
              have hPle : P ≤ P2 := by
                by_contra hc; push Not at hc
                have := mul_pos (sub_pos.2 hc) (by linarith : (0:ℝ) < 1 - F)
                linarith only [this, hR, hP2eq]
              rcases lt_or_eq_of_le hPb with hlt' | heq
              · have hL : (P - p.s) * F ≤ P - p.c := by
                  refine hlimL (fun x => (P - p.s) * FM x) (continuous_const.mul hFMcont) RNV (RNV - p.b * P) _ (by linarith) ?_
                  intro h hh0 hh1
                  have h1 := hmax (RNV - h) ((hdomi _ _).2 ⟨hPc, by linarith⟩)
                  rw [hV0, hV0] at h1
                  have h2 := hsubM (RNV - h) RNV
                  have h3 : (P - p.s) * (GM (RNV - h) + (RNV - (RNV - h)) * FM (RNV - h)) ≤ (P - p.s) * GM RNV :=
                    mul_le_mul_of_nonneg_left h2 (by linarith)
                  show (P - p.s) * FM (RNV - h) ≤ P - p.c
                  have k : h * ((P - p.s) * FM (RNV - h) - (P - p.c)) ≤ 0 := by linarith only [h1, h3]
                  by_contra hc; push Not at hc
                  linarith [mul_pos hh0 (by linarith : (0:ℝ) < (P - p.s) * FM (RNV - h) - (P - p.c))]
                have : P2 ≤ P := by
                  by_contra hc; push Not at hc
                  have := mul_pos (sub_pos.2 hc) (by linarith : (0:ℝ) < 1 - F)
                  linarith only [this, hL, hP2eq]
                linarith
              · exfalso
                have h1 : p.b * P2 ≤ p.b * PNV := mul_le_mul_of_nonneg_left hP2le hb.le
                have h2 : p.b * P ≤ p.b * P2 := mul_le_mul_of_nonneg_left hPle hb.le
                linarith
            · rintro rfl; exact hsecP2
          -- item 5
          set g := GM RNV with hg_def
          set Ps := (RNV + p.b * p.c - g) / (2 * p.b) with hPs_def
          have hPs : 2 * p.b * Ps = RNV + p.b * p.c - g := by
            rw [hPs_def]; field_simp
          have hPsge : PNV ≤ Ps := by
            by_contra hc; push Not at hc
            have := mul_pos hb (sub_pos.2 hc)
            linarith only [this, hPs, hF1, hGMGP RNV, hg_def]
          set D := (Ps - PNV) * (Ps + PNV - 2 * p.s) with hD_def
          have hD : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
          have hkey : ∀ P, M.V0 P RNV - m = p.b * (D - (P - Ps) ^ 2) := by
            intro P
            rw [hV0, hm, hD_def]
            have hgP : GP RNV = RNV + p.b * p.c - 2 * p.b * PNV := by linarith
            have hgg : GM RNV = RNV + p.b * p.c - 2 * p.b * Ps := by rw [← hg_def]; linarith
            rw [hgP, hgg]
            ring
          have hitem5 : ∃ P3 : ℝ, IsLeast {P : ℝ | M.V0 P RNV = m} P3 ∧ P3 ≤ PNV ∧
              ∀ Po : ℝ, IsSecMaxP M Po RNV →
                P3 = Po - Real.sqrt ((Po - PNV) * (Po + PNV - 2 * p.s)) := by
            refine ⟨Ps - Real.sqrt D, ⟨?_, ?_⟩, ?_, ?_⟩
            · show M.V0 (Ps - Real.sqrt D) RNV = m
              have := hkey (Ps - Real.sqrt D)
              have hs := Real.sq_sqrt hD
              have h' : (Ps - Real.sqrt D - Ps) ^ 2 = D := by
                rw [show Ps - Real.sqrt D - Ps = -Real.sqrt D by ring, neg_sq, hs]
              rw [h', sub_self, mul_zero] at this
              linarith
            · intro P (hP : M.V0 P RNV = m)
              have h1 := hkey P
              have h2 : (P - Ps) ^ 2 = D := by
                have : p.b * (D - (P - Ps) ^ 2) = 0 := by linarith
                rcases mul_eq_zero.1 this with h | h
                · linarith
                · linarith
              have h3 : Real.sqrt D = |P - Ps| := by rw [← h2, Real.sqrt_sq_eq_abs]
              have h4 := neg_abs_le (P - Ps)
              linarith
            · have : Ps - PNV ≤ Real.sqrt D := by
                apply Real.le_sqrt_of_sq_le
                rw [hD_def]
                have := mul_nonneg (sub_nonneg.2 hPsge) (by linarith : (0:ℝ) ≤ 2 * PNV - 2 * p.s)
                linarith only [this]
              linarith
            · intro Po hPo
              have hPsin : (Ps, RNV) ∈ decisionDomain p := by
                refine (hdomi _ _).2 ⟨by linarith, ?_⟩
                have := hGMnn RNV
                have := mul_le_mul_of_nonneg_left hcP.le hb.le
                linarith only [this, hPs, hGMnn RNV, hQpos, hg_def]
              have h1 := hPo.2 Ps hPsin
              have e1 := hkey Ps
              have e2 := hkey Po
              have hb' : 0 < p.b := hb
              have k : p.b * (Po - Ps) ^ 2 ≤ 0 := by linarith only [h1, e1, e2]
              have hsq : (Po - Ps) ^ 2 = 0 := le_antisymm (by
                by_contra hc; push Not at hc; linarith [mul_pos hb hc]) (sq_nonneg _)
              have : Po = Ps := by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq]
              rw [this]
          -- item 1
          obtain ⟨K0, hK0⟩ : ∃ K0, ∀ x ≥ K0, (PNV - p.c) / (PNV - p.s) < FM x := by
            have hα : (PNV - p.c) / (PNV - p.s) < 1 := by rw [div_lt_one hPNVs]; linarith
            exact Filter.eventually_atTop.1 (hFMtop.eventually (lt_mem_nhds hα))
          set Kb := max K0 (max RNV (p.b * p.c)) with hKb
          set K := Kb - p.b * p.c with hK
          have hK0le : 0 ≤ K := by
            have := le_max_right RNV (p.b * p.c); have := le_max_right K0 (max RNV (p.b * p.c)); linarith
          let W : ℝ → ℝ → ℝ := fun P Q => (P - p.c) * Q - (P - p.s) * GM (p.b * P + Q)
          have hWV : ∀ P R, M.V0 P R = W P (R - p.b * P) := by
            intro P R; rw [hV0]; simp only [W]; rw [show p.b * P + (R - p.b * P) = R by ring]
          have hGMlip : ∀ x y, |GM x - GM y| ≤ |x - y| := by
            intro x y
            have h1 := hsubM y x
            have h2 := hsubM x y
            have k1 : |(x - y) * FM y| ≤ |x - y| := by
              rw [abs_mul, abs_of_nonneg (hFMnn y)]; exact mul_le_of_le_one_right (abs_nonneg _) (hFMle1 y)
            have k2 : |(x - y) * FM x| ≤ |x - y| := by
              rw [abs_mul, abs_of_nonneg (hFMnn x)]; exact mul_le_of_le_one_right (abs_nonneg _) (hFMle1 x)
            rw [abs_le]; constructor
            · linarith [neg_abs_le ((x - y) * FM y)]
            · linarith [le_abs_self ((x - y) * FM x)]
          have hGMc : Continuous GM :=
            (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
              simpa [Real.dist_eq] using hGMlip x y).continuous
          have hWc : Continuous (Function.uncurry W) := by
            show Continuous fun q : ℝ × ℝ => (q.1 - p.c) * q.2 - (q.1 - p.s) * GM (p.b * q.1 + q.2)
            exact ((continuous_fst.sub continuous_const).mul continuous_snd).sub
              ((continuous_fst.sub continuous_const).mul
                (hGMc.comp ((continuous_const.mul continuous_fst).add continuous_snd)))
          let φ : ℝ → ℝ := fun P => sSup ((W P) '' Set.Icc 0 K)
          have hφc : Continuous φ := isCompact_Icc.continuous_sSup hWc
          have hWPc : ∀ P, Continuous (W P) := fun P =>
            hWc.comp (Continuous.prodMk continuous_const continuous_id)
          have hbdd : ∀ P, BddAbove ((W P) '' Set.Icc 0 K) := fun P =>
            (isCompact_Icc.image (hWPc P)).bddAbove
          have hφge : ∀ P Q, Q ∈ Set.Icc 0 K → W P Q ≤ φ P := fun P Q hQ =>
            le_csSup (hbdd P) (Set.mem_image_of_mem _ hQ)
          have hφatt : ∀ P, ∃ Q ∈ Set.Icc 0 K, W P Q = φ P := fun P =>
            (isCompact_Icc.image (hWPc P)).sSup_mem ((Set.nonempty_Icc.2 hK0le).image _)
          have htail : ∀ P, p.c ≤ P → P ≤ PNV → ∀ Q, K ≤ Q → W P Q ≤ W P K := by
            intro P hPc hPle Q hQ
            have hx : K0 ≤ p.b * P + K := by
              have := mul_le_mul_of_nonneg_left hPc hb.le
              have := le_max_left K0 (max RNV (p.b * p.c)); linarith
            have hFx := (div_lt_iff₀ hPNVs).1 (hK0 _ hx)
            have hF1' := hFMle1 (p.b * P + K)
            have hPF : P - p.c ≤ (P - p.s) * FM (p.b * P + K) := by
              have := mul_nonneg (sub_nonneg.2 hPle) (sub_nonneg.2 hF1')
              linarith only [this, hFx]
            have hs := hsubM (p.b * P + K) (p.b * P + Q)
            have h3 := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ P - p.s)
            have h4 := mul_le_mul_of_nonneg_left hPF (sub_nonneg.2 hQ)
            simp only [W]; linarith only [h3, h4]
          have hall : ∀ P, p.c ≤ P → P ≤ PNV → ∀ Q, 0 ≤ Q → W P Q ≤ φ P := by
            intro P hPc hPle Q hQ
            by_cases hQK : Q ≤ K
            · exact hφge P Q ⟨hQ, hQK⟩
            · exact (htail P hPc hPle Q (le_of_not_ge hQK)).trans (hφge P K ⟨hK0le, le_rfl⟩)
          have hfwd : ∀ P R, p.c ≤ P → P ≤ PNV → IsSecMaxR M P R → M.V0 P R = m → φ P = m := by
            intro P R hPc hPle hR hV
            obtain ⟨Q, hQ, hQe⟩ := hφatt P
            apply le_antisymm
            · rw [← hQe, ← hV]
              have := hR.2 (p.b * P + Q) ((hdomi _ _).2 ⟨hPc, by linarith [hQ.1]⟩)
              rw [hWV P (p.b * P + Q), show p.b * P + Q - p.b * P = Q by ring] at this
              exact this
            · rw [← hV, hWV]
              exact hall P hPc hPle _ (by linarith [((hdomi _ _).1 hR.1).2])
          have hbwd : ∀ P, p.c ≤ P → P ≤ PNV → φ P = m → ∃ R, IsSecMaxR M P R ∧ M.V0 P R = m := by
            intro P hPc hPle hφ
            obtain ⟨Q, hQ, hQe⟩ := hφatt P
            refine ⟨p.b * P + Q, ⟨(hdomi _ _).2 ⟨hPc, by linarith [hQ.1]⟩, fun R' hR' => ?_⟩, ?_⟩
            · rw [hWV P R', hWV P (p.b * P + Q), show p.b * P + Q - p.b * P = Q by ring, hQe]
              exact hall P hPc hPle _ (by linarith [((hdomi _ _).1 hR').2])
            · rw [hWV, show p.b * P + Q - p.b * P = Q by ring, hQe, hφ]
          have hφc0 : φ p.c ≤ 0 := by
            obtain ⟨Q, hQ, hQe⟩ := hφatt p.c
            rw [← hQe]; simp only [W]
            have := mul_nonneg (by linarith : 0 ≤ p.c - p.s) (hGMnn (p.b * p.c + Q))
            linarith
          have hφPNV : m ≤ φ PNV := by
            have h1 := hall PNV hcP.le le_rfl (RNV - p.b * PNV) hQpos.le
            rw [← hWV] at h1
            have : m ≤ M.V0 PNV RNV := by
              rw [hm, hV0]; have := mul_le_mul_of_nonneg_left (hGMGP RNV) hPNVs.le; linarith
            linarith
          have hmin : m ∈ φ '' Set.Icc p.c PNV :=
            intermediate_value_Icc hcP.le hφc.continuousOn ⟨by linarith, hφPNV⟩
          have hTc : IsCompact (Set.Icc p.c PNV ∩ φ ⁻¹' {m}) :=
            isCompact_Icc.inter_right (isClosed_singleton.preimage hφc)
          have hTne : (Set.Icc p.c PNV ∩ φ ⁻¹' {m}).Nonempty := by
            obtain ⟨P, hP, hPe⟩ := hmin; exact ⟨P, hP, hPe⟩
          have hP1T := hTc.sInf_mem hTne
          have hitem1 : ∃ P1 : ℝ, IsLeast {P : ℝ | ∃ R : ℝ, IsSecMaxR M P R ∧ M.V0 P R = m} P1 ∧ P1 ≤ PNV := by
            refine ⟨sInf (Set.Icc p.c PNV ∩ φ ⁻¹' {m}), ⟨?_, ?_⟩, hP1T.1.2⟩
            · exact hbwd _ hP1T.1.1 hP1T.1.2 hP1T.2
            · rintro P ⟨R, hR, hV⟩
              have hPc := ((hdomi _ _).1 hR.1).1
              by_cases hPle : P ≤ PNV
              · exact csInf_le hTc.bddBelow ⟨⟨hPc, hPle⟩, hfwd P R hPc hPle hR hV⟩
              · linarith [hP1T.1.2]
          exact ⟨hitem1, hitem2, hitem3, hP2le, hitem5⟩
