-- Prove2me | solution 1 for SocialManip.Beliefs.Supplement.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:49:07.347797+00:00
-- url     : https://prove2.me/submissions/d29c848b-5778-408c-839f-eabb3f7616b9

import Mathlib
import Definitions.hex_0f.hex_e7.Def_SocialManip_Beliefs_Setting
import Definitions.hex_fb.hex_95.Def_SocialManip_Beliefs_Supplement_Network
import Definitions.hex_92.hex_b8.Def_SocialManip_Beliefs_Supplement_Game

open SocialManip
open SocialManip.Beliefs
open SocialManip.Beliefs.Supplement

open SocialManip.Beliefs
set_option maxHeartbeats 0

/-- The same counterexample to the universal threshold already has a locally dense cover
consisting of the whole network, so it refutes the local version as well. -/
theorem solution :
    ∀ mstar : ℕ, ∃ (n : ℕ) (M : Model n) (adj : Fin n → Fin n → Prop),
      M.Standing ∧ M.GameDomain ∧ M.q = 1 / 2 ∧ M.lam = 1 ∧ M.lamStar = 1 ∧
        M.ε = 1 / 4 ∧ M.b = 0 ∧ M.Assumption1 adj ∧
        IsLocallyDenseCover M.B M.α 0 1 (fun _ => Finset.univ) ∧
        0 < M.B.card ∧ mstar ≤ M.B.card ∧ ¬ Impervious M := by
          open MeasureTheory ProbabilityTheory Filter Topology in (
          classical
          have hpers0 : ∀ {n : ℕ} (M : Model n), M.Standing → M.GameDomain →
              ∀ adj : Fin n → Fin n → Prop, M.Assumption1 adj → ∀ (y yhat : State), yhat ≠ y →
              ∀ x : Fin n → Bool, ∀ᵐ ω ∂(sampleMeasure M y), ∀ i, i ∉ M.B →
              Tendsto (fun T : ℝ => M.θ i * (if yhat = State.R then personalR M yhat x ω i T
                else 1 - personalR M yhat x ω i T)) atTop
                (𝓝 (influence M.B x i * thetaVec M.B M.θ i)) := by
            intro n M hS hG adj hA y yhat hyhat x
            obtain ⟨hp, hθ, hα, hsum⟩ := hS
            obtain ⟨hq0, hq1, hlam, hlamS, -, -, -⟩ := hG
            obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := hA
            set f : ℝ → ℝ := fun z => if yhat = State.R then z else 1 - z with hf
            set c : Fin n → ℝ := fun i => influence M.B x i * thetaVec M.B M.θ i with hc
            show ∀ᵐ ω ∂(sampleMeasure M y), ∀ i, i ∉ M.B →
              Tendsto (fun T : ℝ => M.θ i * f (personalR M yhat x ω i T)) atTop (𝓝 (c i))
            have hgen : ∀ (ι X : Type) [MeasurableSpace X] (P : ι → Measure X)
                [∀ i, IsProbabilityMeasure (P i)] (g : ℕ → ι) (_ : Function.Injective g)
                (_ : ∀ k, P (g k) = P (g 0)) (φ : X → ℝ) (_ : Measurable φ)
                (_ : Integrable φ (P (g 0))),
                ∀ᵐ ω ∂(Measure.infinitePi P), Tendsto (fun m : ℕ =>
                  (∑ k ∈ Finset.range m, φ (ω (g k))) / m) atTop (𝓝 (∫ z, φ z ∂(P (g 0)))) := by
              intro ι X _ P _ g hg hP φ hφ hint
              have hind := iIndepFun_infinitePi (P := P) (X := fun _ => φ) (fun _ => hφ)
              have hmap : ∀ k, (Measure.infinitePi P).map (fun ω => φ (ω (g k))) = (P (g 0)).map φ := by
                intro k
                rw [← hP k, ← Measure.infinitePi_map_eval P (g k), Measure.map_map hφ (by fun_prop)]
                rfl
              have hint0 : Integrable (fun ω : (i : ι) → X => φ (ω (g 0))) (Measure.infinitePi P) := by
                have := (integrable_map_measure (f := fun ω : (i : ι) → X => ω (g 0)) (g := φ)
                  (by rw [Measure.infinitePi_map_eval P (g 0)]; exact hφ.aestronglyMeasurable)
                  (measurable_pi_apply (g 0)).aemeasurable).1
                rw [Measure.infinitePi_map_eval P (g 0)] at this
                exact this hint
              have h := strong_law_ae_real (μ := Measure.infinitePi P)
                (fun k ω => φ (ω (g k))) hint0
                (fun a b hab => hind.indepFun (hg.ne hab))
                (fun k => ⟨(hφ.comp (measurable_pi_apply (g k))).aemeasurable,
                  (hφ.comp (measurable_pi_apply (g 0))).aemeasurable, by rw [hmap k, hmap 0]⟩)
              have hmean : ∫ ω, φ (ω (g 0)) ∂(Measure.infinitePi P) = ∫ z, φ z ∂(P (g 0)) := by
                have := integral_map (μ := Measure.infinitePi P) (φ := fun ω : (i : ι) → X => ω (g 0)) (f := φ)
                  (measurable_pi_apply (g 0)).aemeasurable
                  (by rw [Measure.infinitePi_map_eval P (g 0)]; exact hφ.aestronglyMeasurable)
                rw [Measure.infinitePi_map_eval P (g 0)] at this
                exact this.symm
              rw [hmean] at h
              exact h
            have hexp_nn : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x := by
              rw [ae_iff]
              simp only [not_le]
              show gammaMeasure 1 1 (Set.Iio 0) = 0
              rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
              exact lintegral_gammaPDF_of_nonpos le_rfl
            have hexp_int : Integrable (fun x : ℝ => x) (expMeasure 1) := by
              show Integrable (fun x : ℝ => x) (volume.withDensity (gammaPDF 1 1))
              rw [MeasureTheory.integrable_withDensity_iff_integrable_smul' (f := gammaPDF 1 1) (measurable_gammaPDFReal 1 1).ennreal_ofReal
                (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
              have h2 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
              have h3 : (fun x : ℝ => (gammaPDF 1 1 x).toReal • x) =
                  Set.indicator (Set.Ioi 0) (fun x : ℝ => Real.exp (-x) * x ^ ((2:ℝ) - 1)) := by
                funext x
                simp only [gammaPDF, gammaPDFReal, smul_eq_mul, Set.indicator_apply, Set.mem_Ioi]
                rcases lt_trichotomy x 0 with h | h | h
                · simp [not_le.2 h, not_lt.2 h.le]
                · simp [h]
                · rw [if_pos h.le, if_pos h, ENNReal.toReal_ofReal (by positivity)]
                  norm_num
              rw [h3]
              exact h2.integrable_indicator measurableSet_Ioi
            have hexp_pos : 0 < ∫ x, x ∂(expMeasure 1) := by
              rw [integral_pos_iff_support_of_nonneg_ae hexp_nn hexp_int]
              have hsupp : Function.support (fun x : ℝ => x) = {0}ᶜ := by
                ext x; simp
              rw [hsupp]
              have h0 : expMeasure 1 {0} = 0 := by
                show gammaMeasure 1 1 {0} = 0
                rw [gammaMeasure]
                exact withDensity_absolutelyContinuous _ _ (by simp)
              have := isProbabilityMeasure_expMeasure (r := 1) one_pos
              rw [prob_compl_eq_one_sub (measurableSet_singleton 0), h0]
              simp
            have hrenew : ∀ (e : ℕ → ℝ) (μ r ρ : ℝ) (φ : ℕ → Prop) [DecidablePred φ], 0 < μ → 0 < r →
                Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, e l) / m) atTop (𝓝 μ) →
                Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, if φ k then (1:ℝ) else 0) / K) atTop (𝓝 ρ) →
                Tendsto (fun t : ℝ => ({k : ℕ | (∑ l ∈ Finset.range (k + 1), e l) / r ≤ t ∧ φ k}.ncard : ℝ)
                  / t) atTop (𝓝 (r * ρ / μ)) := by
              intro e μ r ρ φ _ hμ hr hS hC
              set C : ℕ → ℝ := fun K => ∑ k ∈ Finset.range K, if φ k then (1:ℝ) else 0 with hCdef
              have hCcard : ∀ K, C K = (((Finset.range K).filter φ).card : ℝ) := by
                intro K; simp [hCdef, Finset.sum_boole]
              have hρ : 0 ≤ ρ := ge_of_tendsto' hC fun K => div_nonneg
                (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
              have hCcomp : ∀ (g : ℝ → ℕ) (c : ℝ), Tendsto g atTop atTop →
                  Tendsto (fun t => (g t : ℝ) / t) atTop (𝓝 c) →
                  Tendsto (fun t => C (g t) / t) atTop (𝓝 (ρ * c)) := by
                intro g c hg hgc
                refine ((hC.comp hg).mul hgc).congr fun t => ?_
                simp only [Function.comp]
                rcases Nat.eq_zero_or_pos (g t) with h | h
                · simp [h, hCdef]
                · have : (g t : ℝ) ≠ 0 := by positivity
                  field_simp
                  rfl
              set Sx : ℝ → Set ℕ := fun t => {k : ℕ | (∑ l ∈ Finset.range (k + 1), e l) / r ≤ t ∧ φ k}
                with hSx
              have hup : ∀ ε, 0 < ε → ε < μ → ∃ M' : ℕ, ∀ t, Sx t ⊆
                  ↑((Finset.range (M' + ⌊(r / (μ - ε)) * t⌋₊ + 1)).filter φ) := by
                intro ε hε hεμ
                obtain ⟨M', hM'⟩ := eventually_atTop.1 (hS.eventually (lt_mem_nhds (show μ - ε < μ by linarith)))
                refine ⟨M', fun t k hk => ?_⟩
                obtain ⟨hk1, hk2⟩ := hk
                simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
                refine ⟨?_, hk2⟩
                by_cases hkM : M' ≤ k + 1
                · have h1 := hM' (k+1) hkM
                  have hpos : (0:ℝ) < (k+1 : ℕ) := by positivity
                  rw [lt_div_iff₀ hpos] at h1
                  rw [div_le_iff₀ hr] at hk1
                  have h2 : ((k + 1 : ℕ) : ℝ) ≤ (r / (μ - ε)) * t := by
                    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; push_cast at h1 ⊢; linarith only [h1, hk1]
                  have h3 := Nat.le_floor h2
                  omega
                · omega
              have hfin : ∀ t, (Sx t).Finite := by
                obtain ⟨M', hM'⟩ := hup (μ/2) (by linarith) (by linarith)
                exact fun t => (Finset.finite_toSet _).subset (hM' t)
              rw [tendsto_order]
              constructor
              · intro a ha
                have hcont : Tendsto (fun ε => r * ρ / (μ + ε)) (𝓝[>] 0) (𝓝 (r * ρ / μ)) := by
                  apply tendsto_nhdsWithin_of_tendsto_nhds
                  have : ContinuousAt (fun ε => r * ρ / (μ + ε)) 0 :=
                    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simp; linarith)
                  simpa using this.tendsto
                obtain ⟨ε, hε1, hε2⟩ := ((hcont.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
                change 0 < ε at hε2
                obtain ⟨M, hM⟩ := eventually_atTop.1 (hS.eventually (gt_mem_nhds (show μ < μ + ε by linarith)))
                set g : ℝ → ℕ := fun t => ⌊(r / (μ + ε)) * t⌋₊ with hg
                have hgt : Tendsto (fun t => (g t : ℝ) / t) atTop (𝓝 (r / (μ + ε))) :=
                  tendsto_nat_floor_mul_div_atTop (by positivity)
                have hgtop : Tendsto g atTop atTop :=
                  tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
                have hlow := (hCcomp g _ hgtop hgt).sub ((tendsto_const_nhds (x := (M:ℝ))).div_atTop tendsto_id)
                have hlim : a < ρ * (r / (μ + ε)) - 0 := by
                  have h' : a < r * ρ / (μ + ε) := hε1
                  rw [sub_zero]; linarith [show ρ * (r/(μ+ε)) = r*ρ/(μ+ε) by ring]
                filter_upwards [hlow.eventually (lt_mem_nhds hlim), eventually_gt_atTop (0:ℝ)] with t ht htpos
                refine lt_of_lt_of_le ht ?_
                simp only [id, ← sub_div]
                apply div_le_div_of_nonneg_right _ htpos.le
                have hsub : ↑((Finset.range (g t)).filter φ \ Finset.range M) ⊆ Sx t := by
                  intro k hk
                  simp only [Finset.coe_sdiff, Finset.coe_filter, Finset.mem_range, Set.mem_diff,
                    Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio, not_lt] at hk
                  obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
                  refine ⟨?_, hk2⟩
                  have h1 := hM (k+1) (by omega)
                  have hpos : (0:ℝ) < (k+1 : ℕ) := by positivity
                  rw [div_lt_iff₀ hpos] at h1
                  rw [div_le_iff₀ hr]
                  have h2 : ((k + 1 : ℕ) : ℝ) ≤ (r / (μ + ε)) * t := by
                    have := Nat.floor_le (show 0 ≤ (r / (μ + ε)) * t by positivity)
                    have h4 : k + 1 ≤ g t := hk1
                    exact le_trans (by exact_mod_cast h4) this
                  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h2
                  push_cast at h1 h2; linarith only [h1, h2]
                have h5 := Set.ncard_le_ncard hsub (hfin t)
                rw [Set.ncard_coe_finset] at h5
                have h6 := Finset.le_card_sdiff (Finset.range M) ((Finset.range (g t)).filter φ)
                rw [Finset.card_range] at h6
                rw [hCcard]
                have : (((Finset.range (g t)).filter φ).card : ℝ) ≤ (Sx t).ncard + M := by
                  exact_mod_cast (by omega : ((Finset.range (g t)).filter φ).card ≤ (Sx t).ncard + M)
                linarith
              · intro b hb
                have hcont : Tendsto (fun ε => r * ρ / (μ - ε)) (𝓝[>] 0) (𝓝 (r * ρ / μ)) := by
                  apply tendsto_nhdsWithin_of_tendsto_nhds
                  have : ContinuousAt (fun ε => r * ρ / (μ - ε)) 0 :=
                    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)
                  simpa using this.tendsto
                obtain ⟨ε, ⟨hε1, hε3⟩, hε2⟩ := (((hcont.eventually (gt_mem_nhds hb)).and
                  (Ioo_mem_nhdsGT hμ))).and self_mem_nhdsWithin |>.exists
                change 0 < ε at hε2
                change 0 < ε ∧ ε < μ at hε3
                obtain ⟨M', hM'⟩ := hup ε hε2 hε3.2
                set g : ℝ → ℕ := fun t => M' + ⌊(r / (μ - ε)) * t⌋₊ + 1 with hg
                have hgt : Tendsto (fun t => (g t : ℝ) / t) atTop (𝓝 (0 + r / (μ - ε))) := by
                  have h1 := (tendsto_const_nhds (x := ((M' + 1 : ℕ) : ℝ))).div_atTop tendsto_id
                  have h2 : Tendsto (fun t : ℝ => (⌊(r / (μ - ε)) * t⌋₊ : ℝ) / t) atTop (𝓝 (r / (μ - ε))) :=
                    tendsto_nat_floor_mul_div_atTop (by have := hε3.2; positivity)
                  refine (h1.add h2).congr fun t => ?_
                  simp only [hg, id]; push_cast; ring
                rw [zero_add] at hgt
                have hgtop : Tendsto g atTop atTop := by
                  refine tendsto_atTop_mono (fun t => ?_) (tendsto_nat_floor_atTop.comp
                    (tendsto_id.const_mul_atTop (show 0 < r / (μ - ε) by have := hε3.2; positivity)))
                  simp only [hg, Function.comp, id]; omega
                have hlim : ρ * (r / (μ - ε)) < b := by
                  have h' : r * ρ / (μ - ε) < b := hε1
                  linarith [show ρ * (r/(μ-ε)) = r*ρ/(μ-ε) by ring]
                filter_upwards [(hCcomp g _ hgtop hgt).eventually (gt_mem_nhds hlim),
                  eventually_gt_atTop (0:ℝ)] with t ht htpos
                refine lt_of_le_of_lt ?_ ht
                apply div_le_div_of_nonneg_right _ htpos.le
                have h5 := Set.ncard_le_ncard (hM' t) (Finset.finite_toSet _)
                rw [Set.ncard_coe_finset] at h5
                rw [hCcard]; exact_mod_cast h5
            have hmarks0 : ∀ j : Fin n, ∀ s : State, ∀ᵐ ω1 ∂(Measure.infinitePi fun k : Fin n × ℕ =>
                bernoulliMeasure State.S State.R (clampProb (organicProbS (M.p k.1) y))),
                Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, (if ω1 (j, k) = s then (1:ℝ) else 0)) / K)
                  atTop (𝓝 (if s = y then M.p j else 1 - M.p j)) := by
              intro j s
              have h := hgen (Fin n × ℕ) State (fun k : Fin n × ℕ =>
                bernoulliMeasure State.S State.R (clampProb (organicProbS (M.p k.1) y))) (fun k => (j, k))
                (fun a b h => by simpa using h) (fun k => rfl) (fun z => if z = s then (1:ℝ) else 0)
                (measurable_of_finite _) (Integrable.of_finite)
              have hmean : ∫ z, (if z = s then (1:ℝ) else 0) ∂(bernoulliMeasure State.S State.R
                  (clampProb (organicProbS (M.p j) y))) = if s = y then M.p j else 1 - M.p j := by
                have e1 : (fun z : State => if z = s then (1:ℝ) else 0) = Set.indicator {s} 1 := by
                  funext z; simp [Set.indicator_apply]
                rw [e1, integral_indicator_one (measurableSet_singleton s)]
                have hpj := hp j
                have hcl : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ((clampProb z : unitInterval) : ℝ) = z := by
                  intro z h0 h1; unfold clampProb; rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]
                cases s <;> cases y <;>
                  simp [bernoulliMeasure_real_apply, organicProbS, unitInterval.coe_symm_eq] <;>
                  rw [hcl] <;> linarith
              rw [hmean] at h
              exact h
            have hmarks : ∀ᵐ ω ∂(sampleMeasure M y), ∀ j s, Tendsto (fun K : ℕ =>
                (∑ k ∈ Finset.range K, (if ω.1 (j, k) = s then (1:ℝ) else 0)) / K) atTop
                  (𝓝 (if s = y then M.p j else 1 - M.p j)) := by
              have := ae_all_iff.2 fun j => ae_all_iff.2 fun s => hmarks0 j s
              unfold sampleMeasure
              exact Measure.quasiMeasurePreserving_fst.ae this
            set μe : ℝ := ∫ x, x ∂(expMeasure 1) with hμe
            have hclk0 : ∀ᵐ e : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1),
                Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, e l) / (m:ℝ)) atTop (𝓝 μe) :=
              hgen ℕ ℝ (fun _ => expMeasure 1) id Function.injective_id (fun _ => rfl) id measurable_id
                hexp_int
            have hclk : ∀ᵐ ω ∂(sampleMeasure M y),
                Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, ω.2.1 l) / (m:ℝ)) atTop (𝓝 μe) ∧
                Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, ω.2.2 l) / (m:ℝ)) atTop (𝓝 μe) := by
              unfold sampleMeasure
              have h2 := (Measure.quasiMeasurePreserving_fst.ae hclk0).and
                (Measure.quasiMeasurePreserving_snd.ae hclk0)
              exact Measure.quasiMeasurePreserving_snd.ae h2
            filter_upwards [hmarks, hclk] with ω hmk hck
            intro i hi
            have hci : c i = (if x i then 1 else 0) * M.θ i := by simp [hc, influence, thetaVec, hi]
            rcases (hθ i hi).eq_or_lt with h0 | hθpos
            · rw [hci, ← h0]; simp
            have hp2 : 1/2 < M.p i := (hA4 i hi).1 hθpos
            obtain ⟨hp1, hp3⟩ := hp i
            set ρ := (1 - M.p i) / M.p i with hρ
            have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
            have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
            have hO : ∀ s : State, Tendsto (fun t : ℝ =>
                ({k : ℕ | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (i, k) = s}.ncard : ℝ) / t) atTop
                (𝓝 (M.lam * (if s = y then M.p i else 1 - M.p i) / μe)) :=
              fun s => hrenew ω.2.1 μe M.lam _ (fun k => ω.1 (i, k) = s) hexp_pos hlam hck.1 (hmk i s)
            have hP : Tendsto (fun t : ℝ => ({k : ℕ | arrivalTime ω.2.2 M.lamStar k ≤ t}.ncard : ℝ) / t)
                atTop (𝓝 (M.lamStar * 1 / μe)) := by
              have h1 : Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K,
                  if (fun _ : ℕ => True) k then (1:ℝ) else 0) / K) atTop (𝓝 1) := by
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [eventually_gt_atTop 0] with K hK
                have : (K:ℝ) ≠ 0 := by positivity
                simp [this]
              have := hrenew ω.2.2 μe M.lamStar 1 (fun _ => True) hexp_pos hlamS hck.2 h1
              simpa [arrivalTime] using this
            set D : ℝ → ℝ := fun t => (countAt M yhat x ω i t yhat : ℝ) - countAt M yhat x ω i t y
              with hD
            set L : ℝ := M.lam * (1 - M.p i) / μe + (if x i then M.lamStar * 1 / μe else 0)
              - M.lam * M.p i / μe with hL
            have hDt : Tendsto (fun t => D t / t) atTop (𝓝 L) := by
              have e1 : ∀ t, D t / t =
                  ({k | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (i, k) = yhat}.ncard : ℝ) / t
                  + (if x i then ({k : ℕ | arrivalTime ω.2.2 M.lamStar k ≤ t}.ncard : ℝ) / t else 0)
                  - ({k | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (i, k) = y}.ncard : ℝ) / t := by
                intro t
                simp only [hD, countAt]
                by_cases hxi : x i = true
                · simp [hxi, hyhat, Ne.symm hyhat]; ring
                · simp [hxi]; ring
              have hOy := hO y
              have hOh := hO yhat
              simp only [if_pos rfl, if_neg hyhat] at hOy hOh
              refine Tendsto.congr (fun t => (e1 t).symm) ((hOh.add ?_).sub hOy)
              split_ifs
              · exact hP
              · exact tendsto_const_nhds
            have hpost : ∀ (a b : ℕ) (w w' : ℝ), 0 < w → 0 < w' →
                M.p i ^ a * (1 - M.p i) ^ b * w / (M.p i ^ a * (1 - M.p i) ^ b * w +
                  M.p i ^ b * (1 - M.p i) ^ a * w') = 1 / (1 + ρ ^ ((a:ℝ) - b) * (w' / w)) := by
              intro a b w w' hw hw'
              rw [Real.rpow_sub hρ0, Real.rpow_natCast, Real.rpow_natCast, hρ, div_pow, div_pow]
              have : 0 < M.p i := by linarith
              have : 0 < 1 - M.p i := by linarith
              field_simp
            set κ : ℝ := if yhat = State.S then (1 - M.q) / M.q else M.q / (1 - M.q) with hκdef
            have hκ : 0 < κ := by
              rw [hκdef]; split_ifs
              exacts [div_pos (sub_pos.2 hq1) hq0, div_pos hq0 (sub_pos.2 hq1)]
            have hfpost : ∀ t, f (personalR M yhat x ω i t) = 1 / (1 + ρ ^ (D t) * κ) := by
              intro t
              have hpi : 0 < M.p i := by linarith
              have hpi' : 0 < 1 - M.p i := by linarith
              simp only [hf, personalR, BUS, hD, hκdef]
              cases yhat <;> cases y <;> simp at hyhat ⊢
              · rw [← one_div]; exact hpost _ _ _ _ hq0 (by linarith)
              · rw [← one_div, ← hpost _ _ _ _ (by linarith) hq0]
                have hA : 0 < M.p i ^ countAt M State.R x ω i t State.S *
                  (1 - M.p i) ^ countAt M State.R x ω i t State.R * M.q := by positivity
                have hB : 0 < M.p i ^ countAt M State.R x ω i t State.R *
                  (1 - M.p i) ^ countAt M State.R x ω i t State.S * (1 - M.q) := by
                  have : 0 < 1 - M.q := by linarith
                  positivity
                field_simp
                ring
            rw [hci]
            simp_rw [hfpost]
            by_cases hx : x i = true
            · have hLpos : 0 < L := by
                rw [hL, if_pos hx]
                have h1 := hA1 i
                rw [lt_div_iff₀ (by linarith)] at h1
                rw [← sub_pos] at h1
                have : M.lam * (1 - M.p i) / μe + M.lamStar * 1 / μe - M.lam * M.p i / μe =
                  (M.lamStar + M.lam - M.p i * (2 * M.lam)) / μe := by ring
                rw [this]; exact div_pos h1 hexp_pos
              have hDtop : Tendsto D atTop atTop := by
                refine (Tendsto.pos_mul_atTop hLpos hDt tendsto_id).congr' ?_
                filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
                simp only [id]; field_simp
              have h1 := (tendsto_rpow_atTop_of_base_lt_one ρ (by linarith) hρ1).comp hDtop
              have h2 := ((tendsto_const_nhds (x := (1:ℝ))).div
                (tendsto_const_nhds.add (h1.mul_const κ)) (by norm_num : (1:ℝ) + 0 * κ ≠ 0)).const_mul (M.θ i)
              simp only [hx, if_true]
              rw [show (1:ℝ) * M.θ i = M.θ i * (1 / (1 + 0 * κ)) by ring]
              exact h2
            · have hLneg : L < 0 := by
                rw [hL, if_neg hx]
                have : M.lam * (1 - M.p i) / μe + 0 - M.lam * M.p i / μe =
                  (M.lam * (1 - 2 * M.p i)) / μe := by ring
                rw [this]
                apply div_neg_of_neg_of_pos _ hexp_pos
                apply mul_neg_of_pos_of_neg hlam; linarith
              have hDbot : Tendsto D atTop atBot := by
                refine (Tendsto.neg_mul_atTop hLneg hDt tendsto_id).congr' ?_
                filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
                simp only [id]; field_simp
              have h1 := (tendsto_rpow_atBot_of_base_lt_one ρ hρ0 hρ1).comp hDbot
              have h3 : Tendsto (fun t => 1 + ρ ^ (D t) * κ) atTop atTop :=
                tendsto_atTop_add_const_left _ 1 (h1.atTop_mul_const hκ)
              have h2 := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h3).const_mul (M.θ i)
              rw [Bool.not_eq_true] at hx
              rw [hx, if_neg Bool.false_ne_true, show (0:ℝ) * M.θ i = M.θ i * 0 by ring]
              exact h2

          have hnc : ∀ {Ω : Type} [MeasurableSpace Ω] (A : ℕ → Set Ω), (∀ k, MeasurableSet (A k)) →
              Measurable (fun ω => {k : ℕ | ω ∈ A k}.ncard) := by
            intro Ω _ A hA
            have hF : ∀ F : Finset ℕ, MeasurableSet {ω | {k : ℕ | ω ∈ A k} = ↑F} := by
              intro F
              have : {ω | {k : ℕ | ω ∈ A k} = ↑F} = ⋂ k, (if k ∈ F then A k else (A k)ᶜ) := by
                ext ω
                simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.ext_iff, Finset.mem_coe]
                refine forall_congr' fun k => ?_
                split_ifs with h <;> simp [h]
              rw [this]
              exact MeasurableSet.iInter fun k => by split_ifs; exacts [hA k, (hA k).compl]
            refine measurable_to_countable' fun m => ?_
            have : (fun ω => {k : ℕ | ω ∈ A k}.ncard) ⁻¹' {m} =
                (⋃ F : Finset ℕ, {ω | {k : ℕ | ω ∈ A k} = ↑F ∧ F.card = m}) ∪
                ((⋃ F : Finset ℕ, {ω | {k : ℕ | ω ∈ A k} = ↑F})ᶜ ∩ {_ω | m = 0}) := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
                Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists]
              constructor
              · intro h
                by_cases hfin : {k : ℕ | ω ∈ A k}.Finite
                · left; exact ⟨hfin.toFinset, by simp, by rw [← h, Set.ncard_eq_toFinset_card _ hfin]⟩
                · right
                  refine ⟨fun F hF => hfin (hF ▸ F.finite_toSet), ?_⟩
                  rw [← h]; exact Set.Infinite.ncard hfin
              · rintro (⟨F, hF, hc⟩ | ⟨h1, h2⟩)
                · rw [hF, Set.ncard_coe_finset, hc]
                · have hinf : {k : ℕ | ω ∈ A k}.Infinite := fun hfin =>
                    h1 hfin.toFinset (by simp)
                  rw [hinf.ncard, h2]
            rw [this]
            refine MeasurableSet.union (MeasurableSet.iUnion fun F => ?_) ?_
            · by_cases h : F.card = m
              · simpa [h] using hF F
              · simp [h]
            · refine MeasurableSet.inter ?_ ?_
              · exact (MeasurableSet.iUnion hF).compl
              · by_cases h : m = 0 <;> simp [h]
          have hmeasP : ∀ {n : ℕ} (M : Model n) (yhat : State) (x : Fin n → Bool) (j : Fin n) (t : ℝ),
              Measurable (fun ω : Sample n => personalR M yhat x ω j t) := by
            intro n M yhat x j t
            have hcA : ∀ s, Measurable (fun ω : Sample n => countAt M yhat x ω j t s) := by
              intro s
              have h1 : Measurable (fun ω : Sample n => {k : ℕ | ω ∈
                  {ω : Sample n | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (j, k) = s}}.ncard) := by
                refine hnc _ fun k => MeasurableSet.inter ?_ ?_
                · exact measurableSet_le (f := fun ω : Sample n => arrivalTime ω.2.1 M.lam k)
                    (g := fun _ => t) (by unfold arrivalTime; fun_prop) measurable_const
                · exact (show Measurable fun ω : Sample n => ω.1 (j, k) by fun_prop)
                    (measurableSet_singleton s)
              have h2 : Measurable (fun ω : Sample n => {k : ℕ | ω ∈
                  {ω : Sample n | arrivalTime ω.2.2 M.lamStar k ≤ t}}.ncard) := by
                refine hnc _ fun k => ?_
                exact measurableSet_le (f := fun ω : Sample n => arrivalTime ω.2.2 M.lamStar k)
                    (g := fun _ => t) (by unfold arrivalTime; fun_prop) measurable_const
              by_cases hc : x j = true ∧ yhat = s
              · have : (fun ω => countAt M yhat x ω j t s) = fun ω =>
                    (fun z : ℕ × ℕ => z.1 + z.2) (({k : ℕ | ω ∈
                      {ω : Sample n | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (j, k) = s}}.ncard),
                      {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.2 M.lamStar k ≤ t}}.ncard) := by
                  funext ω; simp [countAt, hc]
                rw [this]
                exact (measurable_of_countable (fun z : ℕ × ℕ => z.1 + z.2)).comp (h1.prodMk h2)
              · have : (fun ω => countAt M yhat x ω j t s) = fun ω => {k : ℕ | ω ∈
                      {ω : Sample n | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (j, k) = s}}.ncard := by
                  funext ω; simp [countAt, hc]
                rw [this]; exact h1
            unfold personalR
            exact measurable_const.sub ((measurable_of_countable
              (fun z : ℕ × ℕ => BUS (M.p j) M.q z.1 z.2)).comp ((hcA _).prodMk (hcA _)))
          have hmeasB : ∀ {n : ℕ} (M : Model n) (y yhat : State) (x : Fin n → Bool) (T : ℝ) (i : Fin n),
              Measurable (fun ω : Sample n => beliefR M y yhat x ω T i) := by
            intro n M y yhat x T i
            have hg : ∀ k j, Measurable fun ω : Sample n => gridBeliefR M y yhat x ω k j := by
              intro k
              induction k with
              | zero => intro j; simp only [gridBeliefR]; exact measurable_const
              | succ k ih =>
                intro j
                by_cases hj : j ∈ M.B
                · simp only [gridBeliefR, hj, if_true]; exact measurable_const
                · simp only [gridBeliefR, hj, if_false]
                  exact ((hmeasP M yhat x j _).const_mul _).add
                    (Finset.measurable_sum _ fun l _ => (ih l).const_mul _)
            unfold beliefR
            by_cases hi : i ∈ M.B
            · simp only [hi, if_true]; exact measurable_const
            by_cases hT : T ≤ 0
            · simp only [hi, hT, if_true, if_false]; exact measurable_const
            simp only [hi, hT, if_false]
            exact ((hmeasP M yhat x i T).const_mul _).add
              (Finset.measurable_sum _ fun l _ => (hg _ l).const_mul _)

          intro mstar
          set m : ℕ := mstar + 2 with hm
          set L : ℕ := 4 * m with hL
          set n : ℕ := 5 * m + 2 with hn
          let B : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) < m
          let a : ℝ := 1 / (2 * (m : ℝ))
          let α : Matrix (Fin n) (Fin n) ℝ := fun i j =>
            if (i : ℕ) = m then
              (if (j : ℕ) < m then a else if (j : ℕ) = m + 1 then 1 / 4
                else if (j : ℕ) = m + 2 then 1 / 4 else 0)
            else if (i : ℕ) = m + 1 then (if (j : ℕ) = m then 2 / 5 else 0)
            else if m + 2 ≤ (i : ℕ) ∧ (i : ℕ) < m + 1 + L then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
            else (if (j : ℕ) = m then 1 else 0)
          let θ : Fin n → ℝ := fun i => if (i : ℕ) = m + 1 then 3 / 5 else 0
          let p : Fin n → ℝ := fun i => if (i : ℕ) = m + 1 then 3 / 4 else 1 / 2
          let M : Model n := ⟨B, θ, α, p, 1 / 2, 1, 1, 1 / 4, 0⟩
          have hBmem : ∀ i : Fin n, i ∈ B ↔ (i : ℕ) < m := fun i => by simp [B]
          have hBcard : B.card = m := by
            show (Finset.univ.filter fun i : Fin n => (i : ℕ) < m).card = m
            rw [Fin.card_filter_val_lt]; omega
          have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
          have hpt : ∀ (c : ℕ) (x : ℝ), c < n → ∑ j : Fin n, (if (j : ℕ) = c then x else 0) = x := by
            intro c x hc
            have : ∀ j : Fin n, ((j : ℕ) = c) ↔ j = ⟨c, hc⟩ := fun j => by
              constructor
              · intro h; exact Fin.ext h
              · intro h; subst h; rfl
            simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          have hptf : ∀ (c : ℕ) (hc : c < n) (f : Fin n → ℝ),
              ∑ j : Fin n, (if (j : ℕ) = c then f j else 0) = f ⟨c, hc⟩ := by
            intro c hc f
            have : ∀ j : Fin n, ((j : ℕ) = c) ↔ j = ⟨c, hc⟩ := fun j => by
              constructor
              · intro h; exact Fin.ext h
              · intro h; subst h; rfl
            simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          have hasum : ∑ j : Fin n, (if (j : ℕ) < m then a else 0) = 1 / 2 := by
            rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, nsmul_eq_mul]
            rw [show min n m = m by omega]
            simp only [a]; field_simp
          have hStd : M.Standing := by
            refine ⟨fun i => ?_, fun i _ => ?_, fun i _ j => ?_, ?_⟩
            · show 1 / 2 ≤ p i ∧ p i < 1
              simp only [p]; split_ifs <;> norm_num
            · show 0 ≤ θ i
              simp only [θ]; split_ifs <;> norm_num
            · show 0 ≤ α i j
              simp only [α, a]; split_ifs <;> positivity
            · intro i hi
              have hi' : ¬ (i : ℕ) < m := by
                intro h; exact hi (by simp [M, B, h])
              show θ i + ∑ j, α i j = 1
              by_cases h1 : (i : ℕ) = m
              · have hs : ∑ j : Fin n, α i j =
                    ∑ j : Fin n, ((if (j : ℕ) < m then a else 0) +
                      ((if (j : ℕ) = m + 1 then 1 / 4 else 0) + (if (j : ℕ) = m + 2 then 1 / 4 else 0))) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [α, h1, if_true]
                  by_cases hj : (j : ℕ) < m
                  · have e1 : (j : ℕ) ≠ m + 1 := by omega
                    have e2 : (j : ℕ) ≠ m + 2 := by omega
                    simp [hj, e1, e2]
                  · by_cases hj1 : (j : ℕ) = m + 1
                    · simp [hj, hj1]
                    · simp [hj, hj1]
                rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib, hasum, hpt _ _ (by omega),
                  hpt _ _ (by omega)]
                simp only [θ, show (i : ℕ) ≠ m + 1 by omega, if_false]; norm_num
              by_cases h2 : (i : ℕ) = m + 1
              · have hs : ∑ j : Fin n, α i j = ∑ j : Fin n, (if (j : ℕ) = m then (2 / 5 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [α, h2]; simp
                rw [hs, hpt _ _ (by omega)]
                simp only [θ, h2]; norm_num
              by_cases h3 : m + 2 ≤ (i : ℕ) ∧ (i : ℕ) < m + 1 + L
              · have hs : ∑ j : Fin n, α i j = ∑ j : Fin n, (if (j : ℕ) = (i : ℕ) + 1 then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [α, h1, h2, h3, if_false, if_true, and_self]
                rw [hs, hpt _ _ (by omega)]
                simp only [θ, h2, if_false]; norm_num
              · have hs : ∑ j : Fin n, α i j = ∑ j : Fin n, (if (j : ℕ) = m then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [α, h1, h2, h3, if_false]
                rw [hs, hpt _ _ (by omega)]
                simp only [θ, h2, if_false]; norm_num
          have hGD : M.GameDomain := by
            refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
              by norm_num⟩
          set adj : Fin n → Fin n → Prop := fun i j => if i ∈ B then (j : ℕ) = m else 0 < α i j
            with hadj
          let sV : Fin n := ⟨m, by omega⟩
          let vV : Fin n := ⟨m + 1, by omega⟩
          let c1 : Fin n := ⟨m + 2, by omega⟩
          have hAss : M.Assumption1 adj := by
            have hchain_to_s : ∀ d : ℕ, ∀ i : Fin n, (i : ℕ) = m + 1 + L - d → m + 2 ≤ (i : ℕ) →
                Relation.TransGen adj i sV := by
              intro d
              induction d with
              | zero =>
                intro i hi _
                apply Relation.TransGen.single
                have : ¬ (i : ℕ) < m := by omega
                simp only [hadj, hBmem, this, if_false, α]
                have h1 : (i : ℕ) ≠ m := by omega
                have h2 : (i : ℕ) ≠ m + 1 := by omega
                have h3 : ¬ (m + 2 ≤ (i : ℕ) ∧ (i : ℕ) < m + 1 + L) := by omega
                simp [h1, h2, h3, sV]
              | succ d ih =>
                intro i hi hi2
                by_cases hlast : (i : ℕ) = m + 1 + L
                · exact ih i (by omega) hi2
                · have hlt : (i : ℕ) + 1 < n := by omega
                  refine Relation.TransGen.head (b := ⟨(i : ℕ) + 1, hlt⟩) ?_ (ih _ (by simp; omega) (by simp; omega))
                  have : ¬ (i : ℕ) < m := by omega
                  simp only [hadj, hBmem, this, if_false, α]
                  have h1 : (i : ℕ) ≠ m := by omega
                  have h2 : (i : ℕ) ≠ m + 1 := by omega
                  have h3 : (m + 2 ≤ (i : ℕ) ∧ (i : ℕ) < m + 1 + L) := by omega
                  simp [h1, h2, h3]
            have hto_s : ∀ i : Fin n, i ≠ sV → Relation.TransGen adj i sV := by
              intro i hi
              have hi' : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
              by_cases hB : (i : ℕ) < m
              · apply Relation.TransGen.single
                simp [hadj, hBmem, hB, sV]
              by_cases hv : (i : ℕ) = m + 1
              · apply Relation.TransGen.single
                simp only [hadj, hBmem, hB, if_false, α]
                simp [hv, sV]
              · exact hchain_to_s (m + 1 + L - i) i (by omega) (by omega)
            have hs_chain : ∀ d : ℕ, ∀ j : Fin n, (j : ℕ) = m + 2 + d → (j : ℕ) ≤ m + 1 + L →
                Relation.TransGen adj sV j := by
              intro d
              induction d with
              | zero =>
                intro j hj _
                apply Relation.TransGen.single
                have : ¬ (m < m) := lt_irrefl m
                have h5 : ¬ ((j : ℕ) < m) := by omega
                have h6 : (j : ℕ) ≠ m + 1 := by omega
                simp [hadj, hBmem, α, sV, hj]
              | succ d ih =>
                intro j hj hj2
                refine Relation.TransGen.tail (b := ⟨m + 2 + d, by omega⟩) (ih _ rfl (by simp; omega)) ?_
                have : ¬ (m + 2 + d < m) := by omega
                have h1 : m + 2 + d ≠ m := by omega
                have h2 : m + 2 + d ≠ m + 1 := by omega
                have h3 : m + 2 ≤ m + 2 + d ∧ m + 2 + d < m + 1 + L := by omega
                have h4 : (j : ℕ) = m + 2 + d + 1 := by omega
                simp only [hadj, hBmem, this, if_false, α, h1, h2, h3, if_true, and_self]
                simp [h4]
            have hfrom_s : ∀ j : Fin n, j ≠ sV → Relation.TransGen adj sV j := by
              intro j hj
              have hj' : (j : ℕ) ≠ m := fun h => hj (Fin.ext h)
              by_cases hB : (j : ℕ) < m
              · apply Relation.TransGen.single
                have : ¬ (m < m) := lt_irrefl m
                simp only [hadj, hBmem, this, if_false, α, sV, if_true, hB]
                positivity
              by_cases hv : (j : ℕ) = m + 1
              · apply Relation.TransGen.single
                have : ¬ (m < m) := lt_irrefl m
                simp [hadj, hBmem, α, sV, hv]
              · exact hs_chain ((j : ℕ) - (m + 2)) j (by omega) (by omega)
            refine ⟨fun i => ?_, fun i hi j => ?_, fun i j hij => ?_, fun i hi => ?_,
              ⟨vV, ?_⟩⟩
            · show p i < (1 + 1) / (2 * 1)
              simp only [p]; split_ifs <;> norm_num
            · have : i ∉ B := hi
              simp only [hadj, this, if_false]; rfl
            · by_cases hi : i = sV
              · subst hi; exact hfrom_s j (Ne.symm hij)
              by_cases hj : j = sV
              · subst hj; exact hto_s i hi
              exact (hto_s i hi).trans (hfrom_s j hj)
            · show 0 < θ i ↔ 1 / 2 < p i
              simp only [θ, p]
              split_ifs <;> norm_num
            · show 1 / 2 < p vV
              simp only [p, vV, if_true]; norm_num

          have hLD : IsLocallyDenseCover M.B M.α 0 1 (fun _ => Finset.univ) := by
            show IsLocallyDenseCover B α 0 1 (fun _ => Finset.univ)
            obtain ⟨R, hR⟩ : ∃ R : Fin n → Fin n → ℝ → Prop, ∀ i j c, R i j c ↔
                ∃ (ℓ : ℕ) (v : Fin (ℓ + 1) → Fin n), v 0 = i ∧ v (Fin.last ℓ) = j ∧
                  IsLogWalk B α ℓ v ∧ logCost α ℓ v ≤ c := ⟨_, fun _ _ _ => Iff.rfl⟩
            have hRbase : ∀ i, R i i 0 := by
              intro i; rw [hR]
              refine ⟨0, fun _ => i, rfl, rfl, fun k => k.elim0, ?_⟩
              simp [logCost]
            have hRmono : ∀ i j c c', R i j c → c ≤ c' → R i j c' := by
              intro i j c c' h hc; rw [hR] at h ⊢
              obtain ⟨ℓ, v, h0, h1, h2, h3⟩ := h
              exact ⟨ℓ, v, h0, h1, h2, h3.trans hc⟩
            have hRext : ∀ i k j c e, R i k c → k ∉ B → 0 < α k j → -Real.log (α k j) ≤ e →
                R i j (c + e) := by
              intro i k j c e h hk hkj he
              rw [hR] at h ⊢
              obtain ⟨ℓ, v, h0, h1, h2, h3⟩ := h
              refine ⟨ℓ + 1, Fin.snoc (α := fun _ => Fin n) v j, ?_, ?_, ?_, ?_⟩
              · rw [← h0, ← Fin.castSucc_zero, Fin.snoc_castSucc]
              · simp
              · intro t
                refine Fin.lastCases ?_ (fun t' => ?_) t
                · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, h1]
                  exact ⟨hk, hkj⟩
                · simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
                  exact h2 t'
              · unfold logCost at h3 ⊢
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last, h1]
                linarith
            have hRdist : ∀ i j c, R i j c → logDist B α i j ≤ ((c : ℝ) : EReal) := by
              intro i j c h; rw [hR] at h
              obtain ⟨ℓ, v, h0, h1, h2, h3⟩ := h
              unfold logDist
              refine iInf_le_of_le ℓ (iInf_le_of_le v (iInf_le_of_le ⟨h0, h1, h2⟩ ?_))
              exact_mod_cast h3
            have hnpos : (0 : ℝ) < n := by positivity
            set D : ℝ := Real.log (2 * (m : ℝ)) with hD
            have hlog4 : Real.log 4 ≤ D := Real.log_le_log (by norm_num) (by linarith)
            have hlog4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            have hlog52 : 0 ≤ Real.log (5 / 2) := Real.log_nonneg (by norm_num)
            have hD0 : 0 ≤ D := by linarith
            have hnotB : ∀ k : Fin n, m ≤ (k : ℕ) → k ∉ B := fun k hk h => by
              rw [hBmem] at h; omega
            have hF : ∀ i c (d k : ℕ) (_h1 : m + 2 ≤ k) (_h2 : k + d ≤ m + 1 + L) (hk : k < n),
                R i ⟨k, hk⟩ c → R i ⟨k + d, by omega⟩ c := by
              intro i c d
              induction d with
              | zero => intro k _ _ hk h; simpa using h
              | succ d ih =>
                intro k hk1 hk2 hk h
                have h' := ih k hk1 (by omega) hk h
                have hw : α ⟨k + d, by omega⟩ ⟨k + (d + 1), by omega⟩ = 1 := by
                  simp only [α, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | simp_all | (exfalso; simp_all; omega)
                have := hRext i _ ⟨k + (d + 1), by omega⟩ c 0 h' (hnotB _ (by simp; omega))
                  (by rw [hw]; norm_num) (by rw [hw]; simp)
                simpa using this
            have hlastS : ∀ i c, R i ⟨m + 1 + L, by omega⟩ c → R i sV c := by
              intro i c h
              have hw : α ⟨m + 1 + L, by omega⟩ sV = 1 := by
                simp only [α, sV, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | simp_all | (exfalso; simp_all; omega)
              have := hRext i _ sV c 0 h (hnotB _ (by simp; omega)) (by rw [hw]; norm_num) (by rw [hw]; simp)
              simpa using this
            have hchainS : ∀ i c (k : ℕ) (hk : k < n), R i ⟨k, hk⟩ c → m + 2 ≤ k → k ≤ m + 1 + L →
                R i sV c := by
              intro i c k hk h h1 h2
              have := hF i c (m + 1 + L - k) k h1 (by omega) hk h
              apply hlastS
              convert this using 2; omega
            have hS : ∀ i c, R i sV c → ∀ j, R i j (c + D) := by
              intro i c h j
              by_cases hjs : (j : ℕ) = m
              · have : j = sV := Fin.ext hjs
                rw [this]; exact hRmono _ _ _ _ h (by linarith)
              by_cases hBj : (j : ℕ) < m
              · have hw : α sV j = 1 / (2 * (m : ℝ)) := by
                  simp only [α, sV, Fin.val_mk, if_true, hBj]; rfl
                refine hRext i sV j c D h (hnotB _ (le_refl _)) (by rw [hw]; positivity) ?_
                rw [hw, hD, one_div, Real.log_inv, neg_neg]
              by_cases hjv : (j : ℕ) = m + 1
              · have hv : α sV j = 1 / 4 := by
                  simp only [α, sV, Fin.val_mk, if_true, hBj, hjv]
                  rw [if_neg (by omega)]
                refine hRext i sV j c D h (hnotB _ (le_refl _)) (by rw [hv]; norm_num) ?_
                rw [hv, one_div, Real.log_inv, neg_neg]; exact hlog4
              have hc1 : α sV c1 = 1 / 4 := by
                simp only [α, sV, c1, Fin.val_mk, if_true]; simp
              have hR1 := hRext i sV c1 c (Real.log 4) h (hnotB _ (le_refl _))
                (by rw [hc1]; norm_num) (by rw [hc1, one_div, Real.log_inv, neg_neg])
              have hj2 : m + 2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ m + 1 + L := by omega
              have := hF i _ ((j : ℕ) - (m + 2)) (m + 2) le_rfl (by omega) (by omega) hR1
              have hjeq : (⟨m + 2 + ((j : ℕ) - (m + 2)), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
              rw [hjeq] at this
              exact hRmono _ _ _ _ this (by linarith)
            have hToS : ∀ i : Fin n, i ∉ B → R i sV (Real.log (5 / 2)) := by
              intro i hi
              have hi' : m ≤ (i : ℕ) := by rw [hBmem] at hi; omega
              by_cases his : (i : ℕ) = m
              · have : i = sV := Fin.ext his
                rw [this]; exact hRmono _ _ _ _ (hRbase _) hlog52
              by_cases hiv : (i : ℕ) = m + 1
              · have hc1 : α i sV = 2 / 5 := by
                  simp only [α, sV, Fin.val_mk, hiv]; simp
                have hR1 := hRext i i sV 0 (Real.log (5 / 2)) (hRbase i) hi
                  (by rw [hc1]; norm_num) (by rw [hc1, ← Real.log_inv]; norm_num)
                rw [zero_add] at hR1
                exact hR1
              · have h0 := hRbase i
                have : i = ⟨(i : ℕ), i.2⟩ := rfl
                rw [this] at h0
                exact hRmono _ _ _ _ (hchainS i 0 i i.2 h0 (by omega) (by omega)) hlog52
            refine ⟨fun _ => ⟨0, Finset.mem_univ _⟩, fun _ => ?_⟩
            simp only [Finset.card_univ, Fintype.card_fin, add_zero]
            refine ⟨hnpos, fun i _ hi j _ => ?_⟩
            have := hRdist _ _ _ (hS i _ (hToS i hi) j)
            refine this.trans (EReal.coe_le_coe_iff.2 ?_)
            rw [hD, ← Real.log_mul (by norm_num) (by positivity)]
            apply Real.log_le_log (by positivity)
            have : (n : ℝ) = 5 * (m : ℝ) + 2 := by rw [hn]; push_cast; ring
            rw [this]; linarith
          refine ⟨n, M, adj, hStd, hGD, rfl, rfl, rfl, rfl, rfl, hAss, hLD, ?_, ?_, ?_⟩
          · show 0 < B.card; omega
          · show mstar ≤ B.card; omega

          · intro hImp
            obtain ⟨Tstar, hT⟩ := hImp (1 / 4) (by norm_num)
            have hvB : vV ∉ M.B := fun h => by
              have := (hBmem vV).1 h; simp [vV] at this
            have hθv : M.θ vV = 3 / 5 := by show θ vV = 3 / 5; simp [θ, vV]
            let x1 : Fin n → Bool := fun i => decide ((i : ℕ) = m + 1)
            let F1 : ℝ → Sample n → ℝ := fun T ω =>
              if 5 / 6 < personalR M State.R x1 ω vV T then 1 else 0
            let F0 : ℝ → Sample n → ℝ := fun T ω =>
              if 1 / 2 < personalR M State.R (fun _ => false) ω vV T then 1 else 0
            have hF1m : ∀ T, Measurable (F1 T) := fun T =>
              Measurable.ite (measurableSet_lt measurable_const (hmeasP M State.R x1 vV T))
                measurable_const measurable_const
            have hF0m : ∀ T, Measurable (F0 T) := fun T =>
              Measurable.ite (measurableSet_lt measurable_const (hmeasP M State.R _ vV T))
                measurable_const measurable_const
            have hF1b : ∀ T ω, 0 ≤ F1 T ω ∧ F1 T ω ≤ 1 := fun T ω => by
              simp only [F1]; split_ifs <;> norm_num
            have hF0b : ∀ T ω, 0 ≤ F0 T ω ∧ F0 T ω ≤ 1 := fun T ω => by
              simp only [F0]; split_ifs <;> norm_num
            have hlimgen : ∀ (F : ℝ → Sample n → ℝ) (c : ℝ),
                (∀ T, Measurable (F T)) → (∀ T ω, 0 ≤ F T ω ∧ F T ω ≤ 1) →
                (∀ᵐ ω ∂(sampleMeasure M State.S), Tendsto (fun T => F T ω) atTop (𝓝 c)) →
                Tendsto (fun T => ∫ ω, F T ω ∂(sampleMeasure M State.S)) atTop (𝓝 c) := by
              intro F c hFm hFb hlim
              have := tendsto_integral_filter_of_dominated_convergence
                (μ := sampleMeasure M State.S) (fun _ => (1:ℝ))
                (Eventually.of_forall fun T => (hFm T).aestronglyMeasurable)
                (Eventually.of_forall fun T => ae_of_all _ fun ω => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hFb T ω).1]; exact (hFb T ω).2)
                (integrable_const 1) hlim
              simpa using this
            have hlim1 : Tendsto (fun T => ∫ ω, F1 T ω ∂(sampleMeasure M State.S)) atTop (𝓝 1) := by
              refine hlimgen F1 1 hF1m hF1b ?_
              filter_upwards [hpers0 M hStd hGD adj hAss State.S State.R (by decide) x1] with ω hω
              have h := hω vV hvB
              have e1 : influence M.B x1 vV * thetaVec M.B M.θ vV = 3 / 5 := by
                simp only [influence, thetaVec, hvB, if_false, hθv]
                simp [x1, vV]
              rw [e1, hθv] at h
              simp only [eq_self_iff_true, if_true] at h
              have h2 : Tendsto (fun T => personalR M State.R x1 ω vV T) atTop (𝓝 1) := by
                have := h.const_mul (5 / 3)
                convert this using 1
                · funext T; ring
                · norm_num
              have hev := h2.eventually (lt_mem_nhds (show (5 / 6 : ℝ) < 1 by norm_num))
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hev] with T hT
              simp only [F1, if_pos hT]
            have hlim0 : Tendsto (fun T => ∫ ω, F0 T ω ∂(sampleMeasure M State.S)) atTop (𝓝 0) := by
              refine hlimgen F0 0 hF0m hF0b ?_
              filter_upwards [hpers0 M hStd hGD adj hAss State.S State.R (by decide) (fun _ => false)]
                with ω hω
              have h := hω vV hvB
              have e1 : influence M.B (fun _ => false) vV * thetaVec M.B M.θ vV = 0 := by
                simp only [influence, thetaVec, hvB, if_false]
                simp
              rw [e1, hθv] at h
              simp only [eq_self_iff_true, if_true] at h
              have h2 : Tendsto (fun T => personalR M State.R (fun _ => false) ω vV T) atTop (𝓝 0) := by
                have := h.const_mul (5 / 3)
                convert this using 1
                · funext T; ring
                · norm_num
              have hev := h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hev] with T hT
              simp only [F0, if_neg (not_lt.2 hT.le)]
            obtain ⟨T, ⟨h1T, h0T⟩, hTT⟩ :=
              (((hlim1.eventually (lt_mem_nhds (show (9 / 10 : ℝ) < 1 by norm_num))).and
                (hlim0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)))).and
                (eventually_gt_atTop (max Tstar 0))).exists
            have hTpos : 0 < T := lt_of_le_of_lt (le_max_right _ _) hTT
            have hTgt : Tstar < T := lt_of_le_of_lt (le_max_left _ _) hTT
            -- deterministic belief facts in state S
            have hBUS : ∀ (pp : ℝ) (a b : ℕ), 0 < pp → pp < 1 →
                0 ≤ BUS pp (1 / 2) a b ∧ BUS pp (1 / 2) a b ≤ 1 := by
              intro pp a b h0 h1
              have h1' : 0 < 1 - pp := by linarith
              unfold BUS
              have hA : 0 < pp ^ a * (1 - pp) ^ b * (1 / 2) := by positivity
              have hB : 0 < pp ^ b * (1 - pp) ^ a * (1 - 1 / 2) := by
                have : (0 : ℝ) < 1 - 1 / 2 := by norm_num
                positivity
              exact ⟨div_nonneg hA.le (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
            have hpers01 : ∀ yh x ω (j : Fin n) t, 0 ≤ personalR M yh x ω j t ∧
                personalR M yh x ω j t ≤ 1 := by
              intro yh x ω j t
              have hpj := hStd.1 j
              have := hBUS (M.p j) (countAt M yh x ω j t State.S) (countAt M yh x ω j t State.R)
                (by linarith [hpj.1]) hpj.2
              unfold personalR
              have hq : M.q = 1 / 2 := rfl
              rw [hq]; constructor <;> linarith [this.1, this.2]
            have hrow_s : ∀ g : Fin n → ℝ, (∀ l : Fin n, (l : ℕ) < m → g l = 0) →
                ∑ l, M.α sV l * g l = g vV / 4 + g c1 / 4 := by
              intro g hg
              have e : ∀ l : Fin n, α sV l * g l = (if (l : ℕ) = m + 1 then g l / 4 else 0) +
                  (if (l : ℕ) = m + 2 then g l / 4 else 0) := by
                intro l
                simp only [α, sV, Fin.val_mk, if_true]
                by_cases h1 : (l : ℕ) < m
                · have e1 : (l : ℕ) ≠ m + 1 := by omega
                  have e2 : (l : ℕ) ≠ m + 2 := by omega
                  rw [hg l h1]; simp [e1, e2]
                · by_cases h2 : (l : ℕ) = m + 1
                  · have e2 : (l : ℕ) ≠ m + 2 := by omega
                    simp only [if_neg h1, if_pos h2, if_neg e2]; ring
                  · by_cases h3 : (l : ℕ) = m + 2
                    · simp only [if_neg h1, if_neg h2, if_pos h3]; ring
                    · simp only [if_neg h1, if_neg h2, if_neg h3]; ring
              show ∑ l, α sV l * g l = _
              rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, hptf (m + 1) (by omega),
                hptf (m + 2) (by omega)]
            have hrow_v : ∀ g : Fin n → ℝ, ∑ l, M.α vV l * g l = 2 / 5 * g sV := by
              intro g
              have e : ∀ l : Fin n, α vV l * g l = if (l : ℕ) = m then 2 / 5 * g l else 0 := by
                intro l
                have e1 : m + 1 ≠ m := by omega
                simp only [α, vV, Fin.val_mk, e1, if_false, if_true]
                split_ifs <;> ring
              show ∑ l, α vV l * g l = _
              rw [Finset.sum_congr rfl (fun l _ => e l), hptf m (by omega)]
            have hrow_c : ∀ (g : Fin n → ℝ) (i : Fin n), m + 2 ≤ (i : ℕ) →
                ∃ t : Fin n, (t : ℕ) ≠ m + 1 ∧ ∑ l, M.α i l * g l = g t := by
              intro g i hi
              have e1 : (i : ℕ) ≠ m := by omega
              have e2 : (i : ℕ) ≠ m + 1 := by omega
              by_cases hc : (i : ℕ) < m + 1 + L
              · refine ⟨⟨(i : ℕ) + 1, by omega⟩, by simp; omega, ?_⟩
                have e : ∀ l : Fin n, α i l * g l = if (l : ℕ) = (i : ℕ) + 1 then g l else 0 := by
                  intro l
                  have e3 : m + 2 ≤ (i : ℕ) ∧ (i : ℕ) < m + 1 + L := ⟨hi, hc⟩
                  simp only [α, e1, e2, e3, if_false, if_true, and_self]
                  split_ifs <;> ring
                show ∑ l, α i l * g l = _
                rw [Finset.sum_congr rfl (fun l _ => e l), hptf _ (by omega)]
              · refine ⟨sV, by simp [sV], ?_⟩
                have e : ∀ l : Fin n, α i l * g l = if (l : ℕ) = m then g l else 0 := by
                  intro l
                  have e3 : ¬ (m + 2 ≤ (i : ℕ) ∧ (i : ℕ) < m + 1 + L) := by omega
                  simp only [α, e1, e2, e3, if_false]
                  split_ifs <;> ring
                show ∑ l, α i l * g l = _
                rw [Finset.sum_congr rfl (fun l _ => e l), hptf _ (by omega)]
            have hrowhalf : ∀ g : Fin n → ℝ, (∀ l : Fin n, (l : ℕ) < m → g l = 0) →
                (∀ l : Fin n, g l ≤ 1 ∧ ((l : ℕ) ≠ m + 1 → g l ≤ 1 / 2)) →
                ∀ j : Fin n, ¬ (j : ℕ) < m → (j : ℕ) ≠ m + 1 → ∑ l, M.α j l * g l ≤ 1 / 2 := by
              intro g hg0 hb j hj1 hj2
              by_cases hjm : (j : ℕ) = m
              · have : j = sV := Fin.ext hjm
                subst this
                rw [hrow_s g hg0]
                have h1 := (hb vV).1
                have h2 := (hb c1).2 (by simp [c1])
                linarith
              · obtain ⟨t, ht, he⟩ := hrow_c g j (by omega)
                rw [he]; exact (hb t).2 ht
            have hθ0 : ∀ j : Fin n, (j : ℕ) ≠ m + 1 → M.θ j = 0 := fun j hj => by
              show θ j = 0; simp [θ, hj]
            have hgrid : ∀ yh x ω k (j : Fin n), 0 ≤ gridBeliefR M State.S yh x ω k j ∧
                gridBeliefR M State.S yh x ω k j ≤ 1 ∧
                ((j : ℕ) ≠ m + 1 → gridBeliefR M State.S yh x ω k j ≤ 1 / 2) ∧
                ((j : ℕ) < m → gridBeliefR M State.S yh x ω k j = 0) := by
              intro yh x ω k
              induction k with
              | zero =>
                intro j
                simp only [gridBeliefR]
                by_cases hj : j ∈ M.B
                · simp [hj, truth]
                · have : ¬ (j : ℕ) < m := fun h => hj ((hBmem j).2 h)
                  have hq : M.q = 1 / 2 := rfl
                  simp only [hj, if_false, priorOf, hq]
                  refine ⟨by norm_num, by norm_num, fun _ => by norm_num, fun h => absurd h this⟩
              | succ k ih =>
                intro j
                by_cases hj : j ∈ M.B
                · simp [gridBeliefR, hj, truth]
                · have hj' : ¬ (j : ℕ) < m := fun h => hj ((hBmem j).2 h)
                  simp only [gridBeliefR, hj, if_false]
                  have hP := hpers01 yh x ω j ((k + 1 : ℕ) : ℝ)
                  have hθj : 0 ≤ M.θ j := hStd.2.1 j hj
                  have hsum1 := hStd.2.2.2 j hj
                  have hsnn : 0 ≤ ∑ l, M.α j l * gridBeliefR M State.S yh x ω k l :=
                    Finset.sum_nonneg fun l _ => mul_nonneg (hStd.2.2.1 j hj l) (ih l).1
                  have hsle : ∑ l, M.α j l * gridBeliefR M State.S yh x ω k l ≤ ∑ l, M.α j l :=
                    Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (hStd.2.2.1 j hj l) (ih l).2.1
                  have hθP : M.θ j * personalR M yh x ω j ((k + 1 : ℕ) : ℝ) ≤ M.θ j :=
                    mul_le_of_le_one_right hθj hP.2
                  refine ⟨add_nonneg (mul_nonneg hθj hP.1) hsnn, by linarith, fun hjv => ?_,
                    fun h => absurd h hj'⟩
                  rw [hθ0 j hjv, zero_mul, zero_add]
                  exact hrowhalf _ (fun l hl => (ih l).2.2.2 hl) (fun l => ⟨(ih l).2.1, (ih l).2.2.1⟩)
                    j hj' hjv
            have hTnle : ¬ T ≤ 0 := not_le.2 hTpos
            have hbel_other : ∀ yh x ω (j : Fin n), j ∉ M.B → (j : ℕ) ≠ m + 1 →
                beliefR M State.S yh x ω T j ≤ 1 / 2 := by
              intro yh x ω j hj hjv
              have hj' : ¬ (j : ℕ) < m := fun h => hj ((hBmem j).2 h)
              unfold beliefR
              simp only [hj, hTnle, if_false]
              rw [hθ0 j hjv, zero_mul, zero_add]
              exact hrowhalf _ (fun l hl => (hgrid yh x ω _ l).2.2.2 hl)
                (fun l => ⟨(hgrid yh x ω _ l).2.1, (hgrid yh x ω _ l).2.2.1⟩) j hj' hjv
            have hbel_v : ∀ yh x ω, beliefR M State.S yh x ω T vV =
                3 / 5 * personalR M yh x ω vV T + 2 / 5 * gridBeliefR M State.S yh x ω (⌈T⌉₊ - 1) sV := by
              intro yh x ω
              unfold beliefR
              simp only [hvB, hTnle, if_false]
              rw [hθv, hrow_v]
            have hsV1 : (sV : ℕ) ≠ m + 1 := by simp [sV]
            let σD : DeGrootStrategy n := fun _ π => if 1 / 2 < π then 1 else 0
            have hBR : IsDeGrootBestResponse M σD := by
              intro i _ π
              have hb : (1 - M.b) / 2 = 1 / 2 := by show (1 - (0 : ℝ)) / 2 = 1 / 2; norm_num
              rw [hb]
              refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
              · simp only [σD]; split_ifs <;> norm_num
              · simp only [σD]; split_ifs <;> norm_num
              · show (if 1 / 2 < π then (1 : ℝ) else 0) = 1
                rw [if_pos h]
              · show (if 1 / 2 < π then (1 : ℝ) else 0) = 0
                rw [if_neg (not_lt.mpr h.le)]
            have hmax : ∀ y : State, ∃ a : State × (Fin n → Bool), ∀ a' : State × (Fin n → Bool),
                principalPayoff M T σD y a'.1 a'.2 ≤ principalPayoff M T σD y a.1 a.2 := by
              intro y
              obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
                (fun a : State × (Fin n → Bool) => principalPayoff M T σD y a.1 a.2)
                Finset.univ_nonempty
              exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩
            choose A hA using hmax
            let σP : PrincipalStrategy n := fun y => PMF.pure (A y)
            have hEq : IsEquilibrium M T σP σD := by
              refine ⟨hBR, fun y a ha a' => ?_⟩
              have : a = A y := by
                by_contra hne
                exact ha (by simp [σP, PMF.pure_apply, hne])
              subst this
              exact hA y a'
            have hbound := hT T hTgt σP σD hEq
            have hcl0 : ∀ r : Fin n → ℝ, countLaw r 0 = ∏ i, (1 - r i) := by
              intro r
              have : (Finset.univ.filter fun A : Finset (Fin n) => A.card = 0) = {∅} := by
                ext A; simp [Finset.card_eq_zero]
              simp only [countLaw, this, Finset.sum_singleton, Finset.prod_empty, one_mul,
                Finset.compl_empty]
            have hgiven : ∀ y, manipLawGiven M T σP σD y 0 =
                ∫ ω, ∏ i, (1 - manipProb M T σD y (A y).1 (A y).2 ω i) ∂(sampleMeasure M y) := by
              intro y
              unfold manipLawGiven
              rw [Finset.sum_eq_single (A y)]
              · simp [σP, hcl0]
              · intro b _ hb; simp [σP, PMF.pure_apply, hb]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hmp01 : ∀ y yh x ω i, 0 ≤ manipProb M T σD y yh x ω i ∧
                manipProb M T σD y yh x ω i ≤ 1 := by
              intro y yh x ω i
              unfold manipProb
              split_ifs
              · exact ⟨le_rfl, zero_le_one⟩
              all_goals
                refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
                simp only [σD]; split_ifs <;> norm_num
            have hprod01 : ∀ y yh x ω, 0 ≤ ∏ i, (1 - manipProb M T σD y yh x ω i) ∧
                ∏ i, (1 - manipProb M T σD y yh x ω i) ≤ 1 := by
              intro y yh x ω
              refine ⟨Finset.prod_nonneg fun i _ => by linarith [(hmp01 y yh x ω i).2],
                Finset.prod_le_one (fun i _ => by linarith [(hmp01 y yh x ω i).2])
                  (fun i _ => by linarith [(hmp01 y yh x ω i).1])⟩
            have hRle : manipLawGiven M T σP σD State.R 0 ≤ 1 := by
              rw [hgiven]
              have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := sampleMeasure M State.R) (C := 1)
                (f := fun ω => ∏ i, (1 - manipProb M T σD State.R (A State.R).1
                  (A State.R).2 ω i))
                (Filter.Eventually.of_forall fun ω => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hprod01 _ _ _ ω).1]; exact (hprod01 _ _ _ ω).2)
              simp only [MeasureTheory.probReal_univ, mul_one, Real.norm_eq_abs] at this
              exact (le_abs_self _).trans this
            have hlaw : manipLaw M T σP σD 0 = 1 / 2 * manipLawGiven M T σP σD State.S 0
                + 1 / 2 * manipLawGiven M T σP σD State.R 0 := by
              unfold manipLaw
              rw [show (Finset.univ : Finset State) = {State.S, State.R} from rfl,
                Finset.sum_pair (by decide)]
              simp only [priorOf, if_true]
              have hq : M.q = 1 / 2 := rfl
              simp [hq]; norm_num
            have hLS : 1 / 2 ≤ ∫ ω, ∏ i, (1 - manipProb M T σD State.S
                (A State.S).1 (A State.S).2 ω i) ∂(sampleMeasure M State.S) := by
              rw [← hgiven]
              rw [hlaw] at hbound
              linarith
            -- the payoff in state S is the expected action of v minus the cost
            have hpay : ∀ yh x, principalPayoff M T σD State.S yh x =
                ∫ ω, σD vV (beliefR M State.S yh x ω T vV) ∂(sampleMeasure M State.S) -
                  1 / 4 * ((Finset.univ.filter fun i => x i = true).card : ℝ) := by
              intro yh x
              unfold principalPayoff
              have hsum : ∑ i ∈ Finset.univ.filter (· ∉ M.B),
                  ∫ ω, σD i (beliefR M State.S yh x ω T i) ∂(sampleMeasure M State.S) =
                  ∫ ω, σD vV (beliefR M State.S yh x ω T vV) ∂(sampleMeasure M State.S) := by
                refine Finset.sum_eq_single_of_mem vV (by simp [hvB]) (fun j hj hjv => ?_)
                have hjB : j ∉ M.B := (Finset.mem_filter.1 hj).2
                have hjv' : (j : ℕ) ≠ m + 1 := fun h => hjv (Fin.ext h)
                have : ∀ ω, σD j (beliefR M State.S yh x ω T j) = 0 := fun ω => by
                  show (if 1 / 2 < beliefR M State.S yh x ω T j then (1 : ℝ) else 0) = 0
                  rw [if_neg (not_lt.2 (hbel_other yh x ω j hjB hjv'))]
                simp only [this, integral_zero]
              rw [hsum, if_neg (by decide)]
              have : M.ε = 1 / 4 := rfl
              rw [this]; ring
            have hcard1 : ((Finset.univ.filter fun i => x1 i = true).card : ℝ) = 1 := by
              have : (Finset.univ.filter fun i : Fin n => x1 i = true) = {vV} := by
                ext i; simp [x1, vV, Fin.ext_iff]
              rw [this, Finset.card_singleton]; norm_num
            have hAopt := hA State.S (State.R, x1)
            rw [hpay, hpay, hcard1] at hAopt
            have hcardA : (0 : ℝ) ≤ ((Finset.univ.filter fun i => (A State.S).2 i = true).card : ℝ) :=
              Nat.cast_nonneg _
            have hσm : ∀ yh x, Measurable fun ω => σD vV (beliefR M State.S yh x ω T vV) := by
              intro yh x
              show Measurable fun ω => if 1 / 2 < beliefR M State.S yh x ω T vV then (1 : ℝ) else 0
              exact Measurable.ite (measurableSet_lt measurable_const (hmeasB M State.S yh x T vV))
                measurable_const measurable_const
            have hσb : ∀ yh x ω, 0 ≤ σD vV (beliefR M State.S yh x ω T vV) ∧
                σD vV (beliefR M State.S yh x ω T vV) ≤ 1 := by
              intro yh x ω
              show 0 ≤ (if 1 / 2 < beliefR M State.S yh x ω T vV then (1 : ℝ) else 0) ∧
                (if 1 / 2 < beliefR M State.S yh x ω T vV then (1 : ℝ) else 0) ≤ 1
              split_ifs <;> norm_num
            have hint : ∀ (f : Sample n → ℝ), Measurable f → (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) →
                Integrable f (sampleMeasure M State.S) := by
              intro f hf hb
              refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2
            -- F1 ≤ action of v under (R, x1)
            have hF3 : ∫ ω, F1 T ω ∂(sampleMeasure M State.S) ≤
                ∫ ω, σD vV (beliefR M State.S State.R x1 ω T vV) ∂(sampleMeasure M State.S) := by
              refine integral_mono (hint _ (hF1m T) (hF1b T)) (hint _ (hσm _ _) (hσb _ _)) fun ω => ?_
              show (if 5 / 6 < personalR M State.R x1 ω vV T then (1 : ℝ) else 0) ≤
                (if 1 / 2 < beliefR M State.S State.R x1 ω T vV then (1 : ℝ) else 0)
              by_cases h : 5 / 6 < personalR M State.R x1 ω vV T
              · have hg := (hgrid State.R x1 ω (⌈T⌉₊ - 1) sV).1
                have : 1 / 2 < beliefR M State.S State.R x1 ω T vV := by
                  rw [hbel_v]; linarith
                rw [if_pos h, if_pos this]
              · rw [if_neg h]; split_ifs <;> norm_num
            have hprod_le : ∀ ω, ∏ i, (1 - manipProb M T σD State.S (A State.S).1 (A State.S).2 ω i) ≤
                1 - σD vV (beliefR M State.S (A State.S).1 (A State.S).2 ω T vV) + F0 T ω := by
              intro ω
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vV)]
              have hrest : ∏ i ∈ Finset.univ.erase vV,
                  (1 - manipProb M T σD State.S (A State.S).1 (A State.S).2 ω i) ≤ 1 :=
                Finset.prod_le_one
                  (fun i _ => by linarith [(hmp01 State.S (A State.S).1 (A State.S).2 ω i).2])
                  (fun i _ => by linarith [(hmp01 State.S (A State.S).1 (A State.S).2 ω i).1])
              have h1r : 0 ≤ 1 - manipProb M T σD State.S (A State.S).1 (A State.S).2 ω vV := by
                linarith [(hmp01 State.S (A State.S).1 (A State.S).2 ω vV).2]
              have hrv : σD vV (beliefR M State.S (A State.S).1 (A State.S).2 ω T vV) -
                  σD vV (beliefR M State.S (A State.S).1 (fun _ => false) ω T vV) ≤
                  manipProb M T σD State.S (A State.S).1 (A State.S).2 ω vV := by
                unfold manipProb
                rw [if_neg hvB]
                simp only []
                rw [if_neg (by decide)]
                exact le_max_right _ _
              have hF2 : σD vV (beliefR M State.S (A State.S).1 (fun _ => false) ω T vV) ≤ F0 T ω := by
                have hpe : personalR M (A State.S).1 (fun _ => false) ω vV T =
                    personalR M State.R (fun _ => false) ω vV T := by
                  simp [personalR, countAt]
                show (if 1 / 2 < beliefR M State.S (A State.S).1 (fun _ => false) ω T vV then (1 : ℝ)
                  else 0) ≤ (if 1 / 2 < personalR M State.R (fun _ => false) ω vV T then 1 else 0)
                by_cases h : 1 / 2 < beliefR M State.S (A State.S).1 (fun _ => false) ω T vV
                · have hg := (hgrid (A State.S).1 (fun _ => false) ω (⌈T⌉₊ - 1) sV).2.2.1 hsV1
                  rw [hbel_v, hpe] at h
                  have : 1 / 2 < personalR M State.R (fun _ => false) ω vV T := by linarith
                  rw [if_pos this]; split_ifs <;> norm_num
                · rw [if_neg h]; split_ifs <;> norm_num
              calc (1 - manipProb M T σD State.S (A State.S).1 (A State.S).2 ω vV) *
                    ∏ i ∈ Finset.univ.erase vV,
                      (1 - manipProb M T σD State.S (A State.S).1 (A State.S).2 ω i)
                  ≤ (1 - manipProb M T σD State.S (A State.S).1 (A State.S).2 ω vV) * 1 :=
                    mul_le_mul_of_nonneg_left hrest h1r
                _ ≤ _ := by linarith
            have hgAint := hint _ (hσm (A State.S).1 (A State.S).2) (hσb _ _)
            have hF0int := hint _ (hF0m T) (hF0b T)
            have h1int : Integrable (fun ω => 1 - σD vV (beliefR M State.S (A State.S).1 (A State.S).2 ω T vV))
                (sampleMeasure M State.S) := (integrable_const 1).sub hgAint
            have hI : ∫ ω, ∏ i, (1 - manipProb M T σD State.S (A State.S).1 (A State.S).2 ω i)
                ∂(sampleMeasure M State.S) ≤
                ∫ ω, (1 - σD vV (beliefR M State.S (A State.S).1 (A State.S).2 ω T vV) + F0 T ω)
                ∂(sampleMeasure M State.S) :=
              integral_mono_of_nonneg (ae_of_all _ fun ω => (hprod01 _ _ _ ω).1)
                (h1int.add hF0int) (ae_of_all _ hprod_le)
            rw [integral_add h1int hF0int,
              integral_sub (integrable_const 1) hgAint] at hI
            simp only [integral_const, MeasureTheory.probReal_univ, smul_eq_mul, mul_one] at hI
            linarith

          )
