-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:14.221503+00:00
-- url     : https://prove2.me/submissions/c7684891-ccd3-4dd0-9b0b-1a74beeb1563

import Mathlib
import Definitions.hex_90.hex_14.Def_ArapostathisAC_CanonicalTriplet_CMP
import Definitions.hex_b6.hex_06.Def_ArapostathisAC_VanishingDiscount_Supplement_BorelCriteria
import Definitions.hex_5f.hex_f6.Def_ArapostathisAC_VanishingDiscount_Supplement_BorelOptimality

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal
open ArapostathisAC.CanonicalTriplet

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 6.1 (pp. 315–316), on Borel spaces under the standing Assumptions 2.1–2.3 of §2.4
(p. 288, assumed throughout the paper). Let `(ρ, h)` solve the ACOE (6.1) and suppose that,
for every Markov randomized policy `π ∈ Π_M` and every `x`, `h(X_t)` is integrable and
`E^π_x[h(X_t)/t] → 0` (6.2). Then
(i) for every `π ∈ Π_M` and `x`, `limsup_n (1/(n+1)) E^π_x[∑_{t=0}^n ρ(X_t)] ≤ J(x, π)` (6.3),
with equality when `π = f ∈ Π_SD` attains the infimum in (6.1) at every state;
(ii) if `ρ ≡ ρ*` is constant, then `J*(x) = ρ*` for every `x`, and every `f ∈ Π_SD` attaining the
infimum in (6.1) is average optimal. Expectations of `∑ ρ(X_t)` are extended integrals in
`EReal`. -/
theorem solution {S A : Type*} [TopologicalSpace S] [MetrizableSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S]
    [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A] [MeasurableSpace A]
    [BorelSpace A] [StandardBorelSpace A]
    (M : BorelCMP S A) (h22 : Assumption22 M) (h23 : Assumption23 M)
    (ρ h : S → ℝ) (hACOE : BorelACOE M ρ h)
    (h62 : ∀ π : MarkovPolicy M, ∀ x : S,
      (∀ t : ℕ, Integrable (fun ω : ℕ → S × A => h (ω t).1) (pathMeasure M π.toPolicy x)) ∧
      Tendsto (fun t : ℕ => ∫ ω, h (ω t).1 / (t : ℝ) ∂(pathMeasure M π.toPolicy x)) atTop
        (𝓝 0)) :
    (∀ π : MarkovPolicy M, ∀ x : S,
      limsup (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : EReal) *
          extIntegral (pathMeasure M π.toPolicy x)
            (fun ω => ((∑ t ∈ Finset.range (n + 1), ρ (ω t).1 : ℝ) : EReal))) atTop ≤
        (avgCost M π.toPolicy x : EReal)) ∧
    (∀ f : StationaryPolicy M, AttainsACOE M ρ h f → ∀ x : S,
      limsup (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : EReal) *
          extIntegral (pathMeasure M f.toPolicy x)
            (fun ω => ((∑ t ∈ Finset.range (n + 1), ρ (ω t).1 : ℝ) : EReal))) atTop =
        (avgCost M f.toPolicy x : EReal)) ∧
    (∀ ρs : ℝ, (∀ x, ρ x = ρs) →
      (∀ x, (optAvg M x : EReal) = (ρs : EReal)) ∧
      ∀ f : StationaryPolicy M, AttainsACOE M ρ h f → IsAvgOptimal M f) := by
        set_option maxHeartbeats 10000000 in
        set_option maxRecDepth 2000 in
        set_option backward.isDefEq.respectTransparency false in
        set_option backward.isDefEq.respectTransparency.types false in
        exact (by
          classical
          cases isEmpty_or_nonempty S with
          | inl hS =>
            let := hS
            exact ⟨fun _ x => isEmptyElim x, fun _ _ x => isEmptyElim x,
              fun _ _ => ⟨fun x => isEmptyElim x, fun _ _ x => isEmptyElim x⟩⟩
          | inr hS =>
            let := hS
            let : Nonempty A := ⟨(M.U_nonempty (Classical.arbitrary S)).choose⟩
            let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
            let : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
            have hρ : Measurable ρ := hACOE.1
            have hh : Measurable h := hACOE.2.1
            have hInt : ∀ x, ∀ a ∈ M.U x, Integrable h (M.P (x, a)) :=
              fun x => (hACOE.2.2 x).1
            have hBell : ∀ x, ∀ a ∈ M.U x,
                ρ x + h x ≤ M.c (x, a) + ∫ y, h y ∂(M.P (x, a)) := by
              intro x a ha
              exact (hACOE.2.2 x).2.1 ⟨a, ha, rfl⟩
            have hApprox : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ a ∈ M.U x,
                M.c (x, a) + ∫ y, h y ∂(M.P (x, a)) < ρ x + h x + ε := by
              intro x ε hε
              have hnot : ¬ ρ x + h x + ε ∈ lowerBounds
                  ((fun a => M.c (x, a) + ∫ y, h y ∂(M.P (x, a))) '' M.U x) := by
                intro hle
                have := (hACOE.2.2 x).2.2 hle
                linarith
              simp only [mem_lowerBounds, Set.forall_mem_image, not_forall, not_le] at hnot
              rcases hnot with ⟨a, ha, hlt⟩
              exact ⟨a, ha, hlt⟩
            have hHitClosed : ∀ (a : A) (r : ℝ),
                IsClosed {x : S | ∃ b ∈ M.U x, b ∈ Metric.closedBall a r} := by
              intro a r
              apply isOpen_compl_iff.mp
              rw [isOpen_iff_mem_nhds]
              intro x hx
              have hsub : M.U x ⊆ (Metric.closedBall a r)ᶜ := by
                intro b hb hball
                exact hx ⟨b, hb, hball⟩
              filter_upwards [h23.1 x _ Metric.isClosed_closedBall.isOpen_compl hsub] with y hy
              rintro ⟨b, hb, hball⟩
              exact hy hb hball
            have hHitOpen : ∀ (a : A) (r : ℝ),
                MeasurableSet {x : S | ∃ b ∈ M.U x, dist b a < r} := by
              intro a r
              have heq : {x : S | ∃ b ∈ M.U x, dist b a < r} =
                  ⋃ q : ℚ, {x : S | (q : ℝ) < r ∧
                    ∃ b ∈ M.U x, b ∈ Metric.closedBall a (q : ℝ)} := by
                ext x
                simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
                constructor
                · rintro ⟨b, hb, hbr⟩
                  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hbr
                  exact ⟨q, hqr, b, hb, hq.le⟩
                · rintro ⟨q, hqr, b, hb, hbq⟩
                  exact ⟨b, hb, lt_of_le_of_lt hbq hqr⟩
              rw [heq]
              apply MeasurableSet.iUnion
              intro q
              by_cases hq : (q : ℝ) < r
              · simpa only [hq, true_and] using (hHitClosed a q).measurableSet
              · simp only [hq, false_and, Set.ofPred_false, MeasurableSet.empty]
            have hSelector : Nonempty (StationaryPolicy M) := by
              let d : ℕ → A := denseSeq A
              have hd : DenseRange d := denseRange_denseSeq A
              let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
              have hr : ∀ n, 0 < r n := fun n => pow_pos (by norm_num) n
              let T (n : ℕ) := {g : S → A // Measurable g ∧
                ∀ x, ∃ b ∈ M.U x, dist b (g x) < r n}
              have hstart : Nonempty (T 0) := by
                have hex : ∀ x, ∃ k, ∃ b ∈ M.U x, dist b (d k) < r 0 := by
                  intro x
                  obtain ⟨b, hb⟩ := M.U_nonempty x
                  obtain ⟨k, hk⟩ := hd.exists_dist_lt b (hr 0)
                  exact ⟨k, b, hb, by simpa only [dist_comm] using hk⟩
                refine ⟨⟨fun x => d (Nat.find (hex x)), ?_, ?_⟩⟩
                · exact (measurable_of_countable d).comp
                    (measurable_find hex (fun k => hHitOpen (d k) (r 0)))
                · intro x
                  exact Nat.find_spec (hex x)
              have hstep : ∀ n (g : T n), ∃ g' : T (n + 1),
                  ∀ x, dist (g'.1 x) (g.1 x) < 2 * r n := by
                intro n g
                let p : S → ℕ → Prop := fun x k =>
                  (∃ b ∈ M.U x, dist b (d k) < r (n + 1)) ∧
                  dist (d k) (g.1 x) < r n + r (n + 1)
                have hex : ∀ x, ∃ k, p x k := by
                  intro x
                  obtain ⟨b, hb, hbg⟩ := g.2.2 x
                  obtain ⟨k, hk⟩ := hd.exists_dist_lt b (hr (n + 1))
                  have hbk : dist b (d k) < r (n + 1) := by simpa [dist_comm] using hk
                  refine ⟨k, ⟨b, hb, hbk⟩, ?_⟩
                  calc
                    dist (d k) (g.1 x) ≤ dist (d k) b + dist b (g.1 x) := dist_triangle _ _ _
                    _ < r (n + 1) + r n := add_lt_add (by simpa [dist_comm] using hk) hbg
                    _ = r n + r (n + 1) := add_comm _ _
                have hp : ∀ k, MeasurableSet {x | p x k} := by
                  intro k
                  exact (hHitOpen (d k) (r (n + 1))).inter
                    (measurableSet_lt (measurable_const.dist g.2.1) measurable_const)
                refine ⟨⟨fun x => d (Nat.find (hex x)),
                  (measurable_of_countable d).comp (measurable_find hex hp),
                  fun x => (Nat.find_spec (hex x)).1⟩, ?_⟩
                intro x
                have hk := (Nat.find_spec (hex x)).2
                have hrn : r (n + 1) = r n / 2 := by simp [r, pow_succ]; ring
                dsimp only
                dsimp [p] at hk
                linarith [hr n]
              obtain ⟨F, hF⟩ : ∃ F : (n : ℕ) → T n, ∀ n x,
                  dist ((F (n + 1)).1 x) ((F n).1 x) ≤ 2 * (1 / 2 : ℝ) ^ n := by
                let F : (n : ℕ) → T n := Nat.rec hstart.some
                  (fun n g => (hstep n g).choose)
                exact ⟨F, fun n x => ((hstep n (F n)).choose_spec x).le⟩
              have hC : ∀ x, CauchySeq (fun n => (F n).1 x) := by
                intro x
                exact cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num)
                  (fun n => by rw [dist_comm]; exact hF n x)
              have hlim : ∀ x, ∃ a ∈ M.U x,
                  Tendsto (fun n => (F n).1 x) atTop (𝓝 a) := by
                intro x
                choose b hb hdist using (fun n => (F n).2.2 x)
                obtain ⟨a, ha, φ, hφ, hφlim⟩ := (M.U_compact x).tendsto_subseq hb
                have hzero : Tendsto (fun n => dist (b n) ((F n).1 x)) atTop (𝓝 0) := by
                  apply squeeze_zero (fun n => dist_nonneg) (fun n => (hdist n).le)
                  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
                have hsub : Tendsto (fun n => (F (φ n)).1 x) atTop (𝓝 a) :=
                  hφlim.congr_dist (hzero.comp hφ.tendsto_atTop)
                exact ⟨a, ha, tendsto_nhds_of_cauchySeq_of_subseq (hC x) hφ.tendsto_atTop hsub⟩
              choose f hf hflim using hlim
              exact ⟨⟨f, measurable_of_tendsto_metrizable (fun n => (F n).2.1)
                (tendsto_pi_nhds.2 hflim), hf⟩⟩
            have hAECode : ∀ (g : (ℕ → ℕ) → S), Continuous g → Function.Surjective g →
                ∀ (μ : Measure S), IsFiniteMeasure μ →
                ∃ z : S → (ℕ → ℕ), Measurable z ∧ ∀ᵐ x ∂μ, g (z x) = x := by
              intro g hg hgs μ hμ
              let := hμ
              let : MeasurableSpace (List ℕ) := ⊤
              let : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩
              let C : List ℕ → Set (ℕ → ℕ) := fun s =>
                {z | List.ofFn (fun i : Fin s.length => z i) = s}
              let E : List ℕ → Set S := fun s => g '' C s
              let H : List ℕ → Set S := fun s => toMeasurable μ (E s) ∩ closure (E s)
              have hHm : ∀ s, MeasurableSet (H s) := fun s =>
                (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
              have hEH : ∀ s, E s ⊆ H s := fun s x hx =>
                ⟨subset_toMeasurable μ _ hx, subset_closure hx⟩
              have hChild : ∀ s, E s ⊆ ⋃ k : ℕ, E (s ++ [k]) := by
                intro s y hy
                rcases hy with ⟨z, hz, rfl⟩
                refine Set.mem_iUnion.2 ⟨z s.length, z, ?_, rfl⟩
                change List.ofFn (fun i : Fin (s ++ [z s.length]).length => z i) = _
                simpa only [List.length_append, List.length_singleton, List.ofFn_succ',
                  Fin.val_castSucc, Fin.val_last, Fin.val_cast, List.concat_eq_append] using
                  congrArg (fun t => t ++ [z s.length]) hz
              have hBad : ∀ s, μ (H s \ ⋃ k : ℕ, H (s ++ [k])) = 0 := by
                intro s
                let U := ⋃ k : ℕ, H (s ++ [k])
                have hUm : MeasurableSet U := MeasurableSet.iUnion (fun k => hHm _)
                have hsub : E s ⊆ U := fun y hy => by
                  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hChild s hy)
                  exact Set.mem_iUnion.2 ⟨k, hEH _ hk⟩
                have hempty : E s ∩ Uᶜ = ∅ := by
                  apply Set.eq_empty_iff_forall_notMem.2
                  intro y hy
                  exact hy.2 (hsub hy.1)
                have heq := Measure.measure_inter_eq_of_measure_eq hUm.compl
                  (measure_toMeasurable (E s)).symm (subset_toMeasurable μ (E s))
                  (measure_ne_top μ (E s))
                rw [hempty, measure_empty] at heq
                apply measure_mono_null (t := toMeasurable μ (E s) ∩ Uᶜ) _ heq.symm
                intro y hy
                exact ⟨hy.1.1, hy.2⟩
              have hgood : ∀ᵐ y ∂μ, ∀ s : List ℕ,
                  y ∈ H s → ∃ k : ℕ, y ∈ H (s ++ [k]) := by
                rw [ae_all_iff]
                intro s
                rw [ae_iff]
                change μ {y | ¬ (y ∈ H s → ∃ k : ℕ, y ∈ H (s ++ [k]))} = 0
                have heq : {y | ¬ (y ∈ H s → ∃ k : ℕ, y ∈ H (s ++ [k]))} =
                    H s \ ⋃ k : ℕ, H (s ++ [k]) := by
                  ext y
                  simp
                rw [heq]
                exact hBad s
              obtain ⟨q, hqm, hq⟩ : ∃ q : List ℕ → S → ℕ,
                  (∀ s, Measurable (q s)) ∧ ∀ s y,
                  (∃ j : ℕ, y ∈ H (s ++ [j])) → y ∈ H (s ++ [q s y]) := by
                let p : List ℕ → S → ℕ → Prop := fun s y k =>
                  y ∈ H (s ++ [k]) ∨ ¬ ∃ j : ℕ, y ∈ H (s ++ [j])
                have hpEx : ∀ s y, ∃ k, p s y k := by
                  intro s y
                  by_cases hy : ∃ k : ℕ, y ∈ H (s ++ [k])
                  · exact ⟨hy.choose, Or.inl hy.choose_spec⟩
                  · exact ⟨0, Or.inr hy⟩
                let q : List ℕ → S → ℕ := fun s y => Nat.find (hpEx s y)
                have hqm : ∀ s, Measurable (q s) := by
                  intro s
                  apply measurable_find (hpEx s)
                  intro k
                  have heq : {x | p s x k} = H (s ++ [k]) ∪ (⋃ j : ℕ, H (s ++ [j]))ᶜ := by
                    ext x
                    simp [p]
                  rw [heq]
                  exact (hHm (s ++ [k])).union
                    (MeasurableSet.iUnion (fun j => hHm (s ++ [j]))).compl
                have hq : ∀ s y, (∃ j : ℕ, y ∈ H (s ++ [j])) → y ∈ H (s ++ [q s y]) := by
                  intro s y hy
                  exact (Nat.find_spec (hpEx s y)).resolve_right (not_not_intro hy)
                exact ⟨q, hqm, hq⟩
              obtain ⟨F, hFzero, hFsucc⟩ : ∃ F : ℕ → S → List ℕ,
                  (∀ y, F 0 y = []) ∧ ∀ n y, F (n + 1) y = F n y ++ [q (F n y) y] := by
                exact ⟨fun n => Nat.rec (fun _ => []) (fun _ f y => f y ++ [q (f y) y]) n,
                  fun _ => rfl, fun _ _ => rfl⟩
              have hFm : ∀ n, Measurable (F n) := by
                intro n
                induction n with
                | zero => simpa only [funext hFzero] using (measurable_const : Measurable (fun _ : S => ([] : List ℕ)))
                | succ n ih =>
                  have hqu : Measurable (fun v : List ℕ × S => q v.1 v.2) :=
                    measurable_from_prod_countable_right hqm
                  have hqn : Measurable (fun y => q (F n y) y) :=
                    hqu.comp (ih.prodMk measurable_id)
                  simpa only [funext (hFsucc n), Function.comp_def] using
                    (measurable_of_countable (fun v : List ℕ × ℕ => v.1 ++ [v.2])).comp
                      (ih.prodMk hqn)
              let z : S → ℕ → ℕ := fun y n => q (F n y) y
              have hzm : Measurable z := by
                apply measurable_pi_lambda
                intro n
                have hqu : Measurable (fun v : List ℕ × S => q v.1 v.2) :=
                  measurable_from_prod_countable_right (fun s => hqm s)
                exact hqu.comp ((hFm n).prodMk measurable_id)
              have hprefix : ∀ n y, F n y = List.ofFn (fun i : Fin n => z y i) := by
                intro n y
                induction n with
                | zero => simpa only [List.ofFn_zero] using hFzero y
                | succ n ih =>
                  rw [hFsucc n y]
                  change F n y ++ [z y n] = _
                  rw [List.ofFn_succ']
                  simpa only [Fin.val_castSucc, Fin.val_last, List.concat_eq_append] using
                    congrArg (fun t => t ++ [z y n]) ih
              refine ⟨z, hzm, ?_⟩
              filter_upwards [hgood] with y hy
              have hFy : ∀ n, y ∈ H (F n y) := by
                intro n
                induction n with
                | zero =>
                  obtain ⟨w, hw⟩ := hgs y
                  rw [hFzero]
                  apply hEH []
                  exact ⟨w, by simp [C], hw⟩
                | succ n ih =>
                  rw [hFsucc]
                  exact hq _ _ (hy _ ih)
              have hcl : ∀ n, y ∈ closure (E (F n y)) := fun n => (hFy n).2
              have hmatch : ∀ n w, w ∈ C (F n y) → ∀ i < n, w i = z y i := by
                intro n w hw i hi
                change List.ofFn (fun j : Fin (F n y).length => w j) = F n y at hw
                rw [hprefix n y] at hw
                simp only [List.length_ofFn] at hw
                exact congrFun (List.ofFn_inj.1 hw) ⟨i, hi⟩
              have hex : ∀ n : ℕ, ∃ w ∈ C (F n y),
                  dist y (g w) < 1 / ((n : ℝ) + 1) := by
                intro n
                obtain ⟨v, hv, hvy⟩ := Metric.mem_closure_iff.1 (hcl n)
                  (1 / ((n : ℝ) + 1)) (by positivity)
                rcases hv with ⟨w, hw, rfl⟩
                exact ⟨w, hw, hvy⟩
              choose w hw hwd using hex
              have hwl : Tendsto w atTop (𝓝 (z y)) := by
                apply tendsto_pi_nhds.2
                intro i
                apply tendsto_const_nhds.congr'
                filter_upwards [eventually_gt_atTop i] with n hn
                exact (hmatch n (w n) (hw n) i hn).symm
              have hgy : Tendsto (fun n => g (w n)) atTop (𝓝 y) := by
                apply tendsto_iff_dist_tendsto_zero.2
                apply squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1))
                  (fun n => dist_nonneg) (fun n => by simpa only [dist_comm] using (hwd n).le)
                exact tendsto_one_div_add_atTop_nhds_zero_nat
              exact tendsto_nhds_unique (hg.continuousAt.tendsto.comp hwl) hgy
            have hAESelect : ∀ (R : Set (S × A)), MeasurableSet R → R ⊆ graphK M →
                (∀ x, ∃ a, (x, a) ∈ R) → ∀ (μ : Measure S), IsFiniteMeasure μ →
                ∃ f : StationaryPolicy M, ∀ᵐ x ∂μ, (x, f.1 x) ∈ R := by
              intro R hR hRK hfull μ hμ
              have hAn : AnalyticSet R := by
                simpa only [Set.image_id] using hR.analyticSet_image (f := id) measurable_id
              rw [AnalyticSet] at hAn
              rcases hAn with hEmpty | ⟨G, hG, hGrange⟩
              · obtain ⟨a, ha⟩ := hfull (Classical.arbitrary S)
                simpa [hEmpty] using ha
              have hGr : ∀ w, G w ∈ R := fun w => hGrange ▸ Set.mem_range_self w
              have hsurj : Function.Surjective (fun w => (G w).1) := by
                intro x
                obtain ⟨a, ha⟩ := hfull x
                rw [← hGrange] at ha
                obtain ⟨w, hw⟩ := ha
                exact ⟨w, congrArg Prod.fst hw⟩
              obtain ⟨z, hzm, hze⟩ := hAECode (fun w => (G w).1)
                (continuous_fst.comp hG) hsurj μ hμ
              let q : S → A := fun x => (G (z x)).2
              let B : Set S := {x | (G (z x)).1 = x}
              have hBm : MeasurableSet B :=
                measurableSet_eq_fun ((hG.measurable.comp hzm).fst) measurable_id
              let f₀ : StationaryPolicy M := hSelector.some
              let f : S → A := B.piecewise q f₀.1
              have hfm : Measurable f :=
                Measurable.piecewise hBm ((hG.measurable.comp hzm).snd) f₀.2.1
              have hfa : ∀ x, f x ∈ M.U x := by
                intro x
                by_cases hx : x ∈ B
                · have hxx : (x, q x) ∈ R := by
                    change (G (z x)).1 = x at hx
                    have heq : (x, q x) = G (z x) := Prod.ext hx.symm rfl
                    rw [heq]
                    exact hGr (z x)
                  change B.piecewise q f₀.1 x ∈ M.U x
                  rw [Set.piecewise_eq_of_mem B q f₀.1 hx]
                  exact hRK hxx
                · change B.piecewise q f₀.1 x ∈ M.U x
                  rw [Set.piecewise_eq_of_notMem B q f₀.1 hx]
                  exact f₀.2.2 x
              refine ⟨⟨f, hfm, hfa⟩, ?_⟩
              filter_upwards [hze] with x hx
              have hxx : (x, q x) ∈ R := by
                have heq : (x, q x) = G (z x) := Prod.ext hx.symm rfl
                rw [heq]
                exact hGr (z x)
              change (x, B.piecewise q f₀.1 x) ∈ R
              rw [Set.piecewise_eq_of_mem B q f₀.1 hx]
              exact hxx
            have hPhm : Measurable (fun p : S × A => ∫ y, h y ∂M.P p) :=
              hh.stronglyMeasurable.integral_kernel.measurable
            have hEpsSelect : ∀ (ε : ℝ), 0 < ε → ∀ (μ : Measure S), IsFiniteMeasure μ →
                ∃ f : StationaryPolicy M, ∀ᵐ x ∂μ,
                  M.c (x, f.1 x) + ∫ y, h y ∂M.P (x, f.1 x) < ρ x + h x + ε := by
              intro ε hε μ hμ
              let R : Set (S × A) := {p | p.2 ∈ M.U p.1 ∧
                M.c p + ∫ y, h y ∂M.P p < ρ p.1 + h p.1 + ε}
              have hRm : MeasurableSet R := M.K_meas.inter
                (measurableSet_lt (M.c_meas.add hPhm)
                  (((hρ.comp measurable_fst).add (hh.comp measurable_fst)).add_const ε))
              obtain ⟨f, hf⟩ := hAESelect R hRm (fun p hp => hp.1)
                (fun x => by obtain ⟨a, ha, hlt⟩ := hApprox x ε hε; exact ⟨a, ha, hlt⟩) μ hμ
              exact ⟨f, hf.mono (fun x hx => hx.2)⟩
            have hInitProb : ∀ (π : Policy M) (x : S), IsProbabilityMeasure (initMeasure π x) := by
              intro π x
              unfold initMeasure
              exact Measure.isProbabilityMeasure_map (measurable_const.prodMk measurable_id).aemeasurable
            have hProb : ∀ (π : Policy M) (x : S), IsProbabilityMeasure (pathMeasure M π x) := by
              intro π x
              let := hInitProb π x
              unfold pathMeasure
              infer_instance
            have hInitLaw : ∀ (π : Policy M) (x : S),
                (pathMeasure M π x).map (fun ω => ω 0) = initMeasure π x := by
              intro π x
              let μ₀ := (initMeasure π x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => S × A)).symm
              have hrest : (pathMeasure M π x).map (Preorder.frestrictLe 0) = μ₀ := by
                unfold pathMeasure Kernel.trajMeasure
                rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
                  Kernel.traj_map_frestrictLe_of_le (le_refl 0)]
                rw [Measure.deterministic_comp_eq_map]
                change μ₀.map id = μ₀
                exact Measure.map_id
              have heq := congrArg (fun ν : Measure (Π _ : Finset.Iic 0, S × A) =>
                ν.map (fun v => v ⟨0, Finset.mem_Iic.2 le_rfl⟩)) hrest
              dsimp only [μ₀] at heq
              erw [Measure.map_map
                (g := fun v : Finset.Iic 0 → S × A => v ⟨0, Finset.mem_Iic.2 le_rfl⟩)
                (f := Preorder.frestrictLe (π := fun _ : ℕ => S × A) 0) (by fun_prop) (by fun_prop),
                Measure.map_map
                (g := fun v : Finset.Iic 0 → S × A => v ⟨0, Finset.mem_Iic.2 le_rfl⟩)
                (f := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => S × A)).symm)
                (by fun_prop) (MeasurableEquiv.measurable _)] at heq
              change (pathMeasure M π x).map (fun ω => ω 0) = (initMeasure π x).map id at heq
              simpa only [Measure.map_id] using heq
            have hNextLaw : ∀ (π : Policy M) (x : S) (t : ℕ),
                (pathMeasure M π x).map (fun ω => ω (t + 1)) =
                  stepKernel M π t ∘ₘ ((pathMeasure M π x).map (Preorder.frestrictLe t)) := by
              intro π x t
              let := hInitProb π x
              let := hProb π x
              have heq := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
                (X := fun _ => S × A) (μ₀ := initMeasure π x) (κ := stepKernel M π) (a := t)
              have hsnd := congrArg (fun ν => ν.map Prod.snd) heq
              rw [← Measure.snd, Measure.snd_compProd] at hsnd
              erw [Measure.map_map (g := Prod.snd)
                (f := fun ω : ℕ → S × A => (Preorder.frestrictLe t ω, ω (t + 1)))
                measurable_snd (by fun_prop)] at hsnd
              simpa only [Function.comp_def, pathMeasure] using hsnd.symm
            have hStateLaw : ∀ (π : Policy M) (x : S) (t : ℕ),
                (pathMeasure M π x).map (fun ω => (ω (t + 1)).1) =
                  M.P ∘ₘ ((pathMeasure M π x).map (fun ω => ω t)) := by
              intro π x t
              have h1 := congrArg (fun ν : Measure (S × A) => ν.map Prod.fst) (hNextLaw π x t)
              rw [Measure.map_comp _ _ measurable_fst] at h1
              have hf : (stepKernel M π t).fst =
                  M.P.comap (lastPair t) (measurable_pi_apply _) := by
                unfold stepKernel lastPair
                exact Kernel.fst_compProd _ _
              rw [← Kernel.fst_eq, hf] at h1
              rw [← Measure.deterministic_comp_eq_map (measurable_pi_apply t), Measure.comp_assoc,
                Kernel.comp_deterministic_eq_comap]
              rw [Measure.map_map measurable_fst (measurable_pi_apply _)] at h1
              dsimp only [Function.comp_def] at h1
              rw [h1]
              rw [← Measure.deterministic_comp_eq_map (Preorder.measurable_frestrictLe t),
                Measure.comp_assoc, Kernel.comp_deterministic_eq_comap, ← Kernel.comap_comp_right]
              rfl
            have hInitAdm : ∀ (π : Policy M) (x : S), ∀ᵐ p ∂initMeasure π x, p ∈ graphK M := by
              intro π x
              rw [ae_iff]
              change (initMeasure π x) (graphK M)ᶜ = 0
              unfold initMeasure
              dsimp only [graphK]
              rw [Measure.map_apply (f := fun a : A => (x, a)) (by fun_prop) M.K_meas.compl]
              exact π.adm 0 (fun j => j.elim0, x)
            have hStepAdm : ∀ (π : Policy M) t v,
                ∀ᵐ p ∂stepKernel M π t v, p ∈ graphK M := by
              intro π t v
              rw [ae_iff]
              change stepKernel M π t v (graphK M)ᶜ = 0
              unfold stepKernel lastPair
              dsimp only [graphK]
              rw [Kernel.compProd_apply M.K_meas.compl]
              change (∫⁻ y, π.rule (t + 1) (histFin t v, y) (M.U y)ᶜ ∂M.P (lastPair t v)) = 0
              simp only [π.adm, lintegral_zero]
            have hAdm : ∀ (π : Policy M) (x : S) (t : ℕ),
                ∀ᵐ ω ∂pathMeasure M π x, (ω t).2 ∈ M.U (ω t).1 := by
              intro π x t
              have hmeas : MeasurableSet (graphK M) := M.K_meas
              have hmap : ∀ᵐ p ∂(pathMeasure M π x).map (fun ω => ω t), p ∈ graphK M := by
                cases t with
                | zero => rw [hInitLaw]; exact hInitAdm π x
                | succ t =>
                  rw [hNextLaw]
                  exact Measure.ae_comp_of_ae_ae M.K_meas (ae_of_all _ (hStepAdm π t))
              exact ae_of_ae_map (measurable_pi_apply t).aemeasurable hmap
            have hRepair : ∀ (ν : Measure (S × A)), IsProbabilityMeasure ν →
                (∀ᵐ p ∂ν, p ∈ graphK M) → ∃ κ : Kernel S A,
                IsMarkovKernel κ ∧ (∀ x, κ x (M.U x)ᶜ = 0) ∧ ν.fst ⊗ₘ κ = ν := by
              intro ν hν hνK
              let := hν
              let B : Set S := {x | ν.condKernel x (M.U x)ᶜ = 0}
              have hBm : MeasurableSet B := measurableSet_eq_fun
                (Kernel.measurable_kernel_prodMk_left M.K_meas.compl) measurable_const
              have hgood : ∀ᵐ x ∂ν.fst, x ∈ B := by
                have hh : ∀ᵐ x ∂ν.fst, ∀ᵐ a ∂ν.condKernel x, (x, a) ∈ graphK M := by
                  apply Measure.ae_ae_of_ae_compProd
                  rw [ν.disintegrate ν.condKernel]
                  exact hνK
                filter_upwards [hh] with x hx
                exact ae_iff.1 hx
              let f₀ : StationaryPolicy M := hSelector.some
              let κ : Kernel S A := Kernel.piecewise hBm ν.condKernel
                (Kernel.deterministic f₀.1 f₀.2.1)
              have hκ : ∀ x, κ x (M.U x)ᶜ = 0 := by
                intro x
                by_cases hx : x ∈ B
                · simpa only [κ, Kernel.piecewise_apply', if_pos hx] using (show ν.condKernel x (M.U x)ᶜ = 0 from hx)
                · simp only [κ, Kernel.piecewise_apply', if_neg hx]
                  rw [Kernel.deterministic_apply' _ _ (M.measurableSet_U x).compl]
                  simp [f₀.2.2 x]
              refine ⟨κ, inferInstance, hκ, ?_⟩
              calc
                ν.fst ⊗ₘ κ = ν.fst ⊗ₘ ν.condKernel := Measure.compProd_congr (by
                  filter_upwards [hgood] with x hx
                  simp only [κ, Kernel.piecewise_apply, if_pos hx])
                _ = ν := ν.disintegrate ν.condKernel
            have hMarkovInit : ∀ (π : MarkovPolicy M) (x : S),
                (pathMeasure M π.toPolicy x).map (fun ω => ω 0) =
                  Measure.dirac x ⊗ₘ π.rule 0 := by
              intro π x
              rw [hInitLaw]
              ext s hs
              rw [Measure.dirac_compProd_apply hs]
              unfold initMeasure
              rw [Measure.map_apply (by fun_prop) hs]
              rfl
            have hMarkovNext : ∀ (π : MarkovPolicy M) (x : S) (t : ℕ),
                (pathMeasure M π.toPolicy x).map (fun ω => ω (t + 1)) =
                  (M.P ∘ₘ (pathMeasure M π.toPolicy x).map (fun ω => ω t)) ⊗ₘ π.rule (t + 1) := by
              intro π x t
              let := hProb π.toPolicy x
              let κ := M.P.comap (lastPair t) (measurable_pi_apply _)
              have hstep : stepKernel M π.toPolicy t =
                  (Kernel.id ×ₖ π.rule (t + 1)) ∘ₖ κ := by
                unfold stepKernel MarkovPolicy.toPolicy
                convert Kernel.compProd_prodMkLeft_eq_comp κ (π.rule (t + 1)) using 1
                congr 1
              rw [hNextLaw, hstep, ← Measure.comp_assoc, ← Measure.compProd_eq_comp_prod]
              congr 1
              rw [← Measure.deterministic_comp_eq_map (Preorder.measurable_frestrictLe t),
                Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]
              rw [← Measure.deterministic_comp_eq_map (measurable_pi_apply t),
                Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]
              unfold κ
              rw [← Kernel.comap_comp_right]
              rfl
            have hMarkovize : ∀ (π : Policy M) (x : S), ∃ q : MarkovPolicy M,
                ∀ t, (pathMeasure M q.toPolicy x).map (fun ω => ω t) =
                  (pathMeasure M π x).map (fun ω => ω t) := by
              intro π x
              let := hProb π x
              let ν : ℕ → Measure (S × A) := fun t => (pathMeasure M π x).map (fun ω => ω t)
              have hν : ∀ t, IsProbabilityMeasure (ν t) := fun t =>
                Measure.isProbabilityMeasure_map (measurable_pi_apply t).aemeasurable
              have hνK : ∀ t, ∀ᵐ p ∂ν t, p ∈ graphK M := by
                intro t
                exact (ae_map_iff (measurable_pi_apply t).aemeasurable M.K_meas).2 (hAdm π x t)
              choose κ hκ hκadm hκlaw using (fun t => hRepair (ν t) (hν t) (hνK t))
              let q : MarkovPolicy M := { rule := κ, isMarkov := hκ, adm := hκadm }
              refine ⟨q, ?_⟩
              intro t
              induction t with
              | zero =>
                rw [hMarkovInit]
                change Measure.dirac x ⊗ₘ κ 0 = ν 0
                rw [← hκlaw 0]
                congr 1
                change Measure.dirac x = ((pathMeasure M π x).map (fun ω => ω 0)).fst
                rw [hInitLaw]
                unfold Measure.fst initMeasure
                rw [Measure.map_map measurable_fst (by fun_prop)]
                simp only [Function.comp_def, Measure.map_const, measure_univ, one_smul]
              | succ t ih =>
                rw [hMarkovNext, ih]
                change (M.P ∘ₘ ν t) ⊗ₘ κ (t + 1) = ν (t + 1)
                rw [← hκlaw (t + 1)]
                congr 1
                unfold ν Measure.fst
                rw [Measure.map_map measurable_fst (measurable_pi_apply (t + 1))]
                exact (hStateLaw π x t).symm
            have h62all : ∀ (π : Policy M) (x : S),
                (∀ t : ℕ, Integrable (fun ω : ℕ → S × A => h (ω t).1) (pathMeasure M π x)) ∧
                Tendsto (fun t : ℕ => ∫ ω, h (ω t).1 / (t : ℝ) ∂pathMeasure M π x) atTop (𝓝 0) := by
              intro π x
              obtain ⟨q, hq⟩ := hMarkovize π x
              have hm : Measurable (fun p : S × A => h p.1) := hh.comp measurable_fst
              constructor
              · intro t
                have hi : Integrable (fun p : S × A => h p.1)
                    ((pathMeasure M π x).map (fun ω => ω t)) := by
                  rw [← hq t]
                  exact (integrable_map_measure hm.aestronglyMeasurable
                    (measurable_pi_apply t).aemeasurable).2 ((h62 q x).1 t)
                exact (integrable_map_measure hm.aestronglyMeasurable
                  (measurable_pi_apply t).aemeasurable).1 hi
              · have heq : ∀ t : ℕ,
                    (∫ ω, h (ω t).1 / (t : ℝ) ∂pathMeasure M π x) =
                    (∫ ω, h (ω t).1 / (t : ℝ) ∂pathMeasure M q.toPolicy x) := by
                  intro t
                  calc
                    _ = ∫ p : S × A, h p.1 / (t : ℝ) ∂(pathMeasure M π x).map (fun ω => ω t) :=
                      (integral_map (φ := fun ω : ℕ → S × A => ω t)
                        (f := fun p : S × A => h p.1 / (t : ℝ))
                        (measurable_pi_apply t).aemeasurable (hm.div_const _).aestronglyMeasurable).symm
                    _ = ∫ p : S × A, h p.1 / (t : ℝ) ∂(pathMeasure M q.toPolicy x).map (fun ω => ω t) := by rw [hq t]
                    _ = _ := integral_map (φ := fun ω : ℕ → S × A => ω t)
                      (f := fun p : S × A => h p.1 / (t : ℝ))
                      (measurable_pi_apply t).aemeasurable (hm.div_const _).aestronglyMeasurable
                exact ((h62 q x).2).congr' (Filter.Eventually.of_forall (fun t => (heq t).symm))
            have hTower : ∀ (π : Policy M) (x : S) (t : ℕ),
                Integrable (fun ω : ℕ → S × A => ∫ y, h y ∂M.P (ω t)) (pathMeasure M π x) ∧
                (∫ ω, ∫ y, h y ∂M.P (ω t) ∂pathMeasure M π x) =
                  ∫ ω, h (ω (t + 1)).1 ∂pathMeasure M π x := by
              intro π x t
              let := hProb π x
              have hi : Integrable h ((pathMeasure M π x).map (fun ω => (ω (t + 1)).1)) :=
                (integrable_map_measure hh.aestronglyMeasurable
                  ((measurable_pi_apply (t + 1)).fst).aemeasurable).2 ((h62all π x).1 (t + 1))
              rw [hStateLaw, Measure.comp_eq_comp_const_apply] at hi
              constructor
              · exact (integrable_map_measure hPhm.aestronglyMeasurable
                  (measurable_pi_apply t).aemeasurable).1 hi.integral_comp
              · calc
                  (∫ ω, ∫ y, h y ∂M.P (ω t) ∂pathMeasure M π x) =
                      ∫ p, ∫ y, h y ∂M.P p ∂(pathMeasure M π x).map (fun ω => ω t) :=
                    (integral_map (φ := fun ω : ℕ → S × A => ω t)
                      (f := fun p : S × A => ∫ y, h y ∂M.P p)
                      (measurable_pi_apply t).aemeasurable hPhm.aestronglyMeasurable).symm
                  _ = ∫ y, h y ∂(M.P ∘ₘ (pathMeasure M π x).map (fun ω => ω t)) :=
                    (Kernel.integral_comp hi).symm
                  _ = ∫ y, h y ∂(pathMeasure M π x).map (fun ω => (ω (t + 1)).1) := by rw [hStateLaw]
                  _ = ∫ ω, h (ω (t + 1)).1 ∂pathMeasure M π x :=
                    integral_map ((measurable_pi_apply (t + 1)).fst).aemeasurable hh.aestronglyMeasurable
            have hZero : ∀ (π : Policy M) (x : S),
                (∫ ω, h (ω 0).1 ∂pathMeasure M π x) = h x := by
              intro π x
              calc
                (∫ ω, h (ω 0).1 ∂pathMeasure M π x) =
                    ∫ p, h p.1 ∂(pathMeasure M π x).map (fun ω => ω 0) :=
                  (integral_map (φ := fun ω : ℕ → S × A => ω 0) (f := fun p : S × A => h p.1)
                    (measurable_pi_apply 0).aemeasurable (hh.comp measurable_fst).aestronglyMeasurable).symm
                _ = ∫ p, h p.1 ∂initMeasure π x := by rw [hInitLaw]
                _ = h x := by
                  unfold initMeasure
                  rw [integral_map (φ := fun a : A => (x, a)) (f := fun p : S × A => h p.1)
                    (by fun_prop) (hh.comp measurable_fst).aestronglyMeasurable]
                  simp
            have hExtEq : ∀ (μ : Measure (ℕ → S × A)) (f : (ℕ → S × A) → ℝ), Integrable f μ →
                extIntegral μ (fun ω => (f ω : EReal)) = ((∫ ω, f ω ∂μ : ℝ) : EReal) := by
              intro μ f hf
              have hp : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≠ ⊤ :=
                (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm _) hf.2).ne
              have hn : (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) ≠ ⊤ :=
                (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm _) hf.neg.2).ne
              simp only [extIntegral, ← EReal.coe_neg, EReal.real_coe_toENNReal]
              rw [← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub,
                ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
            have hExtLe : ∀ (μ : Measure (ℕ → S × A)) (f g : (ℕ → S × A) → ℝ),
                Measurable f → Integrable g μ → (∀ᵐ ω ∂μ, f ω ≤ g ω) →
                extIntegral μ (fun ω => (f ω : EReal)) ≤ ((∫ ω, g ω ∂μ : ℝ) : EReal) := by
              intro μ f g hfm hg hfg
              by_cases hf : Integrable f μ
              · rw [hExtEq μ f hf]
                exact_mod_cast integral_mono_ae hf hg hfg
              have hp : Integrable (fun ω => max (f ω) 0) μ :=
                hg.pos_part.mono' (hfm.max measurable_const).aestronglyMeasurable (by
                  filter_upwards [hfg] with ω hω
                  rw [Real.norm_of_nonneg (le_max_right _ _)]
                  exact max_le_max hω le_rfl)
              have hn : (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) = ⊤ := by
                by_contra hn
                have hni : Integrable (fun ω => max (-f ω) 0) μ := by
                  apply (lintegral_ofReal_ne_top_iff_integrable (f := fun ω => max (-f ω) 0)
                    (hfm.neg.max measurable_const).aestronglyMeasurable
                    (ae_of_all _ (fun ω => le_max_right _ _))).1
                  simpa only [Pi.neg_apply, Pi.add_apply, Pi.zero_apply, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] using hn
                apply hf
                convert hp.sub hni using 1
                ext ω
                simpa only [Pi.sub_apply] using (max_zero_sub_max_neg_zero_eq_self (f ω)).symm
              simp only [extIntegral, ← EReal.coe_neg, EReal.real_coe_toENNReal, hn,
                EReal.coe_ennreal_top, EReal.sub_top, bot_le]
            have hExtPlus : ∀ (μ : Measure (ℕ → S × A)) (f g : (ℕ → S × A) → ℝ),
                Measurable f → Measurable g → (∀ᵐ ω ∂μ, 0 ≤ f ω) → Integrable g μ →
                extIntegral μ (fun ω => ((f ω + g ω : ℝ) : EReal)) =
                  ((∫⁻ ω, ENNReal.ofReal (f ω) ∂μ : ℝ≥0∞) : EReal) + ((∫ ω, g ω ∂μ : ℝ) : EReal) := by
              intro μ f g hfm hgm hf0 hg
              by_cases hf : Integrable f μ
              · rw [hExtEq μ (fun ω => f ω + g ω) (hf.add hg), integral_add hf hg, EReal.coe_add]
                congr 1
                have hp : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≠ ⊤ :=
                  (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm _) hf.2).ne
                rw [← EReal.coe_ennreal_toReal hp, integral_eq_lintegral_of_nonneg_ae hf0 hf.1]
              have hfInf : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) = ⊤ := by
                by_contra hne
                exact hf ((lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable hf0).1 hne)
              have hsumNot : ¬ Integrable (fun ω => f ω + g ω) μ := by
                intro hi
                apply hf
                convert hi.sub hg using 1
                ext ω
                simp only [Pi.sub_apply, Pi.add_apply]
                ring
              have hneg : Integrable (fun ω => max (-(f ω + g ω)) 0) μ :=
                hg.neg_part.mono' ((hfm.add hgm).neg.max measurable_const).aestronglyMeasurable (by
                  filter_upwards [hf0] with ω hω
                  rw [Real.norm_of_nonneg (le_max_right _ _)]
                  exact max_le_max (by linarith) le_rfl)
              have hn : (∫⁻ ω, ENNReal.ofReal (-(f ω + g ω)) ∂μ) ≠ ⊤ := by
                have hh := (lintegral_ofReal_ne_top_iff_integrable hneg.1
                  (ae_of_all _ (fun ω => le_max_right (-(f ω + g ω)) 0))).2 hneg
                simpa only [Pi.neg_apply, Pi.add_apply, Pi.zero_apply, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] using hh
              have hp : (∫⁻ ω, ENNReal.ofReal (f ω + g ω) ∂μ) = ⊤ := by
                by_contra hne
                have hpos : Integrable (fun ω => max (f ω + g ω) 0) μ := by
                  apply (lintegral_ofReal_ne_top_iff_integrable (f := fun ω => max (f ω + g ω) 0)
                    ((hfm.add hgm).max measurable_const).aestronglyMeasurable
                    (ae_of_all _ (fun ω => le_max_right _ _))).1
                  simpa only [Pi.neg_apply, Pi.add_apply, Pi.zero_apply, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] using hne
                apply hsumNot
                convert hpos.sub hneg using 1
                ext ω
                simpa only [Pi.sub_apply] using (max_zero_sub_max_neg_zero_eq_self (f ω + g ω)).symm
              simp only [extIntegral, ← EReal.coe_neg, EReal.real_coe_toENNReal, hp, hfInf,
                EReal.coe_ennreal_top, EReal.top_add_coe]
              rw [← EReal.coe_ennreal_toReal hn, EReal.top_sub_coe]
            let C : ℕ → (ℕ → S × A) → ℝ := fun N ω => ∑ t ∈ Finset.range N, M.c (ω t)
            let R : ℕ → (ℕ → S × A) → ℝ := fun N ω => ∑ t ∈ Finset.range N, ρ (ω t).1
            let D : ℕ → (ℕ → S × A) → ℝ := fun N ω =>
              ∑ t ∈ Finset.range N, ((∫ y, h y ∂M.P (ω t)) - h (ω t).1)
            have hCm : ∀ N, Measurable (C N) := fun N => Finset.measurable_fun_sum _
              (fun t _ => M.c_meas.comp (measurable_pi_apply t))
            have hRm : ∀ N, Measurable (R N) := fun N => Finset.measurable_fun_sum _
              (fun t _ => hρ.comp ((measurable_pi_apply t).fst))
            have hDm : ∀ N, Measurable (D N) := fun N => Finset.measurable_fun_sum _
              (fun t _ => (hPhm.comp (measurable_pi_apply t)).sub (hh.comp ((measurable_pi_apply t).fst)))
            have hC0 : ∀ (π : Policy M) x N, ∀ᵐ ω ∂pathMeasure M π x, 0 ≤ C N ω := by
              intro π x N
              filter_upwards [ae_all_iff.2 (hAdm π x)] with ω hω
              exact Finset.sum_nonneg (fun t ht => M.c_nonneg _ _ (hω t))
            have hCostRep : ∀ (π : Policy M) x N,
                costN M π N x = ∫⁻ ω, ENNReal.ofReal (C N ω) ∂pathMeasure M π x := by
              intro π x N
              unfold costN
              apply lintegral_congr_ae
              filter_upwards [ae_all_iff.2 (hAdm π x)] with ω hω
              exact (ENNReal.ofReal_sum_of_nonneg (fun t ht => M.c_nonneg _ _ (hω t))).symm
            have hDi : ∀ (π : Policy M) x N, Integrable (D N) (pathMeasure M π x) := by
              intro π x N
              exact integrable_finsetSum _ (fun t ht => (hTower π x t).1.sub ((h62all π x).1 t))
            have hDval : ∀ (π : Policy M) x N,
                (∫ ω, D N ω ∂pathMeasure M π x) =
                  (∫ ω, h (ω N).1 ∂pathMeasure M π x) - h x := by
              intro π x N
              change (∫ ω, ∑ t ∈ Finset.range N,
                ((∫ y, h y ∂M.P (ω t)) - h (ω t).1) ∂pathMeasure M π x) = _
              rw [integral_finsetSum (Finset.range N)
                (f := fun (t : ℕ) (ω : ℕ → S × A) => (∫ y, h y ∂M.P (ω t)) - h (ω t).1)
                (fun t ht => (hTower π x t).1.sub ((h62all π x).1 t))]
              calc
                _ = ∑ t ∈ Finset.range N, ((∫ ω, h (ω (t + 1)).1 ∂pathMeasure M π x) -
                    ∫ ω, h (ω t).1 ∂pathMeasure M π x) := by
                  apply Finset.sum_congr rfl
                  intro t ht
                  rw [integral_sub (hTower π x t).1 ((h62all π x).1 t), (hTower π x t).2]
                _ = _ := by rw [Finset.sum_range_sub
                  (fun t : ℕ => ∫ ω, h (ω t).1 ∂pathMeasure M π x) N, hZero]
            have hRBound : ∀ (π : Policy M) x N,
                ∀ᵐ ω ∂pathMeasure M π x, R N ω ≤ C N ω + D N ω := by
              intro π x N
              filter_upwards [ae_all_iff.2 (hAdm π x)] with ω hω
              change (∑ t ∈ Finset.range N, ρ (ω t).1) ≤
                (∑ t ∈ Finset.range N, M.c (ω t)) +
                ∑ t ∈ Finset.range N, ((∫ y, h y ∂M.P (ω t)) - h (ω t).1)
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_le_sum
              intro t ht
              have hb := hBell (ω t).1 (ω t).2 (hω t)
              linarith
            have hExtAE : ∀ (μ : Measure (ℕ → S × A)) (f g : (ℕ → S × A) → ℝ),
                f =ᵐ[μ] g → extIntegral μ (fun ω => (f ω : EReal)) =
                  extIntegral μ (fun ω => (g ω : EReal)) := by
              intro μ f g hfg
              have hp : (∫⁻ ω, ((f ω : EReal)).toENNReal ∂μ) =
                  ∫⁻ ω, ((g ω : EReal)).toENNReal ∂μ := lintegral_congr_ae (by
                    filter_upwards [hfg] with ω hω
                    rw [hω])
              have hn : (∫⁻ ω, (-((f ω : EReal))).toENNReal ∂μ) =
                  ∫⁻ ω, (-((g ω : EReal))).toENNReal ∂μ := lintegral_congr_ae (by
                    filter_upwards [hfg] with ω hω
                    rw [hω])
              simp only [extIntegral, hp, hn]
            have hFiniteLower : ∀ (π : Policy M) x N,
                extIntegral (pathMeasure M π x) (fun ω => (R N ω : EReal)) ≤
                  (costN M π N x : EReal) + ((∫ ω, D N ω ∂pathMeasure M π x : ℝ) : EReal) := by
              intro π x N
              by_cases hfin : costN M π N x = ⊤
              · simp only [hfin, EReal.coe_ennreal_top, EReal.top_add_coe, le_top]
              have hci : Integrable (C N) (pathMeasure M π x) :=
                (lintegral_ofReal_ne_top_iff_integrable (hCm N).aestronglyMeasurable (hC0 π x N)).1
                  (by rw [← hCostRep]; exact hfin)
              have hc : ((∫ ω, C N ω ∂pathMeasure M π x : ℝ) : EReal) = (costN M π N x : EReal) := by
                rw [integral_eq_lintegral_of_nonneg_ae (hC0 π x N) hci.1,
                  ← hCostRep, EReal.coe_ennreal_toReal hfin]
              have hb := hExtLe (pathMeasure M π x) (R N) (fun ω => C N ω + D N ω)
                (hRm N) (hci.add (hDi π x N)) (hRBound π x N)
              rw [integral_add hci (hDi π x N), EReal.coe_add, hc] at hb
              exact hb
            have hFiniteEqual : ∀ (π : Policy M) x,
                (∀ t, ∀ᵐ ω ∂pathMeasure M π x,
                  ρ (ω t).1 = M.c (ω t) + (∫ y, h y ∂M.P (ω t)) - h (ω t).1) → ∀ N,
                extIntegral (pathMeasure M π x) (fun ω => (R N ω : EReal)) =
                  (costN M π N x : EReal) + ((∫ ω, D N ω ∂pathMeasure M π x : ℝ) : EReal) := by
              intro π x heq N
              have hr : R N =ᵐ[pathMeasure M π x] fun ω => C N ω + D N ω := by
                filter_upwards [ae_all_iff.2 heq] with ω hω
                change (∑ t ∈ Finset.range N, ρ (ω t).1) =
                  (∑ t ∈ Finset.range N, M.c (ω t)) +
                  ∑ t ∈ Finset.range N, ((∫ y, h y ∂M.P (ω t)) - h (ω t).1)
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl (fun t ht => by rw [hω t]; ring)
              rw [hExtAE _ _ _ hr,
                hExtPlus _ _ _ (hCm N) (hDm N) (hC0 π x N) (hDi π x N), ← hCostRep]
            have hCoelim : ∀ a : ℕ → ℝ≥0∞,
                ((limsup a atTop : ℝ≥0∞) : EReal) = limsup (fun n => (a n : EReal)) atTop := by
              intro a
              exact EReal.coe_ennreal_strictMono.monotone.map_limsup_of_continuousAt a
                continuous_coe_ennreal_ereal.continuousAt
            have hInvCast : ∀ n : ℕ, ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹ : ℝ≥0∞) : EReal) =
                ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
              intro n
              have heq : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) := by
                rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]
                simp
              rw [heq, ← ENNReal.ofReal_inv_of_pos (by positivity), EReal.coe_ennreal_ofReal,
                max_eq_left (by positivity)]
            have hAvgRep : ∀ (π : Policy M) x,
                (avgCost M π x : EReal) = limsup (fun n : ℕ =>
                  ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * (costN M π (n + 1) x : EReal)) atTop := by
              intro π x
              unfold avgCost
              rw [hCoelim]
              rw [← Filter.limsup_nat_add (fun N : ℕ =>
                (((N : ℝ≥0∞)⁻¹ * costN M π N x : ℝ≥0∞) : EReal)) 1]
              congr 1
              ext n
              rw [EReal.coe_ennreal_mul, hInvCast]
            have hPerturb : ∀ (a : ℕ → EReal) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) →
                limsup (fun n => a n + (e n : EReal)) atTop = limsup a atTop := by
              intro a e he
              have hE : Tendsto (fun n => (e n : EReal)) atTop (𝓝 (0 : EReal)) :=
                EReal.tendsto_coe.2 he
              have hs : limsup (fun n => (e n : EReal)) atTop = 0 := hE.limsup_eq
              have hi : liminf (fun n => (e n : EReal)) atTop = 0 := hE.liminf_eq
              apply le_antisymm
              · have hb := EReal.limsup_add_le (u := a) (v := fun n => (e n : EReal))
                  (f := atTop) (Or.inr (by rw [hs]; exact EReal.zero_ne_top))
                  (Or.inr (by rw [hs]; exact EReal.zero_ne_bot))
                simpa only [Pi.add_def, hs, add_zero] using hb
              · have hb := EReal.le_limsup_add (u := a) (v := fun n => (e n : EReal)) (f := atTop)
                simpa only [Pi.add_def, hi, add_zero] using hb
            have hError : ∀ (π : Policy M) x, Tendsto (fun n : ℕ =>
                ((n : ℝ) + 1)⁻¹ * ∫ ω, D (n + 1) ω ∂pathMeasure M π x) atTop (𝓝 0) := by
              intro π x
              have ht := ((h62all π x).2).comp (tendsto_add_atTop_nat 1)
              have hc : Tendsto (fun n : ℕ => h x * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
                simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (h x)
              have he := ht.sub hc
              convert he using 1
              · ext n
                rw [hDval]
                dsimp only [Function.comp_def]
                rw [integral_div]
                simp only [Nat.cast_add, Nat.cast_one, one_div, div_eq_mul_inv]
                ring
              · simp
            have hScaledLower : ∀ (π : Policy M) x (n : ℕ),
                ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * extIntegral (pathMeasure M π x) (fun ω => (R (n + 1) ω : EReal)) ≤
                  ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * (costN M π (n + 1) x : EReal) +
                  ((((n : ℝ) + 1)⁻¹ * ∫ ω, D (n + 1) ω ∂pathMeasure M π x : ℝ) : EReal) := by
              intro π x n
              have hn : (0 : EReal) ≤ ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) := by positivity
              have hb := mul_le_mul_of_nonneg_left (hFiniteLower π x (n + 1)) hn
              rw [EReal.left_distrib_of_nonneg_of_ne_top hn (EReal.coe_ne_top _) _ _,
                ← EReal.coe_mul] at hb
              exact hb
            have hLower : ∀ (π : Policy M) x,
                limsup (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
                  extIntegral (pathMeasure M π x) (fun ω => (R (n + 1) ω : EReal))) atTop ≤
                  (avgCost M π x : EReal) := by
              intro π x
              calc
                _ ≤ limsup (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * (costN M π (n + 1) x : EReal) +
                    ((((n : ℝ) + 1)⁻¹ * ∫ ω, D (n + 1) ω ∂pathMeasure M π x : ℝ) : EReal)) atTop :=
                  limsup_le_limsup (Filter.Eventually.of_forall (hScaledLower π x))
                _ = _ := by rw [hPerturb _ _ (hError π x), ← hAvgRep]
            have hEqual : ∀ (π : Policy M) x,
                (∀ t, ∀ᵐ ω ∂pathMeasure M π x,
                  ρ (ω t).1 = M.c (ω t) + (∫ y, h y ∂M.P (ω t)) - h (ω t).1) →
                limsup (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
                  extIntegral (pathMeasure M π x) (fun ω => (R (n + 1) ω : EReal))) atTop =
                  (avgCost M π x : EReal) := by
              intro π x heq
              have he : ∀ n : ℕ,
                  ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * extIntegral (pathMeasure M π x) (fun ω => (R (n + 1) ω : EReal)) =
                  ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * (costN M π (n + 1) x : EReal) +
                  ((((n : ℝ) + 1)⁻¹ * ∫ ω, D (n + 1) ω ∂pathMeasure M π x : ℝ) : EReal) := by
                intro n
                rw [hFiniteEqual π x heq]
                rw [EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _) _ _,
                  ← EReal.coe_mul]
              simp_rw [he]
              rw [hPerturb _ _ (hError π x), ← hAvgRep]
            have hApproxAvg : ∀ (π : Policy M) x (b : ℝ),
                (∀ t, ∀ᵐ ω ∂pathMeasure M π x,
                  M.c (ω t) + (∫ y, h y ∂M.P (ω t)) - h (ω t).1 ≤ b) →
                (avgCost M π x : EReal) ≤ (b : EReal) := by
              intro π x b hres
              let := hProb π x
              have hct : ∀ t, Integrable (fun ω : ℕ → S × A => M.c (ω t)) (pathMeasure M π x) := by
                intro t
                apply ((integrable_const b).sub ((hTower π x t).1.sub ((h62all π x).1 t))).mono'
                  (M.c_meas.comp (measurable_pi_apply t)).aestronglyMeasurable
                filter_upwards [hres t, hAdm π x t] with ω hω ha
                dsimp only [Function.comp_def, Pi.sub_apply]
                rw [Real.norm_of_nonneg (M.c_nonneg _ _ ha)]
                linarith
              have hci : ∀ N, Integrable (C N) (pathMeasure M π x) := fun N =>
                integrable_finsetSum _ (fun t ht => hct t)
              have hc : ∀ N, (costN M π N x : EReal) = ((∫ ω, C N ω ∂pathMeasure M π x : ℝ) : EReal) := by
                intro N
                rw [hCostRep, ← ofReal_integral_eq_lintegral_ofReal (hci N) (hC0 π x N),
                  EReal.coe_ennreal_ofReal, max_eq_left]
                exact_mod_cast integral_nonneg_of_ae (hC0 π x N)
              have hbound : ∀ N, (∫ ω, C N ω ∂pathMeasure M π x) +
                  (∫ ω, D N ω ∂pathMeasure M π x) ≤ (N : ℝ) * b := by
                intro N
                have hsum : ∀ᵐ ω ∂pathMeasure M π x, C N ω + D N ω ≤ (N : ℝ) * b := by
                  filter_upwards [ae_all_iff.2 hres] with ω hω
                  change (∑ t ∈ Finset.range N, M.c (ω t)) +
                    ∑ t ∈ Finset.range N, ((∫ y, h y ∂M.P (ω t)) - h (ω t).1) ≤ (N : ℝ) * b
                  rw [← Finset.sum_add_distrib]
                  calc
                    _ ≤ ∑ t ∈ Finset.range N, b := Finset.sum_le_sum (fun t ht => by linarith [hω t])
                    _ = _ := by simp
                have hb := integral_mono_ae ((hci N).add (hDi π x N)) (integrable_const ((N : ℝ) * b)) hsum
                rw [integral_add' (hci N) (hDi π x N)] at hb
                simpa only [integral_const, probReal_univ, one_smul] using hb
              have hs : ∀ n : ℕ,
                  ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * (costN M π (n + 1) x : EReal) ≤
                  ((b - ((n : ℝ) + 1)⁻¹ * ∫ ω, D (n + 1) ω ∂pathMeasure M π x : ℝ) : EReal) := by
                intro n
                rw [hc, ← EReal.coe_mul, EReal.coe_le_coe_iff]
                have hpos : 0 < (n : ℝ) + 1 := by positivity
                have hb := mul_le_mul_of_nonneg_left (hbound (n + 1)) (inv_nonneg.2 hpos.le)
                rw [mul_add, Nat.cast_add, Nat.cast_one, ← mul_assoc,
                  inv_mul_cancel₀ hpos.ne', one_mul] at hb
                linarith
              have he : Tendsto (fun n : ℕ =>
                  ((b - ((n : ℝ) + 1)⁻¹ * ∫ ω, D (n + 1) ω ∂pathMeasure M π x : ℝ) : EReal))
                  atTop (𝓝 (b : EReal)) := by
                apply EReal.tendsto_coe.2
                simpa only [sub_zero] using tendsto_const_nhds.sub (hError π x)
              rw [hAvgRep]
              exact (limsup_le_limsup (Filter.Eventually.of_forall hs)).trans_eq he.limsup_eq
            have hApproxPolicy : ∀ x (ε : ℝ), 0 < ε → ∃ q : MarkovPolicy M,
                ∀ t, ∀ᵐ ω ∂pathMeasure M q.toPolicy x,
                  M.c (ω t) + (∫ y, h y ∂M.P (ω t)) - h (ω t).1 ≤ ρ (ω t).1 + ε := by
              intro x ε hε
              let T := {μ : Measure S // IsProbabilityMeasure μ}
              have hex : ∀ μ : T, ∃ f : StationaryPolicy M, ∀ᵐ y ∂μ.1,
                  M.c (y, f.1 y) + ∫ z, h z ∂M.P (y, f.1 y) < ρ y + h y + ε := by
                intro μ
                let := μ.2
                exact hEpsSelect ε hε μ.1 inferInstance
              choose f hf using hex
              let next : T → T := fun μ => ⟨M.P ∘ₘ (μ.1 ⊗ₘ Kernel.deterministic (f μ).1 (f μ).2.1), by
                let := μ.2
                infer_instance⟩
              obtain ⟨μ, hμzero, hμsucc⟩ : ∃ μ : ℕ → T,
                  (μ 0).1 = Measure.dirac x ∧ ∀ t, μ (t + 1) = next (μ t) := by
                exact ⟨Nat.rec ⟨Measure.dirac x, inferInstance⟩ (fun _ ν => next ν), rfl, fun _ => rfl⟩
              let q : MarkovPolicy M := {
                rule := fun t => Kernel.deterministic (f (μ t)).1 (f (μ t)).2.1
                adm := fun t y => by
                  rw [Kernel.deterministic_apply' _ _ (M.measurableSet_U y).compl]
                  simp [(f (μ t)).2.2 y] }
              have hLaw : ∀ t, (pathMeasure M q.toPolicy x).map (fun ω => ω t) =
                  (μ t).1 ⊗ₘ Kernel.deterministic (f (μ t)).1 (f (μ t)).2.1 := by
                intro t
                induction t with
                | zero => rw [hMarkovInit, hμzero]
                | succ t ih =>
                  rw [hMarkovNext, ih]
                  change (M.P ∘ₘ ((μ t).1 ⊗ₘ Kernel.deterministic (f (μ t)).1 (f (μ t)).2.1)) ⊗ₘ _ = _
                  have hrec := congrArg Subtype.val (hμsucc t)
                  change (μ (t + 1)).1 = M.P ∘ₘ ((μ t).1 ⊗ₘ Kernel.deterministic (f (μ t)).1 (f (μ t)).2.1) at hrec
                  rw [hrec]
              refine ⟨q, ?_⟩
              intro t
              have hmeas : MeasurableSet {p : S × A | M.c p + (∫ y, h y ∂M.P p) - h p.1 ≤ ρ p.1 + ε} :=
                measurableSet_le ((M.c_meas.add hPhm).sub (hh.comp measurable_fst))
                  ((hρ.comp measurable_fst).add_const ε)
              have hmap : ∀ᵐ p ∂(pathMeasure M q.toPolicy x).map (fun ω => ω t),
                  M.c p + (∫ y, h y ∂M.P p) - h p.1 ≤ ρ p.1 + ε := by
                rw [hLaw]
                let := (μ t).2
                rw [Measure.compProd_deterministic]
                apply (ae_map_iff (measurable_id.prodMk (f (μ t)).2.1).aemeasurable hmeas).2
                filter_upwards [hf (μ t)] with y hy
                change M.c (y, (f (μ t)).1 y) + (∫ z, h z ∂M.P (y, (f (μ t)).1 y)) - h y ≤ ρ y + ε
                linarith
              exact ae_of_ae_map (measurable_pi_apply t).aemeasurable hmap
            have hStationaryEqual : ∀ (f : StationaryPolicy M), AttainsACOE M ρ h f → ∀ x,
                limsup (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
                  extIntegral (pathMeasure M f.toPolicy x) (fun ω => (R (n + 1) ω : EReal))) atTop =
                  (avgCost M f.toPolicy x : EReal) := by
              intro f hf x
              let q : MarkovPolicy M := {
                rule := fun _ => Kernel.deterministic f.1 f.2.1
                adm := fun _ y => by
                  rw [Kernel.deterministic_apply' _ _ (M.measurableSet_U y).compl]
                  simp [f.2.2 y] }
              have hPolicyExt : ∀ p q : Policy M, p.rule = q.rule → p = q := by
                intro p q heq
                cases p
                cases q
                cases heq
                rfl
              have hq : q.toPolicy = f.toPolicy := by
                apply hPolicyExt
                funext t
                ext hist s hs
                rfl
              have hsupport : ∀ (ν : Measure S), IsProbabilityMeasure ν →
                  ∀ᵐ p ∂ν ⊗ₘ Kernel.deterministic f.1 f.2.1, p.2 = f.1 p.1 := by
                intro ν hν
                let := hν
                rw [Measure.compProd_deterministic]
                apply (ae_map_iff (measurable_id.prodMk f.2.1).aemeasurable
                  (measurableSet_eq_fun measurable_snd (f.2.1.comp measurable_fst))).2
                exact ae_of_all _ (fun _ => rfl)
              have hact : ∀ t, ∀ᵐ ω ∂pathMeasure M f.toPolicy x, (ω t).2 = f.1 (ω t).1 := by
                intro t
                rw [← hq]
                let := hProb q.toPolicy x
                have hm : ∀ᵐ p ∂(pathMeasure M q.toPolicy x).map (fun ω => ω t), p.2 = f.1 p.1 := by
                  cases t with
                  | zero => rw [hMarkovInit]; exact hsupport _ inferInstance
                  | succ t =>
                    let : IsProbabilityMeasure ((pathMeasure M q.toPolicy x).map (fun ω => ω t)) :=
                      Measure.isProbabilityMeasure_map (measurable_pi_apply t).aemeasurable
                    rw [hMarkovNext]
                    exact hsupport _ inferInstance
                exact ae_of_ae_map (measurable_pi_apply t).aemeasurable hm
              apply hEqual
              intro t
              filter_upwards [hact t] with ω hω
              have hc := hf (ω t).1
              simp only [← hω, Prod.mk.eta] at hc
              linarith
            have hConstR : ∀ c : ℝ, (∀ y, ρ y = c) → ∀ (π : Policy M) x,
                limsup (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
                  extIntegral (pathMeasure M π x) (fun ω => (R (n + 1) ω : EReal))) atTop = (c : EReal) := by
              intro c hc π x
              let := hProb π x
              have heq : ∀ n : ℕ,
                  ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
                    extIntegral (pathMeasure M π x) (fun ω => (R (n + 1) ω : EReal)) = (c : EReal) := by
                intro n
                have hRc : R (n + 1) = fun _ => ((n : ℝ) + 1) * c := by
                  ext ω
                  simp [R, hc]
                rw [hRc, hExtEq _ _ (integrable_const _)]
                simp only [integral_const, probReal_univ, one_smul, ← EReal.coe_mul]
                congr 1
                have hn : (n : ℝ) + 1 ≠ 0 := by positivity
                field_simp
              simp_rw [heq]
              exact limsup_const _
            refine ⟨fun π x => hLower π.toPolicy x, hStationaryEqual, ?_⟩
            intro c hc
            have hgl : ∀ (π : Policy M) x, (c : EReal) ≤ (avgCost M π x : EReal) := by
              intro π x
              rw [← hConstR c hc π x]
              exact hLower π x
            have hoptlower : ∀ x, (c : EReal) ≤ (optAvg M x : EReal) := by
              intro x
              have hb : ENNReal.ofReal c ≤ optAvg M x := by
                apply le_iInf
                intro π
                have hh := EReal.toENNReal_le_toENNReal (hgl π x)
                simpa only [EReal.real_coe_toENNReal, EReal.toENNReal_coe] using hh
              calc
                (c : EReal) ≤ (ENNReal.ofReal c : EReal) := by
                  rw [EReal.coe_ennreal_ofReal]
                  exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
                _ ≤ (optAvg M x : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 hb
            have hoptupper : ∀ x, (optAvg M x : EReal) ≤ (c : EReal) := by
              intro x
              apply EReal.le_of_forall_lt_iff_le.1
              intro z hz
              have heps : 0 < z - c := sub_pos.2 (EReal.coe_lt_coe_iff.1 hz)
              obtain ⟨q, hq⟩ := hApproxPolicy x (z - c) heps
              have ha : (avgCost M q.toPolicy x : EReal) ≤ (z : EReal) := by
                have hb := hApproxAvg q.toPolicy x (c + (z - c)) (fun t => by
                  filter_upwards [hq t] with ω hω
                  simpa only [hc] using hω)
                simpa only [add_sub_cancel] using hb
              exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf_le (fun π : Policy M => avgCost M π x) q.toPolicy)).trans ha
            have hopt : ∀ x, (optAvg M x : EReal) = (c : EReal) :=
              fun x => le_antisymm (hoptupper x) (hoptlower x)
            refine ⟨hopt, ?_⟩
            intro f hf x
            apply EReal.coe_ennreal_injective
            calc
              (avgCost M f.toPolicy x : EReal) = (c : EReal) :=
                (hStationaryEqual f hf x).symm.trans (hConstR c hc f.toPolicy x)
              _ = (optAvg M x : EReal) := (hopt x).symm
        )
