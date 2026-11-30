-- Prove2me | solution 1 for WeightedMajority.Shifting.Supplement.theorem_A_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:20.294553+00:00
-- url     : https://prove2.me/submissions/e17edb06-8fe6-4d1a-bd01-b68fbac2aef3

import Definitions.hex_6e.hex_34.Def_WeightedMajority_Shifting_Supplement_LazySampling

open MeasureTheory

open WeightedMajority
open WeightedMajority.Shifting
open WeightedMajority.Shifting.Supplement

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (t : ℕ) (w1 : Fin n → ℝ)
    (F : ℕ → Fin n → ℝ → ℝ → ℝ) (x : ℕ → Fin n → Ω → ℝ)
    (ρ lam r : ℕ → Ω → ℝ) (selected : ℕ → Ω → Fin n)
    (hrun : IsLazyWMRRun P t w1 F x ρ lam r selected) :
    StrongIndependence P t w1 F x ρ lam := by
      classical
      obtain ⟨-, -, hw1, hFm, hxm, hx01, hρm, hρ01, hlm, hl01, hF⟩ := hrun.model
      obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin n → Ω → ℝ, w = WeightedMajority.Randomized.weight w1 F x ρ :=
        ⟨_, rfl⟩
      have hW : ∀ j ω, WeightedMajority.Randomized.totalWeight w1 F x ρ j ω = ∑ i, w j i ω := by
        intro j ω; simp [WeightedMajority.Randomized.totalWeight, hw]
      have hc : ∀ j k ω, cumulative w1 F x ρ j k ω = ∑ i : Fin n, if i.val < k then w j i ω else 0 := by
        intro j k ω; simp [cumulative, hw]
      have hγ : ∀ j ω, WeightedMajority.Randomized.gamma w1 F x ρ j ω
          = (∑ i, w j i ω * x j i ω) / ∑ i, w j i ω := by
        intro j ω; simp [WeightedMajority.Randomized.gamma, WeightedMajority.Randomized.totalWeight, hw]
      have hw0 : ∀ i ω, w 0 i ω = w1 i := by intro i ω; simp [hw, WeightedMajority.Randomized.weight]
      have hwF : ∀ j i ω, w (j+1) i ω = F j i (x j i ω) (ρ j ω) * w j i ω := by
        intro j i ω; simp [hw, WeightedMajority.Randomized.weight]
      have hFi : ∀ j < t, ∀ i ω, F j i (x j i ω) (ρ j ω) = if x j i ω = ρ j ω then 1 else 0 := by
        intro j hj i ω
        obtain ⟨h1, h2⟩ := hF j hj i ω
        rcases hrun.binary_pool j hj i ω with hx | hx <;> rcases hρ01 j hj ω with hr | hr <;>
          simp only [hx, hr] at h1 h2 ⊢ <;> norm_num at h1 h2 ⊢ <;> linarith
      have hwS : ∀ j < t, ∀ i ω, w (j+1) i ω = if x j i ω = ρ j ω then w j i ω else 0 := by
        intro j hj i ω; rw [hwF, hFi j hj]; split_ifs <;> simp
      have hwnn : ∀ j ≤ t, ∀ i ω, 0 ≤ w j i ω := by
        intro j; induction j with
        | zero => intro _ i ω; rw [hw0]; exact (hw1 i).le
        | succ j ih =>
          intro hj i ω; rw [hwS j (by omega)]; split_ifs
          · exact ih (by omega) i ω
          · exact le_rfl
      -- sigma algebras
      set mf : Option (Fin t) → MeasurableSpace Ω := fun q => match q with
        | none => external t x ρ
        | some j => MeasurableSpace.comap (r j.val) inferInstance with hmf
      have hind : ProbabilityTheory.iIndep mf P := hrun.independent
      have hXm : Measurable (fun ω => fun j : Fin t => ((fun i => x j.val i ω), ρ j.val ω)) :=
        measurable_pi_lambda _ (fun j => (measurable_pi_lambda _ fun i => hxm j j.2 i).prodMk (hρm j j.2))
      have hmf_le : ∀ q, mf q ≤ ‹MeasurableSpace Ω› := by
        intro q; cases q with
        | none => exact hXm.comap_le
        | some j => exact (hrun.coins_measurable j j.2).comap_le
      obtain ⟨M, hM⟩ : ∃ M : ℕ → MeasurableSpace Ω, ∀ k,
          M k = ⨆ q ∈ {q : Option (Fin t) | ∀ m : Fin t, q = some m → m.val < k}, mf q :=
        ⟨_, fun _ => rfl⟩
      have hMle : ∀ k, M k ≤ ‹MeasurableSpace Ω› := fun k => by
        rw [hM]; exact iSup₂_le fun q _ => hmf_le q
      have hextM : ∀ k, external t x ρ ≤ M k := fun k => by
        rw [hM]; exact le_iSup₂_of_le (f := fun q _ => mf q) none (by simp) le_rfl
      have hrM : ∀ m k (hm : m < t), m < k → MeasurableSpace.comap (r m) inferInstance ≤ M k := by
        intro m k hm hmk; rw [hM]
        exact le_iSup₂_of_le (f := fun q _ => mf q) (some ⟨m, hm⟩)
          (by intro m' h; cases h; exact hmk) le_rfl
      have hMmono : ∀ k k', k ≤ k' → M k ≤ M k' := by
        intro k k' h; rw [hM, hM]
        exact iSup₂_le fun q hq => le_iSup₂_of_le (f := fun q _ => mf q) q
          (fun m hm => lt_of_lt_of_le (hq m hm) h) le_rfl
      have hMind : ∀ k (hk : k < t),
          ProbabilityTheory.Indep (M k) (MeasurableSpace.comap (r k) inferInstance) P := by
        intro k hk
        have := ProbabilityTheory.indep_iSup_of_disjoint hmf_le hind
          (S := {q | ∀ m : Fin t, q = some m → m.val < k}) (T := {some ⟨k, hk⟩}) (by
            rw [Set.disjoint_singleton_right]; simp)
        rw [hM]; convert this using 1; rw [iSup_singleton]
      have hXE : Measurable[external t x ρ]
          (fun ω => fun j : Fin t => ((fun i => x j.val i ω), ρ j.val ω)) := comap_measurable _
      have hxE : ∀ j (hj : j < t) i, Measurable[external t x ρ] (x j i) := fun j hj i =>
        Measurable.comp (g := fun f : Fin t → (Fin n → ℝ) × ℝ => (f ⟨j, hj⟩).1 i) (by fun_prop) hXE
      have hρE : ∀ j (hj : j < t), Measurable[external t x ρ] (ρ j) := fun j hj =>
        Measurable.comp (g := fun f : Fin t → (Fin n → ℝ) × ℝ => (f ⟨j, hj⟩).2) (by fun_prop) hXE
      have hwE : ∀ j ≤ t, ∀ i, Measurable[external t x ρ] (w j i) := by
        intro j; induction j with
        | zero =>
          intro _ i
          have : w 0 i = fun _ => w1 i := funext (hw0 i)
          rw [this]; exact measurable_const
        | succ j ih =>
          intro hj i
          have : w (j+1) i = fun ω => if x j i ω = ρ j ω then w j i ω else 0 :=
            funext (hwS j (by omega) i)
          rw [this]
          exact Measurable.ite (measurableSet_eq_fun (hxE j (by omega) i) (hρE j (by omega)))
            (ih (by omega) i) measurable_const
      have hkey : ∀ k (hk : k < t) (g a b : Ω → ℝ), Measurable[M k] g → Measurable[M k] a →
          Measurable[M k] b → (∀ ω, 0 ≤ a ω ∧ a ω ≤ b ω ∧ b ω ≤ 1) → Integrable g P →
          ∫ ω, g ω * (if a ω < r k ω ∧ r k ω ≤ b ω then 1 else 0) ∂P
            = ∫ ω, g ω * (b ω - a ω) ∂P := by
        intro k hk g a b hg ha hb hab hgi
        have hY : Measurable[M k] (fun ω => (g ω, a ω, b ω)) := hg.prodMk (ha.prodMk hb)
        have hY' : Measurable (fun ω => (g ω, a ω, b ω)) := hY.mono (hMle k) le_rfl
        have hr : Measurable (r k) := hrun.coins_measurable k hk
        have hI : ProbabilityTheory.IndepFun (fun ω => (g ω, a ω, b ω)) (r k) P :=
          ProbabilityTheory.indep_of_indep_of_le_left (hMind k hk) hY.comap_le
        have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hY'.aemeasurable
          hr.aemeasurable).1 hI
        let G : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun p =>
          p.1.1 * (if p.1.2.1 < p.2 ∧ p.2 ≤ p.1.2.2 then 1 else 0)
        have hGm : Measurable G := by
          apply Measurable.mul (by fun_prop)
          apply Measurable.ite _ measurable_const measurable_const
          exact (measurableSet_lt (f := fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.2.1) (g := fun p => p.2)
            (by fun_prop) (by fun_prop)).inter
            (measurableSet_le (f := fun p : (ℝ × ℝ × ℝ) × ℝ => p.2) (g := fun p => p.1.2.2)
            (by fun_prop) (by fun_prop))
        have h1 : ∫ ω, g ω * (if a ω < r k ω ∧ r k ω ≤ b ω then 1 else 0) ∂P
            = ∫ p, G p ∂(P.map (fun ω => ((g ω, a ω, b ω), r k ω))) := by
          rw [integral_map (hY'.prodMk hr).aemeasurable hGm.aestronglyMeasurable]
        have hinner : ∀ y : ℝ × ℝ × ℝ, ∫ u, G (y, u) ∂(P.map (r k))
            = y.1 * (volume (Set.Ioc y.2.1 y.2.2 ∩ Set.Icc 0 1)).toReal := by
          intro y
          rw [hrun.coins_uniform k hk]
          simp only [G]
          rw [integral_const_mul]
          congr 1
          have : (fun u : ℝ => if y.2.1 < u ∧ u ≤ y.2.2 then (1:ℝ) else 0)
              = (Set.Ioc y.2.1 y.2.2).indicator 1 := by
            funext u; simp [Set.indicator, Set.mem_Ioc]
          rw [this, integral_indicator_one measurableSet_Ioc]
          rw [Measure.real, Measure.restrict_apply measurableSet_Ioc]
        have hint : Integrable G ((P.map (fun ω => (g ω, a ω, b ω))).prod (P.map (r k))) := by
          have hgi' : Integrable (fun y : ℝ × ℝ × ℝ => y.1) (P.map (fun ω => (g ω, a ω, b ω))) :=
            (integrable_map_measure (by fun_prop) hY'.aemeasurable).2 hgi
          refine Integrable.mono' (hgi'.norm.comp_fst _) hGm.aestronglyMeasurable ?_
          refine Filter.Eventually.of_forall fun p => ?_
          simp only [G, norm_mul]
          split_ifs <;> simp
        rw [h1, hmap, integral_prod _ hint]
        have hS : MeasurableSet {y : ℝ × ℝ × ℝ | 0 ≤ y.2.1 ∧ y.2.1 ≤ y.2.2 ∧ y.2.2 ≤ 1} :=
          (measurableSet_le (f := fun y : ℝ × ℝ × ℝ => (0:ℝ)) (g := fun y => y.2.1) (by fun_prop)
            (by fun_prop)).inter
          ((measurableSet_le (f := fun y : ℝ × ℝ × ℝ => y.2.1) (g := fun y => y.2.2) (by fun_prop)
            (by fun_prop)).inter
           (measurableSet_le (f := fun y : ℝ × ℝ × ℝ => y.2.2) (g := fun y => (1:ℝ)) (by fun_prop)
            (by fun_prop)))
        have hgood : ∀ᵐ y ∂(P.map (fun ω => (g ω, a ω, b ω))),
            ∫ u, G (y, u) ∂(P.map (r k)) = y.1 * (y.2.2 - y.2.1) := by
          filter_upwards [(ae_map_iff hY'.aemeasurable hS).2 (Filter.Eventually.of_forall hab)]
            with y hy
          obtain ⟨h0, hle, h1'⟩ := hy
          rw [hinner]
          congr 1
          rw [Set.inter_eq_left.mpr, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
          intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [integral_congr_ae hgood]
        rw [integral_map hY'.aemeasurable (by fun_prop)]
      obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℕ → Ω → ℝ, c = fun j k ω =>
          (∑ i : Fin n, if i.val < k then w j i ω else 0) / ∑ i, w j i ω := ⟨_, rfl⟩
      have hc01 : ∀ j ≤ t, ∀ k ω, 0 ≤ c j k ω ∧ c j k ω ≤ 1 := by
        intro j hj k ω; rw [hcdef]
        have h1 : 0 ≤ ∑ i : Fin n, (if i.val < k then w j i ω else 0) :=
          Finset.sum_nonneg fun i _ => by split_ifs; exact hwnn j hj i ω; exact le_rfl
        have h2 : ∑ i : Fin n, (if i.val < k then w j i ω else 0) ≤ ∑ i, w j i ω :=
          Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact hwnn j hj i ω
        exact ⟨div_nonneg h1 (h1.trans h2), div_le_one_of_le₀ h2 (h1.trans h2)⟩
      have hcmono : ∀ j ≤ t, ∀ k k' ω, k ≤ k' → c j k ω ≤ c j k' ω := by
        intro j hj k k' ω hkk; rw [hcdef]; dsimp only
        have hW0 : 0 ≤ ∑ i, w j i ω := Finset.sum_nonneg fun i _ => hwnn j hj i ω
        apply div_le_div_of_nonneg_right _ hW0
        exact Finset.sum_le_sum fun i _ => by
          split_ifs with h1 h2
          · exact le_rfl
          · omega
          · exact hwnn j hj i ω
          · exact le_rfl
      have hclen : ∀ j i ω, c j (i.val + 1) ω - c j i.val ω = w j i ω / ∑ i, w j i ω := by
        intro j i ω; rw [hcdef]; dsimp only; rw [← sub_div, ← Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          have : b.val ≠ i.val := Fin.val_ne_iff.mpr hb
          by_cases h1 : b.val < i.val <;> by_cases h2 : b.val < i.val + 1 <;> simp [h1, h2] <;> omega
        · simp
      have hcE : ∀ j ≤ t, ∀ k, Measurable[external t x ρ] (c j k) := by
        intro j hj k; rw [hcdef]; dsimp only
        refine Measurable.div ?_ ?_
        · refine Finset.measurable_sum _ fun i _ => ?_
          split_ifs
          · exact hwE j hj i
          · exact measurable_const
        · exact Finset.measurable_sum _ fun i _ => hwE j hj i
      have hrpos : ∀ k < t, ∀ᵐ ω ∂P, 0 < r k ω := by
        intro k hk
        have hr : Measurable (r k) := hrun.coins_measurable k hk
        have : P (r k ⁻¹' Set.Iic 0) = 0 := by
          rw [← Measure.map_apply hr measurableSet_Iic, hrun.coins_uniform k hk,
            Measure.restrict_apply measurableSet_Iic]
          refine measure_mono_null (fun u hu => ?_) (Real.volume_singleton (a := 0))
          exact le_antisymm hu.1 hu.2.1
        refine (ae_iff).2 ?_
        convert this using 2; ext ω; simp
      have hfresh : ∀ k < t, ∀ᵐ ω ∂P, resamples lam ρ k ω → ∀ i,
          (if selected k ω = i then (1:ℝ) else 0)
            = if c k i.val ω < r k ω ∧ r k ω ≤ c k (i.val + 1) ω then 1 else 0 := by
        intro k hk
        filter_upwards [hrun.fresh_choice k hk, hrpos k hk] with ω hf hpos hres i
        obtain ⟨hlo, hhi⟩ := hf hres hpos
        simp only [hc, hW] at hlo hhi
        have hlo' : c k (selected k ω).val ω < r k ω := by rw [hcdef]; exact hlo
        have hhi' : r k ω ≤ c k ((selected k ω).val + 1) ω := by rw [hcdef]; exact hhi
        by_cases hs : selected k ω = i
        · subst hs; simp [hlo', hhi']
        · rw [if_neg hs, if_neg]
          rintro ⟨h1, h2⟩
          have : (selected k ω).val ≠ i.val := Fin.val_ne_iff.mpr hs
          rcases Nat.lt_or_gt_of_ne this with h | h
          · have := hcmono k hk.le ((selected k ω).val + 1) i.val ω (by omega); linarith
          · have := hcmono k hk.le (i.val + 1) (selected k ω).val ω (by omega); linarith
      -- a.s. measurability
      obtain ⟨AEM, hAEM⟩ : ∃ A : ℕ → (Ω → ℝ) → Prop, ∀ k f,
          A k f ↔ ∃ g, Measurable[M k] g ∧ f =ᵐ[P] g := ⟨_, fun _ _ => Iff.rfl⟩
      have aem_meas : ∀ k f, Measurable[M k] f → AEM k f := fun k f hf =>
        (hAEM k f).2 ⟨f, hf, Filter.EventuallyEq.rfl⟩
      have aem_ext : ∀ k f, Measurable[external t x ρ] f → AEM k f := fun k f hf =>
        aem_meas k f (hf.mono (hextM k) le_rfl)
      have aem_congr : ∀ k f f', f =ᵐ[P] f' → AEM k f' → AEM k f := by
        intro k f f' hff h
        obtain ⟨g, hg, hfg⟩ := (hAEM k f').1 h
        exact (hAEM k f).2 ⟨g, hg, hff.trans hfg⟩
      have aem_mono : ∀ k k' f, k ≤ k' → AEM k f → AEM k' f := by
        intro k k' f hk h
        obtain ⟨g, hg, hfg⟩ := (hAEM k f).1 h
        exact (hAEM k' f).2 ⟨g, hg.mono (hMmono k k' hk) le_rfl, hfg⟩
      have aem_op2 : ∀ k f g (op : ℝ → ℝ → ℝ), Measurable (fun p : ℝ × ℝ => op p.1 p.2) →
          AEM k f → AEM k g → AEM k (fun ω => op (f ω) (g ω)) := by
        intro k f g op hop hf hg
        obtain ⟨f', hf', hff⟩ := (hAEM k f).1 hf
        obtain ⟨g', hg', hgg⟩ := (hAEM k g).1 hg
        refine (hAEM k _).2 ⟨fun ω => op (f' ω) (g' ω), hop.comp (hf'.prodMk hg'), ?_⟩
        filter_upwards [hff, hgg] with ω h1 h2; rw [h1, h2]
      have aem_comp : ∀ k f (φ : ℝ → ℝ), Measurable φ → AEM k f → AEM k (fun ω => φ (f ω)) := by
        intro k f φ hφ hf
        obtain ⟨f', hf', hff⟩ := (hAEM k f).1 hf
        refine (hAEM k _).2 ⟨fun ω => φ (f' ω), hφ.comp hf', ?_⟩
        filter_upwards [hff] with ω h1; rw [h1]
      have aem_sum : ∀ k (s : Finset (Fin n)) (f : Fin n → Ω → ℝ), (∀ i, AEM k (f i)) →
          AEM k (fun ω => ∑ i ∈ s, f i ω) := by
        intro k s f hf
        induction s using Finset.induction_on with
        | empty => simpa using aem_meas k (fun _ => (0:ℝ)) measurable_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact aem_op2 k _ _ (· + ·) (by fun_prop) (hf a) ih
      have hInd : ∀ k (hk : k < t) (i : Fin n), Measurable[M (k+1)]
          (fun ω => if c k i.val ω < r k ω ∧ r k ω ≤ c k (i.val+1) ω then (1:ℝ) else 0) := by
        intro k hk i
        have hrk : Measurable[M (k+1)] (r k) :=
          (comap_measurable (r k)).mono (hrM k (k+1) hk (by omega)) le_rfl
        have hca : Measurable[M (k+1)] (c k i.val) := (hcE k hk.le _).mono (hextM _) le_rfl
        have hcb : Measurable[M (k+1)] (c k (i.val+1)) := (hcE k hk.le _).mono (hextM _) le_rfl
        exact Measurable.ite ((measurableSet_lt hca hrk).inter (measurableSet_le hrk hcb))
          measurable_const measurable_const
      have hind1 : ∀ (φ : ℝ → ℝ → Prop) [DecidableRel φ], Measurable (fun p : ℝ × ℝ => p.1) → True :=
        fun _ _ _ => trivial
      have hSa : ∀ m, m < t → ∀ i, AEM (m+1) (fun ω => if selected m ω = i then (1:ℝ) else 0) := by
        intro m
        induction m with
        | zero =>
          intro ht i
          exact aem_congr _ _ _ (by filter_upwards [hfresh 0 ht] with ω h; exact h trivial i)
            (aem_meas _ _ (hInd 0 ht i))
        | succ m ih =>
          intro hm i
          have hNa : AEM (m+1) (fun ω => if x m (selected m ω) ω = ρ m ω then (1:ℝ) else 0) := by
            refine aem_congr _ _ (fun ω => ∑ i' : Fin n, (if selected m ω = i' then (1:ℝ) else 0) *
              (if x m i' ω = ρ m ω then (1:ℝ) else 0)) (Filter.Eventually.of_forall fun ω => ?_) ?_
            · simp only
              rw [Finset.sum_eq_single (selected m ω)]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · simp
            · refine aem_sum _ _ _ fun i' => aem_op2 _ _ _ (· * ·) (by fun_prop) (ih (by omega) i') ?_
              exact aem_ext _ _ (Measurable.ite (measurableSet_eq_fun (hxE m (by omega) i')
                (hρE m (by omega))) measurable_const measurable_const)
          refine aem_congr _ _ (fun ω => (if x m (selected m ω) ω = ρ m ω then (1:ℝ) else 0) *
              (if selected m ω = i then (1:ℝ) else 0) +
              (1 - (if x m (selected m ω) ω = ρ m ω then (1:ℝ) else 0)) *
              (if c (m+1) i.val ω < r (m+1) ω ∧ r (m+1) ω ≤ c (m+1) (i.val+1) ω then (1:ℝ) else 0))
            ?_ ?_
          · filter_upwards [hrun.retain_choice m hm, hfresh (m+1) hm, hrun.prediction m (by omega)]
              with ω hret hfr hpred
            by_cases hl : lam m ω = ρ m ω
            · have : x m (selected m ω) ω = ρ m ω := hpred ▸ hl
              simp only [this, if_true, hret hl]; ring
            · have : x m (selected m ω) ω ≠ ρ m ω := by rwa [← hpred]
              simp only [this, if_false]; rw [hfr hl i]; ring
          · refine aem_op2 _ _ _ (· + ·) (by fun_prop) ?_ ?_
            · exact aem_op2 _ _ _ (· * ·) (by fun_prop) (aem_mono _ _ _ (by omega) hNa)
                (aem_mono _ _ _ (by omega) (ih (by omega) i))
            · exact aem_op2 _ _ _ (· * ·) (by fun_prop)
                (aem_comp _ _ (fun y => 1 - y) (by fun_prop) (aem_mono _ _ _ (by omega) hNa))
                (aem_meas _ _ (hInd (m+1) hm i))
      have hlama : ∀ m < t, AEM (m+1) (lam m) := by
        intro m hm
        refine aem_congr _ _ (fun ω => ∑ i : Fin n, (if selected m ω = i then (1:ℝ) else 0) * x m i ω)
          ?_ (aem_sum _ _ _ fun i => aem_op2 _ _ _ (· * ·) (by fun_prop) (hSa m hm i)
            (aem_ext _ _ (hxE m hm i)))
        filter_upwards [hrun.prediction m hm] with ω hpred
        rw [Finset.sum_eq_single (selected m ω)]
        · simp [hpred]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      have hEa : ∀ j ≤ t, ∀ v : ℕ → ℝ,
          AEM j (fun ω => ∏ m ∈ Finset.range j, if lam m ω = v m then (1:ℝ) else 0) := by
        intro j; induction j with
        | zero => intro _ v; simpa using aem_meas 0 (fun _ => (1:ℝ)) measurable_const
        | succ j ih =>
          intro hj v
          simp_rw [Finset.prod_range_succ]
          refine aem_op2 _ _ _ (· * ·) (by fun_prop) (aem_mono _ _ _ (by omega) (ih (by omega) v)) ?_
          exact aem_comp _ _ (fun y => if y = v j then (1:ℝ) else 0)
            (Measurable.ite (measurableSet_singleton (v j)) measurable_const measurable_const)
            (hlama j (by omega))
      have hInt : ∀ k f, AEM k f → (∃ C, ∀ ω, |f ω| ≤ C) → Integrable f P := by
        intro k f hf ⟨C, hC⟩
        obtain ⟨g, hg, hfg⟩ := (hAEM k f).1 hf
        refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun ω => ?_)
        · exact ((hg.mono (hMle k) le_rfl).aestronglyMeasurable).congr hfg.symm
        · simpa [Real.norm_eq_abs] using hC ω
      have hextle : external t x ρ ≤ ‹MeasurableSpace Ω› := hmf_le none
      have hb : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb' => by
        rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb'
      have hbi : ∀ (p : Prop) [Decidable p], |(if p then (1:ℝ) else 0)| ≤ 1 := by
        intro p _; split_ifs <;> simp
      have hI1 : ∀ f : Ω → ℝ, Measurable f → (∀ ω, |f ω| ≤ 1) → Integrable f P := fun f hf h1 =>
        Integrable.of_bound hf.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using h1 ω)
      have hsum_le : ∀ j ≤ t, ∀ i ω, w j i ω ≤ ∑ i', w j i' ω := fun j hj i ω =>
        Finset.single_le_sum (f := fun i' => w j i' ω) (fun i' _ => hwnn j hj i' ω) (Finset.mem_univ i)
      have hq01 : ∀ j ≤ t, ∀ i ω, 0 ≤ w j i ω / ∑ i', w j i' ω ∧ w j i ω / ∑ i', w j i' ω ≤ 1 := by
        intro j hj i ω
        have h0 := hwnn j hj i ω
        have h1 := hsum_le j hj i ω
        exact ⟨div_nonneg h0 (h0.trans h1), div_le_one_of_le₀ h1 (h0.trans h1)⟩
      have hqb : ∀ j ≤ t, ∀ i ω, |w j i ω / ∑ i', w j i' ω| ≤ 1 := fun j hj i ω => by
        rw [abs_le]; constructor <;> linarith [hq01 j hj i ω]
      have hqE : ∀ j ≤ t, ∀ i, Measurable[external t x ρ] (fun ω => w j i ω / ∑ i', w j i' ω) :=
        fun j hj i => (hwE j hj i).div (Finset.measurable_sum _ fun i' _ => hwE j hj i')
      have hxb : ∀ j < t, ∀ i ω, |x j i ω| ≤ 1 := fun j hj i ω => by
        rw [abs_le]; constructor <;> linarith [hx01 j hj i ω]
      have hindm : ∀ (p : Ω → Prop) [DecidablePred p], MeasurableSet {ω | p ω} →
          Measurable (fun ω => if p ω then (1:ℝ) else 0) := fun p _ hp =>
        Measurable.ite hp measurable_const measurable_const
      have hselm : ∀ k < t, ∀ i, Measurable (fun ω => if selected k ω = i then (1:ℝ) else 0) :=
        fun k hk i => hindm _ (hrun.selected_measurable k hk (measurableSet_singleton i))
      obtain ⟨E, hE⟩ : ∃ E : ℕ → (ℕ → ℝ) → Ω → ℝ, E = fun k v ω =>
          ∏ m ∈ Finset.range k, if lam m ω = v m then (1:ℝ) else 0 := ⟨_, rfl⟩
      have hEb : ∀ k v ω, |E k v ω| ≤ 1 := by
        intro k v ω; rw [hE]; dsimp only
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.prod_range_succ]; exact hb _ _ ih (hbi _)
      have hEm : ∀ k ≤ t, ∀ v, Measurable (E k v) := by
        intro k hk v; rw [hE]; dsimp only
        exact Finset.measurable_prod _ fun m hm => hindm _
          (measurableSet_eq_fun (hlm m (by simp at hm; omega)) measurable_const)
      have hEaem : ∀ k ≤ t, ∀ v, AEM k (E k v) := by
        intro k hk v; rw [hE]; exact hEa k hk v
      have hEsucc : ∀ k v ω, E (k+1) v ω = E k v ω * (if lam k ω = v k then (1:ℝ) else 0) := by
        intro k v ω; rw [hE]; dsimp only; rw [Finset.prod_range_succ]
      have hfI : ∀ k < t, ∀ (h : Ω → ℝ), AEM k h → (∃ C, ∀ ω, |h ω| ≤ C) → ∀ i : Fin n,
          ∫ ω, h ω * (if c k i.val ω < r k ω ∧ r k ω ≤ c k (i.val+1) ω then (1:ℝ) else 0) ∂P
            = ∫ ω, h ω * (w k i ω / ∑ i', w k i' ω) ∂P := by
        intro k hk h hh hC i
        obtain ⟨g, hg, hhg⟩ := (hAEM k h).1 hh
        have hgi : Integrable g P := (hInt k h hh hC).congr hhg
        rw [integral_congr_ae (g := fun ω => g ω *
          (if c k i.val ω < r k ω ∧ r k ω ≤ c k (i.val+1) ω then (1:ℝ) else 0))
          (by filter_upwards [hhg] with ω hω; rw [hω]),
          hkey k hk g (c k i.val) (c k (i.val+1)) hg
          ((hcE k hk.le _).mono (hextM k) le_rfl) ((hcE k hk.le _).mono (hextM k) le_rfl)
          (fun ω => ⟨(hc01 k hk.le _ ω).1, hcmono k hk.le _ _ ω (by omega), (hc01 k hk.le _ ω).2⟩) hgi]
        simp_rw [hclen]
        exact integral_congr_ae (by filter_upwards [hhg] with ω hω; rw [hω])
      have hS : ∀ k < t, ∀ (e : Ω → ℝ), Measurable[external t x ρ] e → (∀ ω, |e ω| ≤ 1) →
          ∀ (v : ℕ → ℝ) (i : Fin n),
          ∫ ω, e ω * E k v ω * (if selected k ω = i then (1:ℝ) else 0) ∂P
            = ∫ ω, e ω * E k v ω * (w k i ω / ∑ i', w k i' ω) ∂P := by
        intro k
        induction k with
        | zero =>
          intro hk e he he1 v i
          have hE0 : ∀ ω, E 0 v ω = 1 := by intro ω; simp [hE]
          simp only [hE0, mul_one]
          rw [integral_congr_ae (g := fun ω => e ω *
            (if c 0 i.val ω < r 0 ω ∧ r 0 ω ≤ c 0 (i.val+1) ω then (1:ℝ) else 0))
            (by filter_upwards [hfresh 0 hk] with ω hω; rw [hω trivial i])]
          exact hfI 0 hk e (aem_ext 0 e he) ⟨1, he1⟩ i
        | succ k ih =>
          intro hk e he he1 v i
          have hk' : k < t := by omega
          have hsplit : ∀ᵐ ω ∂P, (if selected (k+1) ω = i then (1:ℝ) else 0)
              = (if lam k ω = ρ k ω then (1:ℝ) else 0) * (if selected k ω = i then (1:ℝ) else 0)
                + (1 - (if lam k ω = ρ k ω then (1:ℝ) else 0)) *
                  (if c (k+1) i.val ω < r (k+1) ω ∧ r (k+1) ω ≤ c (k+1) (i.val+1) ω
                    then (1:ℝ) else 0) := by
            filter_upwards [hrun.retain_choice k hk, hfresh (k+1) hk] with ω hret hfr
            by_cases hl : lam k ω = ρ k ω
            · simp only [hl, if_true, hret hl]; ring
            · simp only [hl, if_false]; rw [hfr hl i]; ring
          have hbi' : ∀ (p : Prop) [Decidable p], |1 - (if p then (1:ℝ) else 0)| ≤ 1 := by
            intro p _; split_ifs <;> simp
          have hlE : Measurable (fun ω => (if lam k ω = v k then (1:ℝ) else 0)) :=
            hindm _ (measurableSet_eq_fun (hlm k hk') measurable_const)
          have hNm : Measurable (fun ω => (if lam k ω = ρ k ω then (1:ℝ) else 0)) :=
            hindm _ (measurableSet_eq_fun (hlm k hk') (hρm k hk'))
          have hxvE : ∀ i' : Fin n, Measurable[external t x ρ]
              (fun ω => (if x k i' ω = v k then (1:ℝ) else 0)) := fun i' =>
            Measurable.ite (measurableSet_eq_fun (hxE k hk' i') measurable_const)
              measurable_const measurable_const
          have hxρE : ∀ i' : Fin n, Measurable[external t x ρ]
              (fun ω => (if x k i' ω = ρ k ω then (1:ℝ) else 0)) := fun i' =>
            Measurable.ite (measurableSet_eq_fun (hxE k hk' i') (hρE k hk'))
              measurable_const measurable_const
          have heE : Measurable e := he.mono hextle le_rfl
          have hIm : Measurable (fun ω => (if c (k+1) i.val ω < r (k+1) ω ∧
              r (k+1) ω ≤ c (k+1) (i.val+1) ω then (1:ℝ) else 0)) :=
            (hInd (k+1) hk i).mono (hMle _) le_rfl
          -- the "kept" test function
          have he'E : ∀ i' : Fin n, Measurable[external t x ρ] (fun ω => e ω *
              (if x k i' ω = v k then (1:ℝ) else 0) * (if x k i' ω = ρ k ω then (1:ℝ) else 0)) :=
            fun i' => (he.mul (hxvE i')).mul (hxρE i')
          have he'b : ∀ i' : Fin n, ∀ ω, |e ω * (if x k i' ω = v k then (1:ℝ) else 0) *
              (if x k i' ω = ρ k ω then (1:ℝ) else 0)| ≤ 1 :=
            fun i' ω => hb _ _ (hb _ _ (he1 ω) (hbi _)) (hbi _)
          -- the "resampled" test function
          have hgA : AEM (k+1) (fun ω => e ω * E k v ω * (if lam k ω = v k then (1:ℝ) else 0) *
              (1 - (if lam k ω = ρ k ω then (1:ℝ) else 0))) := by
            refine aem_op2 _ _ _ (· * ·) (by fun_prop) ?_ ?_
            · refine aem_op2 _ _ _ (· * ·) (by fun_prop) ?_ ?_
              · exact aem_op2 _ _ _ (· * ·) (by fun_prop) (aem_ext _ _ he)
                  (aem_mono _ _ _ (by omega) (hEaem k hk'.le v))
              · exact aem_comp _ _ (fun y => if y = v k then (1:ℝ) else 0)
                  (Measurable.ite (measurableSet_singleton (v k)) measurable_const measurable_const)
                  (hlama k hk')
            · exact aem_op2 _ _ _ (fun a b => 1 - if a = b then (1:ℝ) else 0)
                (measurable_const.sub (Measurable.ite (measurableSet_eq_fun measurable_fst
                  measurable_snd) measurable_const measurable_const))
                (hlama k hk') (aem_ext _ _ (hρE k hk'))
          have hgAb : ∀ ω, |e ω * E k v ω * (if lam k ω = v k then (1:ℝ) else 0) *
              (1 - (if lam k ω = ρ k ω then (1:ℝ) else 0))| ≤ 1 :=
            fun ω => hb _ _ (hb _ _ (hb _ _ (he1 ω) (hEb _ _ ω)) (hbi _)) (hbi' _)
          have hgAm : Measurable (fun ω => e ω * E k v ω * (if lam k ω = v k then (1:ℝ) else 0) *
              (1 - (if lam k ω = ρ k ω then (1:ℝ) else 0))) :=
            ((heE.mul (hEm k hk'.le v)).mul hlE).mul (measurable_const.sub hNm)
          simp_rw [hEsucc]
          -- LHS
          have hL : ∫ ω, e ω * (E k v ω * (if lam k ω = v k then (1:ℝ) else 0)) *
                (if selected (k+1) ω = i then (1:ℝ) else 0) ∂P
              = ∫ ω, (e ω * (if x k i ω = v k then (1:ℝ) else 0) *
                  (if x k i ω = ρ k ω then (1:ℝ) else 0)) * E k v ω * (w k i ω / ∑ i', w k i' ω) ∂P
                + ∫ ω, (e ω * E k v ω * (if lam k ω = v k then (1:ℝ) else 0) *
                  (1 - (if lam k ω = ρ k ω then (1:ℝ) else 0))) *
                    (w (k+1) i ω / ∑ i', w (k+1) i' ω) ∂P := by
            rw [← ih hk' _ (he'E i) (he'b i) v i, ← hfI (k+1) hk _ hgA ⟨1, hgAb⟩ i,
              ← integral_add]
            · refine integral_congr_ae ?_
              filter_upwards [hsplit, hrun.prediction k hk'] with ω hsp hpred
              rw [hsp]
              by_cases hs : selected k ω = i
              · have : lam k ω = x k i ω := hs ▸ hpred
                simp only [hs, this, if_true]; ring
              · simp only [hs, if_false]; ring
            · exact hI1 _ (((he'E i).mono hextle le_rfl).mul (hEm k hk'.le v) |>.mul (hselm k hk' i))
                fun ω => hb _ _ (hb _ _ (he'b i ω) (hEb _ _ ω)) (hbi _)
            · exact hI1 _ (hgAm.mul hIm) fun ω => hb _ _ (hgAb ω) (hbi _)
          have hq'E := hqE (k+1) hk.le i
          have hR1 : ∫ ω, e ω * (E k v ω * (if lam k ω = v k then (1:ℝ) else 0)) *
                (if lam k ω = ρ k ω then (1:ℝ) else 0) * (w (k+1) i ω / ∑ i', w (k+1) i' ω) ∂P
              = ∫ ω, (e ω * (if x k i ω = v k then (1:ℝ) else 0) *
                  (if x k i ω = ρ k ω then (1:ℝ) else 0)) * E k v ω *
                    (w k i ω / ∑ i', w k i' ω) ∂P := by
            have step1 : ∫ ω, e ω * (E k v ω * (if lam k ω = v k then (1:ℝ) else 0)) *
                (if lam k ω = ρ k ω then (1:ℝ) else 0) * (w (k+1) i ω / ∑ i', w (k+1) i' ω) ∂P
                = ∑ i' : Fin n, ∫ ω, (e ω * (if x k i' ω = v k then (1:ℝ) else 0) *
                  (if x k i' ω = ρ k ω then (1:ℝ) else 0) * (w (k+1) i ω / ∑ i', w (k+1) i' ω))
                    * E k v ω * (if selected k ω = i' then (1:ℝ) else 0) ∂P := by
              rw [← integral_finsetSum]
              · refine integral_congr_ae ?_
                filter_upwards [hrun.prediction k hk'] with ω hpred
                generalize (w (k + 1) i ω / ∑ i', w (k + 1) i' ω) = q
                rw [Finset.sum_eq_single (selected k ω)]
                · rw [← hpred, if_pos rfl]; ring
                · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
                · simp
              · intro i' _
                exact hI1 _ ((((he'E i').mul hq'E).mono hextle le_rfl).mul (hEm k hk'.le v) |>.mul
                  (hselm k hk' i'))
                  fun ω => hb _ _ (hb _ _ (hb _ _ (he'b i' ω) (hqb _ hk.le i ω)) (hEb _ _ ω)) (hbi _)
            have step2 : ∑ i' : Fin n, ∫ ω, (e ω * (if x k i' ω = v k then (1:ℝ) else 0) *
                  (if x k i' ω = ρ k ω then (1:ℝ) else 0) * (w (k+1) i ω / ∑ i', w (k+1) i' ω))
                    * E k v ω * (if selected k ω = i' then (1:ℝ) else 0) ∂P
                = ∑ i' : Fin n, ∫ ω, (e ω * (if x k i' ω = v k then (1:ℝ) else 0) *
                  (if x k i' ω = ρ k ω then (1:ℝ) else 0) * (w (k+1) i ω / ∑ i', w (k+1) i' ω))
                    * E k v ω * (w k i' ω / ∑ i', w k i' ω) ∂P :=
              Finset.sum_congr rfl fun i' _ => ih hk' _ ((he'E i').mul hq'E)
                (fun ω => hb _ _ (he'b i' ω) (hqb _ hk.le i ω)) v i'
            rw [step1, step2, ← integral_finsetSum]
            · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
              have key : ∀ i' : Fin n, (if x k i' ω = v k then (1:ℝ) else 0) *
                  (if x k i' ω = ρ k ω then (1:ℝ) else 0) * w k i' ω
                  = (if ρ k ω = v k then (1:ℝ) else 0) * w (k+1) i' ω := by
                intro i'; rw [hwS k hk' i']
                by_cases hx : x k i' ω = ρ k ω
                · simp [hx]
                · simp [hx]
              have hqW : w (k+1) i ω / (∑ i', w (k+1) i' ω) * (∑ i', w (k+1) i' ω) = w (k+1) i ω := by
                by_cases hW0 : (∑ i', w (k+1) i' ω) = 0
                · have : w (k+1) i ω = 0 :=
                    le_antisymm (hW0 ▸ hsum_le _ hk.le i ω) (hwnn _ hk.le i ω)
                  simp [this]
                · exact div_mul_cancel₀ _ hW0
              simp only
              calc _ = (e ω * (w (k+1) i ω / ∑ i', w (k+1) i' ω) * E k v ω / ∑ i', w k i' ω) *
                    ∑ i' : Fin n, ((if x k i' ω = v k then (1:ℝ) else 0) *
                      (if x k i' ω = ρ k ω then (1:ℝ) else 0) * w k i' ω) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
                _ = (e ω * E k v ω / ∑ i', w k i' ω) * ((if ρ k ω = v k then (1:ℝ) else 0) *
                    (w (k+1) i ω / (∑ i', w (k+1) i' ω) * (∑ i', w (k+1) i' ω))) := by
                    simp_rw [key]; rw [← Finset.mul_sum]; ring
                _ = _ := by rw [hqW, ← key i]; ring
            · intro i' _
              exact hI1 _ ((((he'E i').mul hq'E).mono hextle le_rfl).mul (hEm k hk'.le v) |>.mul
                ((hqE k hk'.le i').mono hextle le_rfl))
                fun ω => hb _ _ (hb _ _ (hb _ _ (he'b i' ω) (hqb _ hk.le i ω)) (hEb _ _ ω))
                  (hqb _ hk'.le i' ω)
          rw [hL, ← hR1, ← integral_add]
          · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
          · exact hI1 _ (((heE.mul ((hEm k hk'.le v).mul hlE)).mul hNm).mul
              (hq'E.mono hextle le_rfl))
              fun ω => hb _ _ (hb _ _ (hb _ _ (he1 ω) (hb _ _ (hEb _ _ ω) (hbi _))) (hbi _))
                (hqb _ hk.le i ω)
          · exact hI1 _ (hgAm.mul (hq'E.mono hextle le_rfl)) fun ω => hb _ _ (hgAb ω) (hqb _ hk.le i ω)
      have hγf : ∀ k, WeightedMajority.Randomized.gamma w1 F x ρ k
          = fun ω => ∑ i, (w k i ω / ∑ i', w k i' ω) * x k i ω := by
        intro k; funext ω; rw [hγ, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      have hK : ∀ k < t, ∀ (e : Ω → ℝ), Measurable[external t x ρ] e → (∀ ω, |e ω| ≤ 1) →
          ∀ (v : ℕ → ℝ), ∫ ω, e ω * E k v ω * lam k ω ∂P
            = ∫ ω, e ω * E k v ω * WeightedMajority.Randomized.gamma w1 F x ρ k ω ∂P := by
        intro k hk e he he1 v
        have heE : Measurable e := he.mono hextle le_rfl
        have hexE : ∀ i, Measurable[external t x ρ] (fun ω => e ω * x k i ω) :=
          fun i => he.mul (hxE k hk i)
        have hexb : ∀ i ω, |e ω * x k i ω| ≤ 1 := fun i ω => hb _ _ (he1 ω) (hxb k hk i ω)
        have h1 : ∫ ω, e ω * E k v ω * lam k ω ∂P = ∑ i : Fin n, ∫ ω, (e ω * x k i ω) * E k v ω *
            (if selected k ω = i then (1:ℝ) else 0) ∂P := by
          rw [← integral_finsetSum]
          · refine integral_congr_ae ?_
            filter_upwards [hrun.prediction k hk] with ω hpred
            rw [Finset.sum_eq_single (selected k ω)]
            · rw [hpred, if_pos rfl]; ring
            · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
            · simp
          · intro i _
            exact hI1 _ ((((hexE i).mono hextle le_rfl).mul (hEm k hk.le v)).mul (hselm k hk i))
              fun ω => hb _ _ (hb _ _ (hexb i ω) (hEb _ _ ω)) (hbi _)
        rw [h1, Finset.sum_congr rfl fun i _ => hS k hk _ (hexE i) (hexb i) v i,
          ← integral_finsetSum]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [hγf, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        · intro i _
          exact hI1 _ ((((hexE i).mono hextle le_rfl).mul (hEm k hk.le v)).mul
            ((hqE k hk.le i).mono hextle le_rfl))
            fun ω => hb _ _ (hb _ _ (hexb i ω) (hEb _ _ ω)) (hqb _ hk.le i ω)
      intro j hj
      have hγm : Measurable[external t x ρ] (WeightedMajority.Randomized.gamma w1 F x ρ j) := by
        rw [hγf]; exact Finset.measurable_sum _ fun i _ => (hqE j hj.le i).mul (hxE j hj i)
      have hγint : Integrable (WeightedMajority.Randomized.gamma w1 F x ρ j) P := by
        rw [hγf]
        exact integrable_finset_sum _ fun i _ => hI1 _
          (((hqE j hj.le i).mul (hxE j hj i)).mono hextle le_rfl)
          fun ω => hb _ _ (hqb _ hj.le i ω) (hxb j hj i ω)
      have hLm : Measurable (fun ω => fun m : Fin j => lam m.val ω) :=
        measurable_pi_lambda _ fun m => hlm m.val (by have := m.2; omega)
      have hG : external t x ρ ⊔ pastPredictions j lam ≤ ‹MeasurableSpace Ω› :=
        sup_le hextle hLm.comap_le
      refine (ae_eq_condExp_of_forall_setIntegral_eq hG ?_ ?_ ?_ ?_).symm
      · exact hI1 _ (hlm j hj) fun ω => by rcases hl01 j hj ω with h | h <;> simp [h]
      · intro s _ _; exact hγint.integrableOn
      · intro s hs _
        have hs' : MeasurableSet[MeasurableSpace.comap (fun ω =>
            ((fun j' : Fin t => ((fun i => x j'.val i ω), ρ j'.val ω)),
              (fun m : Fin j => lam m.val ω))) inferInstance] s := by
          exact (MeasurableSpace.comap_prodMk _ _).ge s hs
        have hsm : MeasurableSet s := hG _ hs
        obtain ⟨S, hSm, rfl⟩ := hs'
        obtain ⟨bR, hbR⟩ : ∃ bR : (Fin j → Bool) → Fin j → ℝ,
            bR = fun b m => if b m then (1:ℝ) else 0 := ⟨_, rfl⟩
        obtain ⟨vb, hvb⟩ : ∃ vb : (Fin j → Bool) → ℕ → ℝ,
            vb = fun b m => if h : m < j then (if b ⟨m, h⟩ then (1:ℝ) else 0) else 0 := ⟨_, rfl⟩
        obtain ⟨eb, heb⟩ : ∃ eb : (Fin j → Bool) → Ω → ℝ, eb = fun b ω =>
            if ((fun j' : Fin t => ((fun i => x j'.val i ω), ρ j'.val ω)), bR b) ∈ S
              then (1:ℝ) else 0 := ⟨_, rfl⟩
        have hebm : ∀ b, Measurable[external t x ρ] (eb b) := by
          intro b; rw [heb]
          exact Measurable.ite (hXE (measurable_prodMk_right hSm)) measurable_const measurable_const
        have hebb : ∀ b ω, |eb b ω| ≤ 1 := by intro b ω; rw [heb]; exact hbi _
        have hdec : ∀ (f : Ω → ℝ) ω, ((fun ω =>
            ((fun j' : Fin t => ((fun i => x j'.val i ω), ρ j'.val ω)),
              (fun m : Fin j => lam m.val ω))) ⁻¹' S).indicator f ω
            = ∑ b : Fin j → Bool, eb b ω * E j (vb b) ω * f ω := by
          intro f ω
          obtain ⟨b0, hb0⟩ : ∃ b0 : Fin j → Bool, b0 = fun m => decide (lam m.val ω = 1) :=
            ⟨_, rfl⟩
          have hEb0 : ∀ b, E j (vb b) ω = if b = b0 then 1 else 0 := by
            intro b; rw [hE]; dsimp only
            split_ifs with hbb
            · subst hbb
              apply Finset.prod_eq_one; intro m hm
              have hm' : m < j := Finset.mem_range.1 hm
              rw [if_pos]; rw [hvb]; dsimp only; rw [dif_pos hm']
              rw [hb0]; dsimp only
              rcases hl01 m (by omega) ω with h | h <;> simp [h]
            · obtain ⟨m, hm⟩ := Function.ne_iff.1 hbb
              apply Finset.prod_eq_zero (Finset.mem_range.2 m.2)
              rw [if_neg]; rw [hvb]; dsimp only; rw [dif_pos m.2]
              intro heq; apply hm
              have heq' : lam m.val ω = if b m then 1 else 0 := heq
              rw [hb0]; dsimp only
              cases hbm : b m <;> rw [hbm] at heq' <;> simp only [if_true, if_false, Bool.false_eq_true] at heq' <;> simp [heq']
          have hL0 : (fun m : Fin j => lam m.val ω) = bR b0 := by
            funext m; rw [hbR]; dsimp only
            rw [hb0]; dsimp only
            rcases hl01 m (by omega) ω with h | h <;> simp [h]
          rw [Finset.sum_eq_single b0]
          · rw [hEb0, if_pos rfl, heb, Set.indicator_apply]; dsimp only
            rw [Set.mem_preimage, hL0]
            split_ifs <;> simp
          · intro b _ hb; rw [hEb0, if_neg hb]; ring
          · simp
        rw [← integral_indicator hsm, ← integral_indicator hsm]
        simp_rw [hdec]
        have hγb : ∀ ω, |WeightedMajority.Randomized.gamma w1 F x ρ j ω| ≤ 1 := by
          intro ω; rw [hγf]; dsimp only; rw [abs_le]
          have h0 : 0 ≤ ∑ i, (w j i ω / ∑ i', w j i' ω) * x j i ω :=
            Finset.sum_nonneg fun i _ => mul_nonneg (hq01 j hj.le i ω).1 (hx01 j hj i ω).1
          have h1 : ∑ i, (w j i ω / ∑ i', w j i' ω) * x j i ω ≤ ∑ i, (w j i ω / ∑ i', w j i' ω) :=
            Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hq01 j hj.le i ω).1 (hx01 j hj i ω).2
          have h2 : ∑ i, (w j i ω / ∑ i', w j i' ω) ≤ 1 := by
            rw [← Finset.sum_div]
            exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun i _ => hwnn j hj.le i ω)
          constructor <;> linarith
        have hlb : ∀ ω, |lam j ω| ≤ 1 := fun ω => by rcases hl01 j hj ω with h | h <;> simp [h]
        rw [integral_finsetSum, integral_finsetSum]
        · exact Finset.sum_congr rfl fun b _ => (hK j hj (eb b) (hebm b) (hebb b) (vb b)).symm
        all_goals intro b _
        all_goals first
          | exact hI1 _ ((((hebm b).mono hextle le_rfl).mul (hEm j hj.le _)).mul (hlm j hj))
              fun ω => hb _ _ (hb _ _ (hebb b ω) (hEb _ _ ω)) (hlb ω)
          | exact hI1 _ ((((hebm b).mono hextle le_rfl).mul (hEm j hj.le _)).mul
              (hγm.mono hextle le_rfl))
              fun ω => hb _ _ (hb _ _ (hebb b ω) (hEb _ _ ω)) (hγb ω)
      · have hγG : Measurable[external t x ρ ⊔ pastPredictions j lam]
            (WeightedMajority.Randomized.gamma w1 F x ρ j) := hγm.mono le_sup_left le_rfl
        exact hγG.aestronglyMeasurable
