-- Prove2me | solution 1 for TabooRegen.Supplement.remark_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:54:37.094127+00:00
-- url     : https://prove2.me/submissions/c3bd6c32-50e5-4ab3-b70f-0dbd34504fb0

import Mathlib
import Definitions.hex_96.hex_a4.Def_TabooRegen_Supplement_Classical

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

open TabooRegen
open TabooRegen.Supplement

open TabooRegen TabooRegen.Model

/-- **Remark 2** (Glynn & Thorisson, Limit Theory for Taboo-Regenerative Processes, Queueing
Systems 46 (2004), p.275). Any classically regenerative process is automatically
taboo-regenerative in the wide sense (regardless of the choice of `A`).

**Formalization Note.** Classical regeneration (Definition 1, p.273) is `IsClassicallyRegen`: the
unkilled cycles `W′` are independent and `W′₁, W′₂, …` identically distributed, and the model's
times are their killed version under the taboo convention (p.275). Wide-sense taboo regeneration is
the published `IsWideSenseTabooRegen` (Definition 2) for the same model. `A` is arbitrary, a delay is
allowed, and none of A1–A9 is assumed. `S` is Polish with its Borel σ-algebra (the paper's standing
assumption, p.272). -/
theorem solution {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
    [BorelSpace S] {A : Set S} {Ω : Type*} [MeasurableSpace Ω] (M : Model S A Ω)
    (hcl : IsClassicallyRegen M) : M.IsWideSenseTabooRegen := by
      classical
      obtain ⟨T', hT'm, hT'lt, hT, W', hW'm, hW'eq, hind, hid⟩ := hcl
      have hP := M.isProb
      have hval : ∀ t, Measurable (fun w : Path S => w.1 t) := fun t =>
        (measurable_pi_apply t).comp (fun s hs => ⟨s, hs, rfl⟩)
      haveI hBor : BorelSpace (S ⊕ Unit) := by
        refine ⟨le_antisymm ?_ ?_⟩
        · intro s hs
          rw [measurableSet_sum_iff] at hs
          have h1 : MeasurableSet[borel (S ⊕ Unit)] (Sum.inl '' (Sum.inl ⁻¹' s)) := by
            letI : MeasurableSpace (S ⊕ Unit) := borel (S ⊕ Unit)
            haveI : BorelSpace (S ⊕ Unit) := ⟨rfl⟩
            exact (Topology.IsOpenEmbedding.inl.measurableEmbedding).measurableSet_image' hs.1
          have h2 : MeasurableSet[borel (S ⊕ Unit)] (Sum.inr '' (Sum.inr ⁻¹' s)) := by
            letI : MeasurableSpace (S ⊕ Unit) := borel (S ⊕ Unit)
            haveI : BorelSpace (S ⊕ Unit) := ⟨rfl⟩
            exact (Set.toFinite _).measurableSet
          have : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
            ext x; rcases x with x | u
            · simp
            · cases u
              exact ⟨fun h => Or.inr ⟨(), h, rfl⟩, fun h => by
                rcases h with ⟨y, hy, hy'⟩ | ⟨⟨⟩, hy, -⟩
                · cases hy'
                · exact hy⟩
          rw [this]; exact h1.union h2
        · refine MeasurableSpace.generateFrom_le fun s hs => ?_
          rw [measurableSet_sum_iff]
          exact ⟨(continuous_inl.isOpen_preimage s hs).measurableSet, (Set.toFinite _).measurableSet⟩
      -- joint measurability of evaluation
      have hJE : Measurable (fun p : Path S × ℝ≥0 => p.1.1 p.2) := by
        let g : ℕ → Path S × ℝ≥0 → S ⊕ Unit := fun N p =>
          p.1.1 (((⌊p.2 * (N + 1)⌋₊ : ℝ≥0) + 1) / (N + 1))
        have hg : ∀ N, Measurable (g N) := by
          intro N
          have h1 : Measurable (fun q : Path S × ℕ => q.1.1 (((q.2 : ℝ≥0) + 1) / (N + 1))) :=
            measurable_from_prod_countable_left (fun k => by
              show Measurable (fun x : Path S => x.1 (((k:ℝ≥0)+1)/((N:ℝ≥0)+1)))
              exact hval _)
          exact h1.comp (measurable_fst.prodMk ((measurable_snd.mul_const _).nat_floor))
        refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun p => ?_)
        have hc := (p.1.2.1 p.2)
        refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => ?_⟩)
        · have hlo : ∀ N : ℕ, p.2 ≤ ((⌊p.2 * (N + 1)⌋₊ : ℝ≥0) + 1) / (N + 1) := by
            intro N
            rw [le_div_iff₀ (by positivity)]
            exact (Nat.lt_floor_add_one _).le
          have hhi : ∀ N : ℕ, ((⌊p.2 * (N + 1)⌋₊ : ℝ≥0) + 1) / (N + 1) ≤ p.2 + 1 / (N + 1) := by
            intro N
            rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
            gcongr
            exact Nat.floor_le (by positivity)
          have ht : Tendsto (fun N : ℕ => p.2 + 1 / ((N : ℝ≥0) + 1)) atTop (𝓝 p.2) := by
            rw [← NNReal.tendsto_coe]
            push_cast
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (p.2 : ℝ)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hlo hhi
        · show p.2 ≤ _
          rw [le_div_iff₀ (by positivity)]
          exact (Nat.lt_floor_add_one _).le
      -- cycle structure
      let P' : ℕ → Ω → ℝ≥0 := fun m ω => if m = 0 then 0 else T' (m - 1) ω
      have hT'mono : ∀ ω, StrictMono (fun k => T' k ω) := fun ω => strictMono_nat_of_lt_succ (hT'lt · ω)
      have hP'le : ∀ m ω, P' m ω ≤ T' m ω := by
        intro m ω; rcases m with _ | m
        · simp [P']
        · simp only [P', Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]; exact (hT'lt m ω).le
      have hW'v : ∀ m ω t, (W' m ω).1 t =
          if P' m ω + t < T' m ω then Sum.inl (M.X ω (P' m ω + t)) else Sum.inr () := by
        intro m ω t
        have hprev : prevTime (fun k ω => (T' k ω : ℝ≥0∞)) m ω = (P' m ω : ℝ≥0∞) := by
          unfold prevTime; simp only [P']; split_ifs <;> simp
        rw [hW'eq]; unfold cycleOf
        simp only [hprev, ← ENNReal.coe_add, ENNReal.coe_lt_coe, ENNReal.toNNReal_coe]
      let ℓ : Path S → ℝ≥0∞ := fun w =>
        ⨅ q : ℚ, if w.1 (Real.toNNReal q) = Sum.inr () then ENNReal.ofReal q else ⊤
      have hℓm : Measurable ℓ := by
        refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
        exact hval _ (measurableSet_singleton _)
      have hℓ : ∀ m ω, ℓ (W' m ω) = ((T' m ω - P' m ω : ℝ≥0) : ℝ≥0∞) := by
        intro m ω
        have key : ∀ t : ℝ≥0, (W' m ω).1 t = Sum.inr () ↔ T' m ω - P' m ω ≤ t := by
          intro t
          rw [hW'v]
          constructor
          · intro h; by_contra h2; rw [tsub_le_iff_left, not_le] at h2; rw [if_pos h2] at h; cases h
          · intro h; rw [tsub_le_iff_left] at h
            rw [if_neg (not_lt.2 h)]
        apply le_antisymm
        · refine le_of_forall_gt fun c hc => ?_
          obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
          refine lt_of_le_of_lt (iInf_le _ q) ?_
          rw [if_pos ((key _).2 (by exact_mod_cast hq1.le))]
          exact hq2
        · refine le_iInf fun q => ?_
          split_ifs with h
          · exact ENNReal.coe_le_coe.2 ((key _).1 h)
          · exact le_top
      have hΓ : ∀ ω (a : ℝ≥0), (a : ℝ≥0∞) ≤ M.Γ ω ↔ ∀ t < a, M.X ω t ∈ A := by
        intro ω a
        unfold Model.Γ exitTime
        simp only [le_iInf_iff]
        constructor
        · intro h t ht; by_contra hx
          have := h t ⟨_, hx, rfl⟩
          exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 ht)
        · rintro h t ⟨s, hs, hst⟩
          cases hst
          by_contra hlt; push Not at hlt
          exact hs (h t (ENNReal.coe_lt_coe.1 hlt))
      have hex : ∀ m ω, exitTime A (W' m ω).1 = ⊤ ↔
          ∀ t, P' m ω + t < T' m ω → M.X ω (P' m ω + t) ∈ A := by
        intro m ω
        unfold exitTime
        simp only [iInf_eq_top, ENNReal.coe_ne_top, imp_false, not_exists, not_and]
        constructor
        · intro h t ht; by_contra hx
          exact h t _ hx (by rw [hW'v, if_pos ht])
        · intro h t s hs hst
          rw [hW'v] at hst; split_ifs at hst with h1
          · cases hst; exact hs (h t h1)
      have hstep : ∀ m ω, ((T' (m + 1) ω : ℝ≥0∞) ≤ M.Γ ω) ↔
          ((T' m ω : ℝ≥0∞) ≤ M.Γ ω ∧ exitTime A (W' (m + 1) ω).1 = ⊤) := by
        intro m ω
        have hP : P' (m + 1) ω = T' m ω := by simp [P']
        rw [hΓ, hΓ, hex, hP]
        constructor
        · intro h
          exact ⟨fun t ht => h t (ht.trans (hT'lt m ω)), fun t ht => h _ ht⟩
        · rintro ⟨h1, h2⟩ t ht
          by_cases htm : t < T' m ω
          · exact h1 t htm
          · push Not at htm
            have := h2 (t - T' m ω) (by rwa [add_tsub_cancel_of_le htm])
            rwa [add_tsub_cancel_of_le htm] at this
      have hstep0 : ∀ ω, ((T' 0 ω : ℝ≥0∞) ≤ M.Γ ω) ↔ exitTime A (W' 0 ω).1 = ⊤ := by
        intro ω
        have hP : P' 0 ω = 0 := by simp [P']
        rw [hΓ, hex, hP]
        simp only [zero_add]
      have hTle : ∀ n ω, M.T n ω ≤ M.Γ ω ↔ (T' n ω : ℝ≥0∞) ≤ M.Γ ω := by
        intro n ω
        rw [hT]
        split_ifs with h
        · exact ⟨fun _ => h, fun _ => h⟩
        · refine ⟨fun h' => ?_, fun h' => absurd h' h⟩
          exfalso; rw [not_le] at h
          exact (not_le.2 (h.trans ENNReal.coe_lt_top)) h'
      have hTeq : ∀ k n ω, k ≤ n → (T' n ω : ℝ≥0∞) ≤ M.Γ ω → M.T k ω = T' k ω := by
        intro k n ω hk h
        rw [hT, if_pos (le_trans (by exact_mod_cast (hT'mono ω).monotone hk) h)]
      -- the map F
      let c : ℕ → (ℕ → Path S) → ℝ≥0∞ := fun k v => ∑ j ∈ Finset.range k, ℓ (v j)
      have hcm : ∀ k, Measurable (c k) := fun k =>
        Finset.measurable_sum _ fun j _ => hℓm.comp (measurable_pi_apply j)
      have hpex : ∀ (i : ℕ) (t : ℝ≥0) (v : ℕ → Path S),
          ∃ K, c i v + t < c (K + 1) v ∨ ∀ m, c (m + 1) v ≤ c i v + t := by
        intro i t v
        by_cases h : ∀ m, c (m + 1) v ≤ c i v + t
        · exact ⟨0, Or.inr h⟩
        · push Not at h
          obtain ⟨m, hm⟩ := h
          exact ⟨m, Or.inl hm⟩
      let catF : ℕ → ℝ≥0 → (ℕ → Path S) → S ⊕ Unit := fun i t v =>
        (v (Nat.find (hpex i t v))).1 ((c i v + t - c (Nat.find (hpex i t v)) v).toNNReal)
      have hcatm : ∀ i t, Measurable (catF i t) := by
        intro i t
        refine Measurable.find (f := fun K v => (v K).1 ((c i v + t - c K v).toNNReal))
          (p := fun K v => c i v + t < c (K + 1) v ∨ ∀ m, c (m + 1) v ≤ c i v + t) ?_ ?_ (hpex i t)
        · intro K
          exact hJE.comp ((measurable_pi_apply K).prodMk
            ((((hcm i).add_const _).sub (hcm K)).ennreal_toNNReal))
        · intro K
          have : {v : ℕ → Path S | c i v + t < c (K + 1) v ∨ ∀ m, c (m + 1) v ≤ c i v + t} =
              {v | c i v + t < c (K + 1) v} ∪ ⋂ m, {v | c (m + 1) v ≤ c i v + t} := by
            ext v; simp
          rw [this]
          exact (measurableSet_lt ((hcm i).add_const _) (hcm (K + 1))).union
            (MeasurableSet.iInter fun m => measurableSet_le (hcm (m + 1)) ((hcm i).add_const _))
      let F : (ℕ → Path S) → ℕ → ℝ≥0 → S ⊕ Unit := fun v i t =>
        if (∀ j < i, exitTime A (v j).1 = ⊤) then
          (if exitTime A (v i).1 = ⊤ then (v i).1 t else catF i t v) else Sum.inr ()
      have heM : ∀ j, MeasurableSet {v : ℕ → Path S | exitTime A (v j).1 = ⊤} := fun j =>
        (M.exit_measurable.comp (measurable_pi_apply j)) (measurableSet_singleton ⊤)
      have hFm : Measurable F := by
        refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun t => ?_
        refine Measurable.ite ?_ (Measurable.ite (heM i) ((hval t).comp (measurable_pi_apply i))
          (hcatm i t)) measurable_const
        have : {v : ℕ → Path S | ∀ j < i, exitTime A (v j).1 = ⊤} =
            ⋂ j ∈ Finset.range i, {v : ℕ → Path S | exitTime A (v j).1 = ⊤} := by
          ext v; simp
        rw [this]
        exact Finset.measurableSet_biInter _ fun j _ => heM j
      have hP'succ : ∀ k ω, P' (k + 1) ω = T' k ω := fun k ω => by simp [P']
      have hcorr : ∀ n ω, (T' n ω : ℝ≥0∞) ≤ M.Γ ω → (∀ B : ℝ≥0, ∃ k, B < T' k ω) →
          (fun i => (M.W (n + 1 + i) ω).1) = F (fun j => W' (n + 1 + j) ω) := by
        intro n ω hn hub
        set v : ℕ → Path S := fun j => W' (n + 1 + j) ω with hv
        have hvk : ∀ k, v k = W' (n + k + 1) ω := fun k => by
          simp only [v]; congr 1; omega
        have hcv : ∀ k, c k v = ((T' (n + k) ω - T' n ω : ℝ≥0) : ℝ≥0∞) := by
          intro k
          induction k with
          | zero => simp [c]
          | succ k ih =>
            rw [show c (k + 1) v = c k v + ℓ (v k) from Finset.sum_range_succ _ _, ih, hvk, hℓ,
              hP'succ, ← ENNReal.coe_add, show n + (k + 1) = n + k + 1 by omega]
            congr 1
            have a1 : T' n ω ≤ T' (n + k) ω := (hT'mono ω).monotone (by omega)
            have a2 : T' (n + k) ω ≤ T' (n + k + 1) ω := (hT'lt _ ω).le
            rw [add_comm]; exact tsub_add_tsub_cancel a2 a1
        have hev : ∀ i, (∀ j < i, exitTime A (v j).1 = ⊤) ↔ (T' (n + i) ω : ℝ≥0∞) ≤ M.Γ ω := by
          intro i; induction i with
          | zero => simp [hn]
          | succ i ih =>
            rw [show n + (i + 1) = (n + i) + 1 by omega, hstep, ← ih, ← hvk]
            constructor
            · intro h; exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
            · rintro ⟨h1, h2⟩ j hj
              rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
              · exact h1 j hj
              · exact h2
        funext i t
        rw [M.W_eq]
        have hprevT : prevTime M.T (n + 1 + i) ω = M.T (n + i) ω := by
          unfold prevTime; rw [if_neg (by omega)]; congr 1; omega
        unfold cycleOf; simp only [hprevT]
        simp only [F]
        by_cases hA : (T' (n + i) ω : ℝ≥0∞) ≤ M.Γ ω
        · rw [if_pos ((hev i).2 hA)]
          have hTi : M.T (n + i) ω = T' (n + i) ω := hTeq _ _ ω le_rfl hA
          rw [hTi]
          by_cases hB : exitTime A (v i).1 = ⊤
          · rw [if_pos hB]
            have hB' : (T' (n + i + 1) ω : ℝ≥0∞) ≤ M.Γ ω := (hstep _ _).2 ⟨hA, hvk i ▸ hB⟩
            have hTm : M.T (n + 1 + i) ω = T' (n + i + 1) ω := by
              rw [show n + 1 + i = n + i + 1 by omega]; exact hTeq _ _ ω le_rfl hB'
            rw [hTm, hvk, hW'v, hP'succ]
            simp only [← ENNReal.coe_add, ENNReal.coe_lt_coe, ENNReal.toNNReal_coe]
          · rw [if_neg hB]
            have hB' : ¬ (T' (n + i + 1) ω : ℝ≥0∞) ≤ M.Γ ω := fun h => hB (hvk i ▸ ((hstep _ _).1 h).2)
            have hTm : M.T (n + 1 + i) ω = ⊤ := by
              rw [show n + 1 + i = n + i + 1 by omega, hT, if_neg hB']
            rw [hTm, if_pos (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩)]
            simp only [← ENNReal.coe_add, ENNReal.toNNReal_coe]
            show _ = (v (Nat.find (hpex i t v))).1 _
            have hspec := Nat.find_spec (hpex i t v)
            have hmin : ∀ K' < Nat.find (hpex i t v),
                ¬ (c i v + t < c (K' + 1) v ∨ ∀ m, c (m + 1) v ≤ c i v + t) :=
              fun K' h => Nat.find_min (hpex i t v) h
            generalize Nat.find (hpex i t v) = K at hspec hmin ⊢
            have hab : T' n ω ≤ T' (n + i) ω := (hT'mono ω).monotone (by omega)
            have had : T' n ω ≤ T' (n + K) ω := (hT'mono ω).monotone (by omega)
            have hae : T' n ω ≤ T' (n + (K + 1)) ω := (hT'mono ω).monotone (by omega)
            have hs : c i v + t = ((T' (n + i) ω - T' n ω + t : ℝ≥0) : ℝ≥0∞) := by
              rw [hcv]; push_cast; rfl
            have hup : T' (n + i) ω - T' n ω + t < T' (n + (K + 1)) ω - T' n ω := by
              rcases hspec with h | h
              · rw [hs, hcv] at h; exact_mod_cast h
              · exfalso
                obtain ⟨k, hk⟩ := hub (T' (n + i) ω + t)
                have hk' : n + i < k := by
                  by_contra hc; push Not at hc
                  have := (hT'mono ω).monotone hc
                  exact absurd (lt_of_lt_of_le hk this) (not_lt.2 le_self_add)
                have h2 := h (k - n - 1)
                rw [hs, hcv, show n + (k - n - 1 + 1) = k by omega, ENNReal.coe_le_coe] at h2
                have hak : T' n ω ≤ T' k ω := (hT'mono ω).monotone (by omega)
                have := NNReal.coe_le_coe.2 h2
                rw [NNReal.coe_sub hak, NNReal.coe_add, NNReal.coe_sub hab] at this
                have := NNReal.coe_lt_coe.2 hk
                push_cast at this
                linarith
            have hlo : T' (n + K) ω - T' n ω ≤ T' (n + i) ω - T' n ω + t := by
              rcases Nat.eq_zero_or_pos K with h0 | hpos
              · subst h0; simp
              · have h3 := hmin (K - 1) (by omega)
                push Not at h3
                have h4 := h3.1
                rw [show K - 1 + 1 = K by omega, hs, hcv, ENNReal.coe_le_coe] at h4
                exact h4
            rw [hs, hcv, ← ENNReal.coe_sub, ENNReal.toNNReal_coe, hvk, hW'v, hP'succ]
            have e1 : (((T' (n + i) ω - T' n ω + t) - (T' (n + K) ω - T' n ω) : ℝ≥0) : ℝ) =
                T' (n + i) ω + t - T' (n + K) ω := by
              rw [NNReal.coe_sub hlo, NNReal.coe_add, NNReal.coe_sub hab, NNReal.coe_sub had]; ring
            have e2 : T' (n + K) ω + ((T' (n + i) ω - T' n ω + t) - (T' (n + K) ω - T' n ω)) =
                T' (n + i) ω + t := by
              apply NNReal.eq; push_cast; rw [e1]; ring
            have e3 : T' (n + i) ω + t < T' (n + K + 1) ω := by
              show T' (n + i) ω + t < T' (n + (K + 1)) ω
              have := NNReal.coe_lt_coe.2 hup
              rw [NNReal.coe_sub hae, NNReal.coe_add, NNReal.coe_sub hab] at this
              rw [← NNReal.coe_lt_coe]; push_cast; linarith
            rw [e2, if_pos e3]
        · rw [if_neg (fun h => hA ((hev i).1 h))]
          have hTi : M.T (n + i) ω = ⊤ := by rw [hT, if_neg hA]
          rw [hTi]; simp
      -- divergence of the regeneration times
      have hℓpos : ∀ m ω, 0 < ℓ (W' (m + 1) ω) := by
        intro m ω; rw [hℓ, hP'succ]; exact ENNReal.coe_pos.2 (tsub_pos_of_lt (hT'lt m ω))
      have hident : ∀ j (D : Set (Path S)), MeasurableSet D →
          M.P (W' (j + 1) ⁻¹' D) = M.P (W' 1 ⁻¹' D) := fun j D hD => (hid j).measure_mem_eq hD
      have hε : ∃ ε : ℝ≥0, 0 < ε ∧ M.P (W' 1 ⁻¹' {w | ℓ w ≤ ε}) < 1 := by
        by_contra h; push Not at h
        have h2 : ∀ m : ℕ, ∀ᵐ ω ∂M.P, ℓ (W' 1 ω) ≤ ((1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := by
          intro m
          have hms : MeasurableSet (W' 1 ⁻¹' {w | ℓ w ≤ ((1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞)}) :=
            hW'm 1 (measurableSet_le hℓm measurable_const)
          have := le_antisymm prob_le_one (h (1 / ((m : ℝ≥0) + 1)) (by positivity))
          rw [← prob_compl_eq_zero_iff hms] at this
          exact ae_iff.2 this
        rw [← ae_all_iff] at h2
        obtain ⟨ω, hω⟩ := h2.exists
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (tsub_pos_of_lt (hT'lt 0 ω))
        have := hω m
        rw [hℓ, hP'succ] at this
        exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hm)
      obtain ⟨ε, hεpos, hq⟩ := hε
      have hBm : MeasurableSet {w : Path S | ℓ w ≤ ε} := measurableSet_le hℓm measurable_const
      have hzero : ∀ N0, M.P (⋂ k, W' (N0 + 1 + k) ⁻¹' {w : Path S | ℓ w ≤ ε}) = 0 := by
        intro N0
        refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
          fun K => ?_) (by simp)
        calc M.P (⋂ k, W' (N0 + 1 + k) ⁻¹' {w : Path S | ℓ w ≤ ε})
            ≤ M.P (⋂ k ∈ Finset.Ico (N0 + 1) (N0 + 1 + K), W' k ⁻¹' {w : Path S | ℓ w ≤ ε}) := by
              refine measure_mono fun ω hω => ?_
              simp only [Set.mem_iInter] at hω ⊢
              intro k hk
              have := hω (k - (N0 + 1))
              rwa [show N0 + 1 + (k - (N0 + 1)) = k by simp at hk; omega] at this
          _ = ∏ k ∈ Finset.Ico (N0 + 1) (N0 + 1 + K), M.P (W' k ⁻¹' {w : Path S | ℓ w ≤ ε}) :=
              hind.measure_inter_preimage_eq_mul _ (fun _ _ => hBm)
          _ = M.P (W' 1 ⁻¹' {w : Path S | ℓ w ≤ ε}) ^ K := by
              rw [Finset.prod_congr rfl (g := fun _ => M.P (W' 1 ⁻¹' {w : Path S | ℓ w ≤ ε})),
                Finset.prod_const, Nat.card_Ico]
              · congr 1; omega
              · intro k hk
                simp only [Finset.mem_Ico] at hk
                obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
                exact hident j _ hBm
      have hdiv : ∀ᵐ ω ∂M.P, ∀ B0 : ℝ≥0, ∃ k, B0 < T' k ω := by
        refine ae_iff.2 (measure_mono_null ?_ (measure_iUnion_null hzero))
        intro ω hω
        simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_lt] at hω
        obtain ⟨B0, hB0⟩ := hω
        have hmono : Monotone (fun k => (T' k ω : ℝ)) := fun a b h =>
          NNReal.coe_le_coe.2 ((hT'mono ω).monotone h)
        have hbdd : BddAbove (Set.range fun k => (T' k ω : ℝ)) :=
          ⟨B0, by rintro _ ⟨k, rfl⟩; exact NNReal.coe_le_coe.2 (hB0 k)⟩
        have hcs := (tendsto_atTop_ciSup hmono hbdd).cauchySeq
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcs ε (by exact_mod_cast hεpos)
        refine Set.mem_iUnion.2 ⟨N, Set.mem_iInter.2 fun k => ?_⟩
        show ℓ (W' (N + 1 + k) ω) ≤ ε
        rw [show N + 1 + k = N + k + 1 by omega, hℓ, hP'succ]
        have := hN (N + k + 1) (by omega) (N + k) (by omega)
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono (by omega)))] at this
        exact ENNReal.coe_le_coe.2 (by rw [← NNReal.coe_le_coe, NNReal.coe_sub (hT'lt _ ω).le]; linarith)
      -- shift invariance of the law of the cycle sequence
      let Φ : ℕ → Ω → ℕ → Path S := fun n ω i => W' (n + 1 + i) ω
      have hΦm : ∀ n, Measurable (Φ n) := fun n =>
        measurable_pi_lambda _ fun i => hW'm (n + 1 + i)
      have hlaw : ∀ n (D : Set (ℕ → Path S)), MeasurableSet D →
          M.P (Φ n ⁻¹' D) = M.P (Φ 0 ⁻¹' D) := by
        have hmapeq : ∀ n, M.P.map (Φ n) = M.P.map (Φ 0) := by
          intro n
          have hprod : ∀ m (I : Finset ℕ) (t : ℕ → Set (Path S)), (∀ i, MeasurableSet (t i)) →
              M.P.map (Φ m) ((I : Set ℕ).pi t) = ∏ i ∈ I, M.P (W' 1 ⁻¹' t i) := by
            intro m I t ht
            rw [Measure.map_apply (hΦm m) (MeasurableSet.pi I.countable_toSet fun i _ => ht i)]
            have hpre : Φ m ⁻¹' ((I : Set ℕ).pi t) = ⋂ i ∈ I, W' (m + 1 + i) ⁻¹' t i := by
              ext ω; simp [Φ]
            have hind' := hind.precomp (g := fun i => m + 1 + i) (by intro a b h; simp at h; exact h)
            rw [hpre, hind'.measure_inter_preimage_eq_mul I (fun i _ => ht i)]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [show m + 1 + i = (m + i) + 1 by omega]
            exact hident _ _ (ht i)
          refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
            (isPiSystem_squareCylinders (fun i => MeasurableSpace.isPiSystem_measurableSet)
              (fun i => by simp)) ?_ ?_
          · rintro _ ⟨I, t, ht, rfl⟩
            have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
            rw [hprod n I t ht', hprod 0 I t ht']
          · rw [Measure.map_apply (hΦm n) MeasurableSet.univ, Measure.map_apply (hΦm 0) MeasurableSet.univ]
            simp
        intro n D hD
        rw [← Measure.map_apply (hΦm n) hD, ← Measure.map_apply (hΦm 0) hD, hmapeq n]
      -- reduction of the cylinder σ-algebra on sequences of paths
      have hL1 : ∀ C : Set (ℕ → Path S), MeasurableSet C →
          ∃ C'' : Set (ℕ → ℝ≥0 → S ⊕ Unit), MeasurableSet C'' ∧
            C = (fun w i => (w i).1) ⁻¹' C'' := by
        have hpi : (MeasurableSpace.pi : MeasurableSpace (ℕ → Path S)) =
            MeasurableSpace.comap (fun w (i : ℕ) => (w i).1)
              (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ≥0 → S ⊕ Unit)) := by
          rw [MeasurableSpace.pi, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
          congr 1; funext i
          rw [MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_comp
            (m := (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → S ⊕ Unit)))
            (f := fun x : Path S => x.1) (g := fun b : ℕ → Path S => b i)
        intro C hC
        have hC' : MeasurableSet[MeasurableSpace.comap (fun w (i : ℕ) => (w i).1)
            (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ≥0 → S ⊕ Unit))] C := by
          rw [← hpi]; exact hC
        obtain ⟨C'', hC''m, hC''⟩ := hC'
        exact ⟨C'', hC''m, hC''.symm⟩
      -- independence of the past and the future cycles
      let mW : ℕ → MeasurableSpace Ω := fun j => MeasurableSpace.comap (W' j) inferInstance
      have hiIndep : ProbabilityTheory.iIndep mW M.P :=
        (ProbabilityTheory.iIndepFun_iff_iIndep _ _ _).1 hind
      let mle : ℕ → MeasurableSpace Ω := fun n => ⨆ j ∈ {j : ℕ | j ≤ n}, mW j
      let mgt : ℕ → MeasurableSpace Ω := fun n => ⨆ j ∈ {j : ℕ | n < j}, mW j
      have hIndep : ∀ n, ProbabilityTheory.Indep (mle n) (mgt n) M.P := fun n =>
        ProbabilityTheory.indep_iSup_of_disjoint (fun j => (hW'm j).comap_le) hiIndep
          (Set.disjoint_left.2 fun j h1 h2 => by simp at h1 h2; omega)
      have hmle_le : ∀ n, mle n ≤ ‹MeasurableSpace Ω› := fun n =>
        iSup₂_le fun j _ => (hW'm j).comap_le
      have hΦgt : ∀ n D, MeasurableSet D → MeasurableSet[mgt n] (Φ n ⁻¹' D) := by
        intro n D hD
        have hle : MeasurableSpace.comap (Φ n) MeasurableSpace.pi ≤ mgt n := by
          rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
          refine iSup_le fun i => ?_
          rw [MeasurableSpace.comap_comp]
          exact le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | n < j}) => mW j) (n + 1 + i)
            (by simp only [Set.mem_ofPred_eq]; omega)
        exact hle _ ⟨D, hD, rfl⟩
      have hTsum : ∀ k ω, (T' k ω : ℝ≥0∞) = ∑ j ∈ Finset.range (k + 1), ℓ (W' j ω) := by
        intro k ω
        induction k with
        | zero =>
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, hℓ]
          simp [P']
        | succ k ih =>
          rw [Finset.sum_range_succ, ← ih, hℓ, hP'succ, ← ENNReal.coe_add, add_tsub_cancel_of_le (hT'lt k ω).le]
      have hall : ∀ n ω, (T' n ω : ℝ≥0∞) ≤ M.Γ ω ↔ ∀ k ≤ n, exitTime A (W' k ω).1 = ⊤ := by
        intro n ω
        induction n with
        | zero =>
          rw [hstep0]
          exact ⟨fun h k hk => by rw [Nat.le_zero.1 hk]; exact h, fun h => h 0 le_rfl⟩
        | succ n ih =>
          rw [hstep, ih]
          constructor
          · rintro ⟨h1, h2⟩ k hk
            rcases Nat.lt_or_ge k (n + 1) with h | h
            · exact h1 k (by omega)
            · rw [show k = n + 1 by omega]; exact h2
          · intro h; exact ⟨fun k hk => h k (by omega), h _ le_rfl⟩
      have hGm : ∀ n (H : Set (Fin (n + 1) → ℝ≥0∞)), MeasurableSet H →
          MeasurableSet[mle n] ({ω | (fun i : Fin (n + 1) => M.T i ω) ∈ H} ∩
            {ω | M.T n ω ≤ M.Γ ω}) := by
        intro n H hH
        let Ψ : Ω → ℕ → Path S := fun ω k => W' (min k n) ω
        let G'' : Set (ℕ → Path S) := {u | (fun i : Fin (n + 1) =>
          ∑ j ∈ Finset.range (i + 1), ℓ (u j)) ∈ H} ∩
            ⋂ k ∈ Finset.range (n + 1), {u | exitTime A (u k).1 = ⊤}
        have hG''m : MeasurableSet G'' := by
          refine MeasurableSet.inter ?_ (Finset.measurableSet_biInter _ fun k _ => heM k)
          refine (measurable_pi_lambda _ fun i => ?_) hH
          exact Finset.measurable_sum _ fun j _ => hℓm.comp (measurable_pi_apply j)
        have hle : MeasurableSpace.comap Ψ MeasurableSpace.pi ≤ mle n := by
          rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
          refine iSup_le fun i => ?_
          rw [MeasurableSpace.comap_comp]
          exact le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | j ≤ n}) => mW j) (min i n)
            (by simp only [Set.mem_ofPred_eq]; omega)
        have heq : {ω | (fun i : Fin (n + 1) => M.T i ω) ∈ H} ∩ {ω | M.T n ω ≤ M.Γ ω} = Ψ ⁻¹' G'' := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, G'', Set.mem_iInter,
            Finset.mem_range, Ψ]
          have hsum : (fun i : Fin (n + 1) => ∑ j ∈ Finset.range (i + 1), ℓ (W' (min j n) ω)) =
              fun i : Fin (n + 1) => (T' i ω : ℝ≥0∞) := by
            funext i
            rw [hTsum]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_range] at hj
            rw [min_eq_left (by omega)]
          rw [hsum, hTle]
          constructor
          · rintro ⟨h1, h2⟩
            have h3 : (fun i : Fin (n + 1) => M.T i ω) = fun i : Fin (n + 1) => (T' i ω : ℝ≥0∞) := by
              funext i; exact hTeq _ _ ω (by omega) h2
            refine ⟨h3 ▸ h1, fun k hk => ?_⟩
            rw [min_eq_left (by omega)]; exact (hall n ω).1 h2 k (by omega)
          · rintro ⟨h1, h2⟩
            have h2' : (T' n ω : ℝ≥0∞) ≤ M.Γ ω := (hall n ω).2 fun k hk => by
              have := h2 k (by omega); rwa [min_eq_left hk] at this
            have h3 : (fun i : Fin (n + 1) => M.T i ω) = fun i : Fin (n + 1) => (T' i ω : ℝ≥0∞) := by
              funext i; exact hTeq _ _ ω (by omega) h2'
            exact ⟨h3 ▸ h1, h2'⟩
        rw [heq]
        exact hle _ ⟨G'', hG''m, rfl⟩
      -- main identity
      have hmain : ∀ n (H : Set (Fin (n + 1) → ℝ≥0∞)), MeasurableSet H →
          ∀ C'' : Set (ℕ → ℝ≥0 → S ⊕ Unit), MeasurableSet C'' →
          M.P ({ω | (fun i => M.W (n + 1 + i) ω) ∈ (fun w i => (w i).1) ⁻¹' C''} ∩
            ({ω | (fun i : Fin (n + 1) => M.T i ω) ∈ H} ∩ {ω | M.T n ω ≤ M.Γ ω})) =
          M.P ({ω | (fun i : Fin (n + 1) => M.T i ω) ∈ H} ∩ {ω | M.T n ω ≤ M.Γ ω}) *
            M.P (Φ 0 ⁻¹' (F ⁻¹' C'')) := by
        intro n H hH C'' hC''
        have hcongr : M.P ({ω | (fun i => M.W (n + 1 + i) ω) ∈ (fun w i => (w i).1) ⁻¹' C''} ∩
            ({ω | (fun i : Fin (n + 1) => M.T i ω) ∈ H} ∩ {ω | M.T n ω ≤ M.Γ ω})) =
            M.P (Φ n ⁻¹' (F ⁻¹' C'') ∩
            ({ω | (fun i : Fin (n + 1) => M.T i ω) ∈ H} ∩ {ω | M.T n ω ≤ M.Γ ω})) := by
          apply measure_congr
          filter_upwards [hdiv] with ω hω
          apply propext
          show (_ ∧ _) ↔ (_ ∧ _)
          constructor
          · rintro ⟨h1, h2⟩
            have hTn : (T' n ω : ℝ≥0∞) ≤ M.Γ ω := (hTle n ω).1 h2.2
            refine ⟨?_, h2⟩
            show F (Φ n ω) ∈ C''
            rw [← hcorr n ω hTn hω]; exact h1
          · rintro ⟨h1, h2⟩
            have hTn : (T' n ω : ℝ≥0∞) ≤ M.Γ ω := (hTle n ω).1 h2.2
            refine ⟨?_, h2⟩
            show (fun i => (M.W (n + 1 + i) ω).1) ∈ C''
            rw [hcorr n ω hTn hω]; exact h1
        rw [hcongr, Set.inter_comm, (ProbabilityTheory.Indep_iff _ _ _).1 (hIndep n) _ _ (hGm n H hH)
          (hΦgt n _ (hFm hC'')), hlaw n _ (hFm hC'')]
      intro n C hC H hH
      obtain ⟨C'', hC''m, rfl⟩ := hL1 C hC
      rw [Set.inter_assoc, hmain n H hH C'' hC''m]
      have h0 := hmain 0 Set.univ MeasurableSet.univ C'' hC''m
      simp only [Set.mem_univ, Set.ofPred_true, Set.univ_inter, zero_add] at h0
      have hG0m : MeasurableSet {ω | M.T 0 ω ≤ M.Γ ω} := by
        have := hmle_le 0 _ (hGm 0 Set.univ MeasurableSet.univ)
        simpa using this
      unfold Model.Q
      rw [Set.inter_comm] at h0
      rw [ProbabilityTheory.cond_apply hG0m, h0]
      by_cases hz : M.P {ω | M.T 0 ω ≤ M.Γ ω} = 0
      · have : M.P ({ω | (fun i : Fin (n + 1) => M.T i ω) ∈ H} ∩ {ω | M.T n ω ≤ M.Γ ω}) = 0 := by
          refine measure_mono_null (fun ω hω => ?_) hz
          have h1 := (hTle n ω).1 hω.2
          show M.T 0 ω ≤ M.Γ ω
          rw [hTle]
          exact le_trans (by exact_mod_cast (hT'mono ω).monotone (Nat.zero_le n)) h1
        rw [this, zero_mul, zero_mul]
      · rw [← mul_assoc (M.P {ω | M.T 0 ω ≤ M.Γ ω})⁻¹, ENNReal.inv_mul_cancel hz (measure_ne_top _ _),
          one_mul]
