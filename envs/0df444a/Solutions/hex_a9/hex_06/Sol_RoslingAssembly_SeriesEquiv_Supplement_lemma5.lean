-- Prove2me | solution 1 for RoslingAssembly.SeriesEquiv.Supplement.lemma5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:52:39.538082+00:00
-- url     : https://prove2.me/submissions/800f2633-f3fe-473a-bf75-c6b528cbb982

import Definitions.hex_d9.hex_31.Def_RoslingAssembly_SeriesEquiv_Supplement_Criterion

open RoslingAssembly
open RoslingAssembly.SeriesEquiv
open RoslingAssembly.SeriesEquiv.Supplement

open MeasureTheory
set_option maxHeartbeats 0

theorem solution (S : Model) [IsProbabilityMeasure S.ν] (x0 : InitialPositions)
    (hStanding : Standing S x0) (hGA : GeneralizedAssumption S)
    (i n : ℕ) (hi : i ∈ Finset.Icc 1 S.N) (hhi : S.h i ≤ 0)
    (hPred : ∀ k ∈ S.predecessors i, 0 < S.h k)
    (hn : ShortestPredecessor S i n) :
    ∃ π : Policy, CriterionOptimal S x0 π ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => S.ν),
        ∃ T : ℕ, ∀ t ≥ T, 1 ≤ t → LocalBalanceAt S x0 π ω i n t := by
          classical
          obtain ⟨hTree, hDem, hPhys, hα0, hα1, hWF⟩ := hStanding
          obtain ⟨hN1, hs1, hsucc, hMmono⟩ := hTree
          obtain ⟨hνneg, hνac, hνint, hνmean⟩ := hDem
          obtain ⟨hx0mono, hx0pred⟩ := hWF
          obtain ⟨hGA1, hGA2⟩ := hGA
          -- tree facts
          have hstop : ∀ k ∈ Finset.Icc 1 S.N, S.succStop k = S.succ k := by
            intro k hk
            have : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
            simp [Model.succStop, this]
          have hsucclt : ∀ k ∈ Finset.Icc 1 S.N, S.succ k < k := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2
            intro k hk
            have hk' := Finset.mem_Icc.1 hk
            by_cases h1 : k = 1
            · subst h1; omega
            · exact (hsucc k (Finset.mem_Icc.2 ⟨by omega, hk'.2⟩)).2
          have hstople : ∀ k, k ≤ S.N → S.succStop k ≤ k := by
            intro k hk
            by_cases h0 : k = 0
            · simp [Model.succStop, h0]
            · have hk' : k ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨by omega, hk⟩
              rw [hstop k hk']; exact (hsucclt k hk').le
          have hiterle : ∀ n k, k ≤ S.N → (S.succStop^[n]) k ≤ k := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hstople
            intro n
            induction n with
            | zero => intro k _; simp
            | succ n ih =>
              intro k hk
              rw [Function.iterate_succ_apply']
              have := ih k hk
              exact (hstople _ (this.trans hk)).trans this
          have hreach : ∀ k ∈ Finset.Icc 2 S.N, 1 ∈ S.successors k := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hstop
            have key : ∀ n k, k ≤ n → k ∈ Finset.Icc 1 S.N → ∃ m < k, (S.succStop^[m]) k = 1 := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hstop
              intro n
              induction n with
              | zero => intro k hk hk'; have := (Finset.mem_Icc.1 hk').1; omega
              | succ n ih =>
                intro k hk hk'
                by_cases h1 : k = 1
                · exact ⟨0, by omega, by simp [h1]⟩
                · have hk2 := Finset.mem_Icc.1 hk'
                  have hs := hsucc k (Finset.mem_Icc.2 ⟨by omega, hk2.2⟩)
                  obtain ⟨m, hm, hm'⟩ := ih (S.succ k) (by omega) (Finset.mem_Icc.2 ⟨hs.1, by omega⟩)
                  refine ⟨m+1, by omega, ?_⟩
                  rw [Function.iterate_succ_apply, hstop k hk', hm']
            intro k hk
            have hk2 := Finset.mem_Icc.1 hk
            obtain ⟨m, hm, hm'⟩ := key k k le_rfl (Finset.mem_Icc.2 ⟨by omega, hk2.2⟩)
            have hm0 : m ≠ 0 := by rintro rfl; simp at hm'; omega
            unfold Model.successors
            rw [Finset.mem_inter, Finset.mem_biUnion]
            refine ⟨⟨m, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hm']⟩, Finset.mem_Icc.2 ⟨le_rfl, hN1⟩⟩
          have hall1 : allPredecessors S 1 = Finset.Icc 2 S.N := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hstop hiterle hreach
            ext k
            unfold allPredecessors
            rw [Finset.mem_filter]
            constructor
            · rintro ⟨hk, hk1⟩
              have hk2 := Finset.mem_Icc.1 hk
              by_contra hcon
              have hk3 : k = 1 := by
                by_contra hne; exact hcon (Finset.mem_Icc.2 ⟨by omega, hk2.2⟩)
              subst hk3
              unfold Model.successors at hk1
              rw [Finset.mem_inter, Finset.mem_biUnion] at hk1
              obtain ⟨⟨n, hn, hn'⟩, _⟩ := hk1
              have hn1 := (Finset.mem_Icc.1 hn).1
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
              rw [Finset.mem_singleton, Function.iterate_succ_apply, hstop 1 hk, hs1] at hn'
              have := hiterle m 0 (by omega)
              omega
            · intro hk
              have hk2 := Finset.mem_Icc.1 hk
              exact ⟨Finset.mem_Icc.2 ⟨by omega, hk2.2⟩, hreach k hk⟩
          have hpH : 0 < S.p + S.H1 := by
            clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA1 hGA2 hall1
            have h1 := hGA1 1 (Finset.mem_Icc.2 ⟨le_rfl, hN1⟩)
            rw [hall1] at h1
            have h2 : ∑ i ∈ Finset.Icc 1 S.N, weightedHolding S i
                = weightedHolding S 1 + ∑ k ∈ Finset.Icc 2 S.N, weightedHolding S k := by
              have : Finset.Icc 1 S.N = insert 1 (Finset.Icc 2 S.N) := by
                ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
              rw [this, Finset.sum_insert (by simp)]
            linarith
          have hpredne : (S.predecessors i).Nonempty := by
            clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA1 hGA2 hstop hiterle hall1 hpH
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hall : allPredecessors S i = ∅ := by
              clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hstop hiterle hall1 hpH hemp
              rw [Finset.eq_empty_iff_forall_notMem]
              intro k hk
              unfold allPredecessors at hk
              rw [Finset.mem_filter] at hk
              obtain ⟨hk, hk1⟩ := hk
              have hk2 := Finset.mem_Icc.1 hk
              unfold Model.successors at hk1
              rw [Finset.mem_inter, Finset.mem_biUnion] at hk1
              obtain ⟨⟨n, hn, hn'⟩, _⟩ := hk1
              have hn1 := (Finset.mem_Icc.1 hn).1
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
              rw [Finset.mem_singleton, Function.iterate_succ_apply'] at hn'
              have hi2 := Finset.mem_Icc.1 hi
              have hq := hiterle m k hk2.2
              have hq0 : (S.succStop^[m]) k ≠ 0 := by
                intro h0; rw [h0] at hn'; simp [Model.succStop] at hn'; omega
              have hqm : (S.succStop^[m]) k ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨by omega, by omega⟩
              have : (S.succStop^[m]) k ∈ S.predecessors i := by
                unfold Model.predecessors
                rw [Finset.mem_filter]
                exact ⟨hqm, by rw [← hstop _ hqm, hn']⟩
              rw [hemp] at this
              simp at this
            have h1 := hGA1 i hi
            rw [hall, Finset.sum_empty, add_zero] at h1
            unfold weightedHolding at h1
            have : 0 < (S.α ^ S.M (S.succ i))⁻¹ := by positivity
            nlinarith
          -- cumulative coordinates
          obtain ⟨D, hD⟩ : ∃ D : (ℕ → ℝ) → ℕ → ℝ, ∀ ω t, D ω t = ∑ r ∈ Finset.Ico 1 t, ω (r - 1) :=
            ⟨_, fun _ _ => rfl⟩
          obtain ⟨O, hO⟩ : ∃ O : Policy → (ℕ → ℝ) → ℕ → ℤ → ℝ, ∀ π ω q u, O π ω q u =
              if 0 < u then decision π ω q u.toNat + D ω u.toNat else x0 q (1 - u).toNat :=
            ⟨_, fun _ _ _ _ => rfl⟩
          have hposO : ∀ π ω q (t s : ℕ), S.pos x0 π ω q t s = O π ω q ((t:ℤ) - s) - D ω t := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hD hO
            intro π ω q t s
            rw [hO, Model.pos]
            by_cases hst : s < t
            · rw [if_pos hst, if_pos (by omega)]
              have e : ((t:ℤ) - s).toNat = t - s := by omega
              rw [e, hD, hD, ← Finset.sum_Ico_consecutive (fun r => ω (r-1)) (show 1 ≤ t - s by omega) (show t - s ≤ t by omega)]
              ring
            · rw [if_neg hst, if_neg (by omega)]
              have e : (1 - ((t:ℤ) - s)).toNat = s - t + 1 := by omega
              rw [e, hD]
          have hOpos : ∀ π ω q (t : ℕ), 1 ≤ t → O π ω q t = decision π ω q t + D ω t := by
            intro π ω q t ht
            rw [hO, if_pos (by omega)]; simp
          -- feasibility in cumulative coordinates
          have hfeasO : ∀ π ω, S.PathFeasible x0 π ω ↔
              ((∀ q ∈ Finset.Icc 1 S.N, ∀ u : ℤ, O π ω q u ≤ O π ω q (u+1)) ∧
               (∀ q ∈ Finset.Icc 1 S.N, ∀ k ∈ S.predecessors q, ∀ u : ℤ, O π ω q u ≤ O π ω k (u - S.lead k))) := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hx0mono hx0pred hGA2 hall1 hpH hpredne hO hposO hOpos
            intro π ω
            constructor
            · intro hf
              refine ⟨fun q hq u => ?_, fun q hq k hk u => ?_⟩
              · by_cases hu : 0 ≤ u
                · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hu
                  have h1 := (hf (n+1) (by omega) q hq).1
                  rw [hposO] at h1
                  have h2 := hOpos π ω q (n+1) (by omega)
                  push_cast at h1 h2
                  rw [show (n:ℤ) + 1 - 1 = n by ring] at h1
                  linarith
                · rw [hO, hO, if_neg (by omega), if_neg (by omega)]
                  have := hx0mono q hq (1 - (u+1)).toNat (by omega)
                  rwa [show (1 - (u+1)).toNat + 1 = (1-u).toNat by omega] at this
              · by_cases hu : 0 < u
                · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hu.le
                  have h1 := (hf n (by omega) q hq).2 k hk
                  rw [hposO] at h1
                  have h2 := hOpos π ω q n (by omega)
                  linarith
                · rw [hO, hO, if_neg hu, if_neg (by omega)]
                  have := hx0pred q hq k hk (1-u).toNat (by omega)
                  rwa [show (1-u).toNat + S.lead k = (1 - (u - S.lead k)).toNat by omega] at this
            · rintro ⟨h1, h2⟩ t ht q hq
              refine ⟨?_, fun k hk => ?_⟩
              · rw [hposO]
                have := h1 q hq ((t:ℤ) - 1)
                rw [show (t:ℤ) - 1 + 1 = t by ring, hOpos π ω q t ht] at this
                push_cast; linarith
              · rw [hposO]
                have := h2 q hq k hk t
                rw [hOpos π ω q t ht] at this
                linarith
          -- integrability of the lead-time demand law
          have hlead_int : Integrable (fun x : ℝ => x) S.leadDemandLaw := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne
            unfold Model.leadDemandLaw
            have hm : Measurable (fun z : Fin (S.lead 1 + 1) → ℝ => ∑ j, z j) := by fun_prop
            rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
            refine integrable_finsetSum _ fun j _ => ?_
            have := (measurePreserving_eval (fun _ : Fin (S.lead 1 + 1) => S.ν) j)
            exact (this.integrable_comp (by fun_prop)).2 hνint
          have hlead_prob : IsProbabilityMeasure S.leadDemandLaw := by
            unfold Model.leadDemandLaw
            exact Measure.isProbabilityMeasure_map (by fun_prop)
          have hbl_int : ∀ y : ℝ, Integrable (fun x : ℝ => max (x - y) 0) S.leadDemandLaw := by
            intro y
            exact (hlead_int.sub (integrable_const y)).pos_part
          have hbl_mono : ∀ y z : ℝ, y ≤ z → ∫ x, max (x - z) 0 ∂S.leadDemandLaw ≤ ∫ x, max (x - y) 0 ∂S.leadDemandLaw := by
            intro y z hyz
            refine integral_mono (hbl_int z) (hbl_int y) fun x => ?_
            exact max_le_max (by linarith) le_rfl
          -- domination
          have hdom : ∀ π : Policy, S.Feasible x0 π → ∃ π' : Policy, (∀ ω j u, j ≠ i → O π' ω j u = O π ω j u) ∧
              (∀ ω (u : ℤ), 0 < u → O π' ω i u = (S.predecessors i).inf' hpredne (fun q => O π ω q (u - S.lead q))) ∧ S.Feasible x0 π' ∧
              (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => S.ν), ∀ β : ℝ, 0 ≤ β → ∀ t ≥ 1,
                (atDiscount S β).periodCost π' ω t ≤ (atDiscount S β).periodCost π ω t) := by
            clear * - S x0 i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hsucclt hall1 hpH hpredne D O hO hposO hOpos hfeasO hlead_int hlead_prob hbl_mono
            intro π hπ
            obtain ⟨hπm, hπf⟩ := hπ
            obtain ⟨ex, hex⟩ : ∃ ex : (k : ℕ) → (Fin k → ℝ) → ℕ → ℝ, ∀ k x n, ex k x n =
                if h : n < k then x ⟨n, h⟩ else 0 := ⟨_, fun _ _ _ => rfl⟩
            obtain ⟨π', hπ'⟩ : ∃ π' : Policy, ∀ k x j, π' k x j = if j = i then
                (S.predecessors i).inf' hpredne (fun q => S.pos x0 π (ex k x) q (k+1) (S.lead q)) else π k x j :=
              ⟨_, fun _ _ _ => rfl⟩
            have hpne : ∀ q ∈ S.predecessors i, q ≠ i := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hsucclt hall1 hpH hpredne hlead_int hlead_prob hπm hπf
              rintro q hq rfl
              unfold Model.predecessors at hq
              rw [Finset.mem_filter] at hq
              have := hsucclt q hq.1
              omega
            have hpmem : ∀ q ∈ S.predecessors i, q ∈ Finset.Icc 1 S.N := by
              intro q hq
              unfold Model.predecessors at hq
              exact (Finset.mem_filter.1 hq).1
            have hexpos : ∀ ω k q s, S.pos x0 π (ex k (fun j => ω j.val)) q (k+1) s = S.pos x0 π ω q (k+1) s := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hπm hπf ex hex
              intro ω k q s
              unfold Model.pos decision
              have hsum : ∀ a, 1 ≤ a → ∑ r ∈ Finset.Ico a (k+1), ex k (fun j => ω j.val) (r-1) = ∑ r ∈ Finset.Ico a (k+1), ω (r-1) := by
                intro a ha
                refine Finset.sum_congr rfl fun r hr => ?_
                have := Finset.mem_Ico.1 hr
                rw [hex, dif_pos (by omega)]
              by_cases hs : s < k + 1
              · rw [if_pos hs, if_pos hs, hsum _ (by omega)]
                congr 3
                funext j
                have := j.2
                rw [hex, dif_pos (by omega)]
              · rw [if_neg hs, if_neg hs, hsum _ le_rfl]
            have hdi : ∀ ω t, 1 ≤ t → decision π' ω i t =
                (S.predecessors i).inf' hpredne (fun q => S.pos x0 π ω q t (S.lead q)) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hπm hπf hπ' hexpos
              intro ω t ht
              obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t-1, by omega⟩
              unfold decision
              rw [hπ', if_pos rfl]
              simp only [Nat.add_sub_cancel]
              refine Finset.inf'_congr _ rfl fun q _ => hexpos ω k q _
            have hdj : ∀ ω t j, j ≠ i → decision π' ω j t = decision π ω j t := by
              intro ω t j hj
              unfold decision
              rw [hπ', if_neg hj]
            have hOj : ∀ ω j u, j ≠ i → O π' ω j u = O π ω j u := by
              intro ω j u hj
              rw [hO, hO, hdj _ _ _ hj]
            have hOi : ∀ ω (u : ℤ), 0 < u → O π' ω i u = (S.predecessors i).inf' hpredne (fun q => O π ω q (u - S.lead q)) := by
              clear * - S x0 i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D O hposO hOpos hlead_int hlead_prob π hπm hπf hdi
              intro ω u hu
              obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hu.le
              rw [hOpos _ _ _ _ (by omega), hdi _ _ (by omega)]
              apply le_antisymm
              · refine Finset.le_inf' _ _ fun q hq => ?_
                have := Finset.inf'_le (fun q => S.pos x0 π ω q n (S.lead q)) hq
                rw [hposO] at this
                linarith
              · have : (S.predecessors i).inf' hpredne (fun q => O π ω q ((n:ℤ) - S.lead q)) - D ω n ≤ (S.predecessors i).inf' hpredne (fun q => S.pos x0 π ω q n (S.lead q)) := by
                  refine Finset.le_inf' _ _ fun q hq => ?_
                  have := Finset.inf'_le (fun q => O π ω q ((n:ℤ) - S.lead q)) hq
                  rw [hposO]
                  linarith
                linarith
            have hOi0 : ∀ ω (u : ℤ), ¬ 0 < u → O π' ω i u = O π ω i u := by
              intro ω u hu
              rw [hO, hO, if_neg hu, if_neg hu]
            have hOige : ∀ ω, S.PathFeasible x0 π ω → ∀ u, O π ω i u ≤ O π' ω i u := by
              clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hfeasO hlead_int hlead_prob hπm hπf hOi hOi0
              intro ω hf u
              rw [hfeasO] at hf
              by_cases hu : 0 < u
              · rw [hOi _ _ hu]
                exact Finset.le_inf' _ _ fun q hq => hf.2 i hi q hq u
              · exact (hOi0 _ _ hu).ge
            refine ⟨π', hOj, hOi, ⟨?_, ?_⟩, ?_⟩
            · intro k j
              by_cases hj : j = i
              · subst hj
                simp only [hπ', if_true]
                have hexm : ∀ n, Measurable (fun x : Fin k → ℝ => ex k x n) := by
                  clear * - hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hlead_int hlead_prob hπm hπf hex k hi hhi hpredne
                  intro n
                  simp only [hex]
                  by_cases hn : n < k
                  · simp only [dif_pos hn]; fun_prop
                  · simp only [dif_neg hn]; fun_prop
                have hpm : ∀ q s, Measurable (fun x : Fin k → ℝ => S.pos x0 π (ex k x) q (k+1) s) := by
                  clear * - hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hlead_int hlead_prob hπm hπf k j hi hhi hpredne hexm
                  intro q s
                  unfold Model.pos decision
                  by_cases hs : s < k + 1
                  · simp only [if_pos hs]
                    refine Measurable.sub ((hπm _ _).comp (measurable_pi_iff.2 fun j => hexm _)) (Finset.measurable_sum _ fun r _ => hexm _)
                  · simp only [if_neg hs]
                    exact Measurable.sub measurable_const (Finset.measurable_sum _ fun r _ => hexm _)
                refine measurable_of_Ici fun a => ?_
                have hset : (fun x : Fin k → ℝ => (S.predecessors j).inf' hpredne (fun q => S.pos x0 π (ex k x) q (k+1) (S.lead q))) ⁻¹' Set.Ici a
                    = ⋂ q ∈ S.predecessors j, {x | a ≤ S.pos x0 π (ex k x) q (k+1) (S.lead q)} := by
                  ext x; simp [Finset.le_inf'_iff]
                rw [hset]
                exact Finset.measurableSet_biInter _ fun q _ => measurableSet_le measurable_const (hpm q _)
              · simp only [hπ', if_neg hj]
                exact hπm k j
            · filter_upwards [hπf] with ω hf
              have hge := hOige ω hf
              rw [hfeasO] at hf ⊢
              obtain ⟨hf1, hf2⟩ := hf
              refine ⟨fun q hq u => ?_, fun q hq k hk u => ?_⟩
              · by_cases hqi : q = i
                · subst hqi
                  by_cases hu : 0 < u
                  · rw [hOi _ _ hu, hOi _ _ (by omega)]
                    refine Finset.le_inf' _ _ fun k hk => ?_
                    refine (Finset.inf'_le _ hk).trans ?_
                    have := hf1 k (hpmem k hk) (u - S.lead k)
                    rwa [show u - S.lead k + 1 = u + 1 - S.lead k by ring] at this
                  · rw [hOi0 _ _ hu]
                    exact (hf1 q hq u).trans (hge _)
                · rw [hOj _ _ _ hqi, hOj _ _ _ hqi]
                  exact hf1 q hq u
              · by_cases hqi : q = i
                · subst hqi
                  rw [hOj _ _ _ (hpne k hk)]
                  by_cases hu : 0 < u
                  · rw [hOi _ _ hu]
                    exact Finset.inf'_le _ hk
                  · rw [hOi0 _ _ hu]
                    exact hf2 q hq k hk u
                · rw [hOj _ _ _ hqi]
                  refine (hf2 q hq k hk u).trans ?_
                  by_cases hki : k = i
                  · rw [hki]; exact hge _
                  · rw [hOj _ _ _ hki]
            · filter_upwards [hπf] with ω hf β hβ t ht
              have hge : decision π ω i t ≤ decision π' ω i t := by
                have := hOige ω hf t
                rw [hOpos _ _ _ _ ht, hOpos _ _ _ _ ht] at this
                linarith
              unfold Model.periodCost
              refine add_le_add ?_ ?_
              · refine Finset.sum_le_sum fun j hj => ?_
                by_cases hji : j = i
                · subst hji
                  have : 0 ≤ β ^ S.lead j := by positivity
                  have h2 : β ^ S.lead j * S.h j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos this hhi
                  exact mul_le_mul_of_nonpos_left hge h2
                · rw [hdj _ _ _ hji]
              · have h1 : decision π ω 1 t ≤ decision π' ω 1 t := by
                  by_cases h1i : 1 = i
                  · rw [h1i]; exact hge
                  · rw [hdj _ _ _ h1i]
                have : 0 ≤ β ^ S.lead 1 * (S.p + S.H1) := by positivity
                exact mul_le_mul_of_nonneg_left (hbl_mono _ _ h1) this
          obtain ⟨μ, hμ⟩ : ∃ μ : Measure (ℕ → ℝ), μ = Measure.infinitePi (fun _ : ℕ => S.ν) := ⟨_, rfl⟩
          have hμprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
          have hdemnn : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ ω n := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob
            rw [ae_all_iff]
            intro n
            have h1 : ∀ᵐ x ∂S.ν, 0 ≤ x := by
              rw [ae_iff]
              convert hνneg using 2
              ext x; simp
            rw [hμ]
            exact (measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) n).quasiMeasurePreserving.ae h1
          have hcoord_int : ∀ n, Integrable (fun ω : ℕ → ℝ => ω n) μ := by
            intro n
            rw [hμ]
            exact (measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) n).integrable_comp_of_integrable hνint
          have hcoord_mean : ∀ n, ∫ ω, ω n ∂μ = ∫ x, x ∂S.ν := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn
            intro n
            have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) n)
            have e := integral_map (μ := Measure.infinitePi (fun _ : ℕ => S.ν)) (φ := Function.eval n) (measurable_pi_apply n).aemeasurable (f := fun x : ℝ => x) (by fun_prop)
            rw [h1.map_eq] at e
            rw [hμ, e]
          obtain ⟨bl, hbl⟩ : ∃ bl : ℝ → ℝ, ∀ y, bl y = ∫ x, max (x - y) 0 ∂S.leadDemandLaw := ⟨_, fun _ => rfl⟩
          obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ∫ x, x ∂S.leadDemandLaw := ⟨_, rfl⟩
          have hlead_nn : ∀ᵐ x ∂S.leadDemandLaw, 0 ≤ x := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ
            unfold Model.leadDemandLaw
            have hmm : Measurable (fun z : Fin (S.lead 1 + 1) → ℝ => ∑ j, z j) := by fun_prop
            rw [ae_map_iff (p := fun x => 0 ≤ x) hmm.aemeasurable measurableSet_Ici]
            have h1 : ∀ᵐ x ∂S.ν, 0 ≤ x := by
              rw [ae_iff]
              convert hνneg using 2
              ext x; simp
            have h2 : ∀ᵐ z ∂(Measure.pi (fun _ : Fin (S.lead 1 + 1) => S.ν)), ∀ j, 0 ≤ z j := by
              rw [ae_all_iff]
              intro j
              exact (measurePreserving_eval (fun _ : Fin (S.lead 1 + 1) => S.ν) j).quasiMeasurePreserving.ae h1
            filter_upwards [h2] with z hz
            exact Finset.sum_nonneg fun j _ => hz j
          have hbl_anti : Antitone bl := by
            intro y z hyz
            rw [hbl, hbl]; exact hbl_mono y z hyz
          have hbl_nonneg : ∀ y, 0 ≤ bl y := by
            intro y; rw [hbl]
            exact integral_nonneg fun x => le_max_right _ _
          have hΛ0 : 0 ≤ Λ := by
            rw [hΛ]; exact integral_nonneg_of_ae hlead_nn
          have hbl_lower : ∀ y, -y ≤ bl y := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hbl_int hμ hμprob hdemnn bl hbl Λ hΛ hlead_nn hbl_anti hΛ0
            intro y
            have h1 : ∫ x, (x - y) ∂S.leadDemandLaw = Λ - y := by
              rw [integral_sub hlead_int (integrable_const y), ← hΛ]; simp
            have h2 : ∫ x, (x - y) ∂S.leadDemandLaw ≤ bl y := by
              rw [hbl]
              exact integral_mono (hlead_int.sub (integrable_const y)) (hbl_int y) fun x => le_max_left _ _
            linarith
          have hbl_upper : ∀ y, bl y ≤ |y| + Λ := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hbl_int hμ hμprob hdemnn hbl Λ hΛ hlead_nn hbl_anti hΛ0
            intro y
            have h1 : ∫ x, (|y| + x) ∂S.leadDemandLaw = |y| + Λ := by
              rw [integral_add (integrable_const _) hlead_int, ← hΛ]; simp
            rw [hbl, ← h1]
            refine integral_mono_ae (hbl_int y) ((integrable_const _).add hlead_int) ?_
            filter_upwards [hlead_nn] with x hx
            have := neg_abs_le y
            have := abs_nonneg y
            exact max_le (by linarith) (by linarith)
          have hbl_lip : ∀ y z, |bl y - bl z| ≤ |y - z| := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hbl_int hμ hμprob hdemnn hbl hΛ hlead_nn hbl_anti hΛ0
            intro y z
            rw [hbl, hbl, ← integral_sub (hbl_int y) (hbl_int z)]
            have h1 : ‖∫ x, (max (x - y) 0 - max (x - z) 0) ∂S.leadDemandLaw‖ ≤ |y - z| * (S.leadDemandLaw).real Set.univ := by
              refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => ?_)
              rw [Real.norm_eq_abs]
              refine (abs_max_sub_max_le_abs _ _ _).trans ?_
              rw [show x - y - (x - z) = -(y - z) by ring, abs_neg]
            simpa using h1
          have hbl_cont : Continuous bl := by
            have : LipschitzWith 1 bl := LipschitzWith.of_dist_le_mul fun y z => by
              simpa [Real.dist_eq] using hbl_lip y z
            exact this.continuous
          have hbl_convex : ConvexOn ℝ Set.univ bl := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hbl_int hμ hμprob hdemnn hbl hΛ hlead_nn hbl_anti hΛ0 hbl_cont
            refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
            simp only [smul_eq_mul]
            rw [hbl, hbl, hbl, ← integral_const_mul, ← integral_const_mul, ← integral_add ((hbl_int x).const_mul a) ((hbl_int y).const_mul c)]
            refine integral_mono (hbl_int _) (((hbl_int x).const_mul a).add ((hbl_int y).const_mul c)) fun ξ => ?_
            have e : ξ - (a * x + c * y) = a * (ξ - x) + c * (ξ - y) := by
              have : c = 1 - a := by linarith
              subst this; ring
            rw [e]
            refine max_le ?_ ?_
            · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
            · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hc (le_max_right _ _))
          obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ k, m k = S.M k - S.lead 1 := ⟨_, fun _ => rfl⟩
          have hmemsucc : ∀ k a, a ∈ S.successors k ↔ (∃ n ∈ Finset.Icc 1 S.N, (S.succStop^[n]) k = a) ∧ a ∈ Finset.Icc 1 S.N := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex
            intro k a
            unfold Model.successors
            rw [Finset.mem_inter, Finset.mem_biUnion]
            constructor
            · rintro ⟨⟨n, hn, hn'⟩, h⟩
              exact ⟨⟨n, hn, (Finset.mem_singleton.1 hn').symm⟩, h⟩
            · rintro ⟨⟨n, hn, hn'⟩, h⟩
              exact ⟨⟨n, hn, Finset.mem_singleton.2 hn'.symm⟩, h⟩
          have hiterlt : ∀ n k, k ≤ S.N → 1 ≤ (S.succStop^[n]) k → (S.succStop^[n]) k + n ≤ k := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hstop hsucclt hiterle hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex
            intro n
            induction n with
            | zero => intro k _ _; simp
            | succ n ih =>
              intro k hk h1
              rw [Function.iterate_succ_apply'] at h1 ⊢
              have hq := hiterle n k hk
              have hq0 : (S.succStop^[n]) k ≠ 0 := by
                intro h0; rw [h0] at h1; simp [Model.succStop] at h1
              have hqm : (S.succStop^[n]) k ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨by omega, by omega⟩
              have h2 := ih k hk (by omega)
              rw [hstop _ hqm] at h1 ⊢
              have := hsucclt _ hqm
              omega
          have hsmem : ∀ k ∈ Finset.Icc 2 S.N, S.succ k ∈ Finset.Icc 1 S.N := by
            intro k hk
            have := hsucc k hk
            have := Finset.mem_Icc.1 hk
            exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
          have h12 : ∀ k ∈ Finset.Icc 2 S.N, k ∈ Finset.Icc 1 S.N := by
            intro k hk
            have := Finset.mem_Icc.1 hk
            exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
          have hsucclt' : ∀ k ∈ Finset.Icc 1 S.N, ∀ a ∈ S.successors k, a < k := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hmemsucc hiterlt
            intro k hk a ha
            rw [hmemsucc] at ha
            obtain ⟨⟨n, hn, rfl⟩, ha⟩ := ha
            have := hiterlt n k (Finset.mem_Icc.1 hk).2 (Finset.mem_Icc.1 ha).1
            have := (Finset.mem_Icc.1 hn).1
            omega
          have hsuccrec : ∀ k ∈ Finset.Icc 2 S.N, S.successors k = insert (S.succ k) (S.successors (S.succ k)) := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hstop hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hmemsucc hiterlt hsmem h12
            intro k hk
            ext a
            rw [Finset.mem_insert, hmemsucc, hmemsucc]
            have hk1 := h12 k hk
            have hN := (Finset.mem_Icc.1 hk)
            constructor
            · rintro ⟨⟨n, hn, hn'⟩, ha⟩
              have hn2 := Finset.mem_Icc.1 hn
              obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n-1, by omega⟩
              rw [Function.iterate_succ_apply, hstop k hk1] at hn'
              by_cases hj : j = 0
              · subst hj; left; exact hn'.symm
              · right; exact ⟨⟨j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn'⟩, ha⟩
            · rintro (rfl | ⟨⟨n, hn, hn'⟩, ha⟩)
              · exact ⟨⟨1, Finset.mem_Icc.2 ⟨le_rfl, hN1⟩, by simp [hstop k hk1]⟩, hsmem k hk⟩
              · have e : (S.succStop^[n+1]) k = a := by rw [Function.iterate_succ_apply, hstop k hk1, hn']
                have h1 := hiterlt (n+1) k hN.2 (by rw [e]; exact (Finset.mem_Icc.1 ha).1)
                have := (Finset.mem_Icc.1 ha).1
                exact ⟨⟨n+1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, e⟩, ha⟩
          have hsucc1 : S.successors 1 = ∅ := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hmemsucc hsucclt'
            rw [Finset.eq_empty_iff_forall_notMem]
            intro a ha
            have h1 := hsucclt' 1 (Finset.mem_Icc.2 ⟨le_rfl, hN1⟩) a ha
            rw [hmemsucc] at ha
            have := (Finset.mem_Icc.1 ha.2).1
            omega
          have hM1 : S.M 1 = S.lead 1 := by
            unfold Model.M; rw [hsucc1]; simp
          have hMrec : ∀ k ∈ Finset.Icc 2 S.N, S.M k = S.lead k + S.M (S.succ k) := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsmem hsucclt' hsuccrec hsucc1 hM1
            intro k hk
            have h1 := hsmem k hk
            have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
            have hs0 : S.succ k ≠ 0 := by have := (Finset.mem_Icc.1 h1).1; omega
            unfold Model.M
            rw [if_neg hk0, if_neg hs0, hsuccrec k hk, Finset.sum_insert]
            intro hcon
            exact lt_irrefl _ (hsucclt' _ h1 _ hcon)
          have hMmono' : ∀ j, 1 ≤ j → ∀ k, j ≤ k → k ≤ S.N → S.M j ≤ S.M k := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hMmono hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1
            intro j hj k hjk
            induction k, hjk using Nat.le_induction with
            | base => intro _; exact le_rfl
            | succ k hk ih =>
              intro hkN
              have h1 := hMmono (k+1) (Finset.mem_Icc.2 ⟨by omega, hkN⟩)
              simp only [Nat.add_sub_cancel] at h1
              exact (ih (by omega)).trans h1
          have hMge : ∀ k ∈ Finset.Icc 1 S.N, S.lead 1 ≤ S.M k := by
            intro k hk
            have := Finset.mem_Icc.1 hk
            rw [← hM1]; exact hMmono' 1 le_rfl k this.1 this.2
          have hm1 : m 1 = 0 := by
            rw [hm, hM1]; omega
          have hmrec : ∀ k ∈ Finset.Icc 2 S.N, m k = m (S.succ k) + S.lead k := by
            intro k hk
            have h1 := hMrec k hk
            have h2 := hMge _ (hsmem k hk)
            rw [hm, hm]; omega
          have hMs : ∀ k ∈ Finset.Icc 1 S.N, S.M (S.succ k) + S.lead k = m k + S.lead 1 := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hm hsucc1 hM1 hMrec hMge hm1
            intro k hk
            have h2 := hMge k hk
            rw [hm]
            by_cases hk1 : k = 1
            · subst hk1
              rw [hs1, hM1]; simp [Model.M]
            · have hk2 := Finset.mem_Icc.1 hk
              have h1 := hMrec k (Finset.mem_Icc.2 ⟨by omega, hk2.2⟩)
              omega
          have hmmono : ∀ j ∈ Finset.Icc 1 S.N, ∀ k ∈ Finset.Icc 1 S.N, j ≤ k → m j ≤ m k := by
            intro j hj k hk hjk
            have := hMmono' j (Finset.mem_Icc.1 hj).1 k hjk (Finset.mem_Icc.1 hk).2
            rw [hm, hm]; omega
          obtain ⟨w, hw⟩ : ∃ w : ℝ → ℕ → ℝ, ∀ β k, w β k = S.h k * (β ^ S.M (S.succ k))⁻¹ := ⟨_, fun _ _ => rfl⟩
          obtain ⟨TF, hTF⟩ : ∃ TF : (ℕ → ℝ) → Prop, ∀ z, TF z ↔ ∀ k ∈ Finset.Icc 2 S.N, z (S.succ k) ≤ z k := ⟨_, fun _ => Iff.rfl⟩
          obtain ⟨Z, hZ⟩ : ∃ Z : Policy → (ℕ → ℝ) → ℕ → ℕ → ℝ, ∀ π ω τ k, Z π ω τ k = O π ω k ((τ:ℤ) - m k) - D ω τ := ⟨_, fun _ _ _ _ => rfl⟩
          obtain ⟨b, hb⟩ : ∃ b : ℝ → (ℕ → ℝ) → ℝ, ∀ β z, b β z = ∑ k ∈ Finset.Icc 1 S.N, w β k * z k + (S.p + S.H1) * bl (z 1) := ⟨_, fun _ _ => rfl⟩
          obtain ⟨J, hJ⟩ : ∃ J : ℝ → Policy → ENNReal, ∀ β π, J β π = ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (β ^ n * b β (Z π ω (n+1))) ∂μ := ⟨_, fun _ _ => rfl⟩
          have hZTF : ∀ π ω, S.PathFeasible x0 π ω → ∀ τ, TF (Z π ω τ) := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hfeasO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsmem h12 hsucc1 hM1 hm1 hmrec hTF hZ
            intro π ω hf τ
            rw [hTF]
            intro k hk
            rw [hfeasO] at hf
            have hp : k ∈ S.predecessors (S.succ k) := by
              unfold Model.predecessors
              exact Finset.mem_filter.2 ⟨h12 k hk, rfl⟩
            have h1 := hf.2 (S.succ k) (hsmem k hk) k hp ((τ:ℤ) - m (S.succ k))
            rw [hZ, hZ]
            have e : (τ:ℤ) - m (S.succ k) - S.lead k = (τ:ℤ) - m k := by rw [hmrec k hk]; push_cast; ring
            rw [e] at h1
            linarith
          have hZmeas : ∀ π, MeasurablePolicy π → ∀ τ k, Measurable (fun ω => Z π ω τ k) := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hD hO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hZ
            intro π hπ τ k
            have hDm : ∀ t, Measurable (fun ω => D ω t) := by
              intro t
              simp only [hD]
              exact Finset.measurable_sum _ fun r _ => measurable_pi_apply _
            simp only [hZ]
            refine Measurable.sub ?_ (hDm τ)
            simp only [hO]
            by_cases hu : 0 < (τ:ℤ) - m k
            · simp only [if_pos hu]
              refine Measurable.add ?_ (hDm _)
              unfold decision
              exact (hπ _ _).comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
            · simp only [if_neg hu]
              exact measurable_const
          obtain ⟨Coer, hCoer⟩ : ∃ Coer : ℝ → ℝ → Prop, ∀ β ε, Coer β ε ↔ (0 < ε ∧ ∀ z, TF z →
              ε * ∑ k ∈ Finset.Icc 1 S.N, |z k| ≤ ∑ k ∈ Finset.Icc 1 S.N, w β k * z k + (S.p + S.H1) * max (-z 1) 0) := ⟨_, fun _ _ => Iff.rfl⟩
          have hcoer : ∃ ε, Coer S.α ε := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA1 hGA2 hsucclt hreach hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hmemsucc hsmem h12 hsucclt' hsuccrec hsucc1 hM1 hm1 w hw hTF hCoer
            obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ j, W j = ∑ k ∈ insert j (allPredecessors S j), w S.α k := ⟨_, fun _ => rfl⟩
            have hwα : ∀ k, w S.α k = weightedHolding S k := by
              intro k; rw [hw]; rfl
            have hnotin : ∀ j ∈ Finset.Icc 1 S.N, j ∉ allPredecessors S j := by
              intro j hj hcon
              unfold allPredecessors at hcon
              exact lt_irrefl _ (hsucclt' j hj j (Finset.mem_filter.1 hcon).2)
            have hWpos : ∀ j ∈ Finset.Icc 1 S.N, 0 < W j := by
              intro j hj
              rw [hW, Finset.sum_insert (hnotin j hj)]
              simp only [hwα]
              exact hGA1 j hj
            have h1mem : 1 ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨le_rfl, hN1⟩
            have hW1 : W 1 < S.p + S.H1 := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hW hwα h1mem
              rw [hW, hall1]
              have : insert 1 (Finset.Icc 2 S.N) = Finset.Icc 1 S.N := by
                ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
              rw [this]
              simp only [hwα]; exact hGA2
            obtain ⟨j0, hj0, hj0min⟩ := Finset.exists_min_image (Finset.Icc 1 S.N) W ⟨1, h1mem⟩
            obtain ⟨e0, he0⟩ : ∃ e0, e0 = min (W j0) (S.p + S.H1 - W 1) := ⟨_, rfl⟩
            have he0pos : 0 < e0 := by rw [he0]; exact lt_min (hWpos j0 hj0) (by linarith)
            have he0W : ∀ j ∈ Finset.Icc 1 S.N, e0 ≤ W j := fun j hj => by
              rw [he0]; exact (min_le_left _ _).trans (hj0min j hj)
            have he01 : e0 ≤ S.p + S.H1 - W 1 := by rw [he0]; exact min_le_right _ _
            have hNpos : (0:ℝ) < S.N := by exact_mod_cast hN1
            refine ⟨e0 / S.N, ?_⟩
            rw [hCoer]
            refine ⟨by positivity, ?_⟩
            intro z hz
            rw [hTF] at hz
            obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ j, d j = if j = 1 then z 1 else z j - z (S.succ j) := ⟨_, fun _ => rfl⟩
            have hd0 : ∀ j ∈ Finset.Icc 2 S.N, 0 ≤ d j := by
              intro j hj
              have := (Finset.mem_Icc.1 hj).1
              rw [hd, if_neg (by omega)]
              linarith [hz j hj]
            have hzd : ∀ n k, k ≤ n → k ∈ Finset.Icc 1 S.N → z k = ∑ j ∈ insert k (S.successors k), d j := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hsucclt hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsmem hsucclt' hsuccrec hsucc1 hM1 hm1 h1mem hW1 hj0 he0 he0pos he01 hNpos hd
              intro n
              induction n with
              | zero => intro k hk hk'; have := (Finset.mem_Icc.1 hk').1; omega
              | succ n ih =>
                intro k hk hk'
                have hk2 := Finset.mem_Icc.1 hk'
                rw [Finset.sum_insert (fun hcon => lt_irrefl _ (hsucclt' k hk' k hcon))]
                by_cases h1 : k = 1
                · subst h1; rw [hsucc1, hd]; simp
                · have hk3 : k ∈ Finset.Icc 2 S.N := Finset.mem_Icc.2 ⟨by omega, hk2.2⟩
                  rw [hsuccrec k hk3, ← ih (S.succ k) (by have := hsucclt k hk'; omega) (hsmem k hk3), hd, if_neg h1]
                  ring
            have hsum : ∑ k ∈ Finset.Icc 1 S.N, w S.α k * z k = ∑ j ∈ Finset.Icc 1 S.N, W j * d j := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hmemsucc hsucc1 hM1 hm1 w hW h1mem hW1 hj0 he0 he0pos he01 hNpos z d hzd
              have e1 : ∑ k ∈ Finset.Icc 1 S.N, w S.α k * z k = ∑ k ∈ Finset.Icc 1 S.N, ∑ j ∈ insert k (S.successors k), w S.α k * d j := by
                refine Finset.sum_congr rfl fun k hk => ?_
                rw [hzd k k le_rfl hk, Finset.mul_sum]
              rw [e1]
              rw [Finset.sum_comm' (s' := fun j => insert j (allPredecessors S j)) (t' := Finset.Icc 1 S.N)]
              · refine Finset.sum_congr rfl fun j hj => ?_
                rw [hW, Finset.sum_mul]
              · intro k j
                unfold allPredecessors
                simp only [Finset.mem_insert, Finset.mem_filter]
                constructor
                · rintro ⟨hk, rfl | hj⟩
                  · exact ⟨Or.inl rfl, hk⟩
                  · exact ⟨Or.inr ⟨hk, hj⟩, ((hmemsucc k j).1 hj).2⟩
                · rintro ⟨rfl | ⟨hk, hj⟩, hj'⟩
                  · exact ⟨hj', Or.inl rfl⟩
                  · exact ⟨hk, Or.inr hj⟩
            have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 S.N, f j = f 1 + ∑ j ∈ Finset.Icc 2 S.N, f j := by
              intro f
              have : Finset.Icc 1 S.N = insert 1 (Finset.Icc 2 S.N) := by
                ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
              rw [this, Finset.sum_insert (by simp)]
            obtain ⟨E, hE⟩ : ∃ E, E = ∑ j ∈ Finset.Icc 2 S.N, d j := ⟨_, rfl⟩
            have habs : ∀ k ∈ Finset.Icc 1 S.N, |z k| ≤ |z 1| + E := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hreach hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hmemsucc hsucc1 hM1 hm1 h1mem hW1 hj0 he0 he0pos he01 hNpos z d hd hd0 hzd hsum E hE
              intro k hk
              have hd1 : d 1 = z 1 := by rw [hd, if_pos rfl]
              have hE0 : 0 ≤ E := by rw [hE]; exact Finset.sum_nonneg hd0
              have hsubs : insert k (S.successors k) ⊆ Finset.Icc 1 S.N := by
                intro a ha
                rcases Finset.mem_insert.1 ha with rfl | ha
                · exact hk
                · exact ((hmemsucc k a).1 ha).2
              have h1in : 1 ∈ insert k (S.successors k) := by
                by_cases h1 : k = 1
                · rw [h1]; exact Finset.mem_insert_self _ _
                · have := Finset.mem_Icc.1 hk
                  exact Finset.mem_insert_of_mem (hreach k (Finset.mem_Icc.2 ⟨by omega, this.2⟩))
              have hzk : z k = z 1 + ∑ j ∈ (insert k (S.successors k)).erase 1, d j := by
                rw [hzd k k le_rfl hk, ← Finset.add_sum_erase _ _ h1in, hd1]
              have hsub2 : (insert k (S.successors k)).erase 1 ⊆ Finset.Icc 2 S.N := by
                intro a ha
                have h3 := Finset.mem_erase.1 ha
                have h4 := Finset.mem_Icc.1 (hsubs h3.2)
                exact Finset.mem_Icc.2 ⟨by have := h3.1; omega, h4.2⟩
              have h5 : ∑ j ∈ (insert k (S.successors k)).erase 1, d j ≤ E := by
                rw [hE]
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun j hj _ => hd0 j hj
              have h6 : 0 ≤ ∑ j ∈ (insert k (S.successors k)).erase 1, d j :=
                Finset.sum_nonneg fun j hj => hd0 j (hsub2 hj)
              rw [hzk]
              refine (abs_add_le _ _).trans ?_
              rw [abs_of_nonneg h6]
              linarith
            have hA1 : ∑ k ∈ Finset.Icc 1 S.N, |z k| ≤ S.N * (|z 1| + E) := by
              refine (Finset.sum_le_sum habs).trans (le_of_eq ?_)
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
            have hd1 : d 1 = z 1 := by rw [hd, if_pos rfl]
            have hB1 : e0 * E ≤ ∑ j ∈ Finset.Icc 2 S.N, W j * d j := by
              rw [hE, Finset.mul_sum]
              exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (he0W j (h12 j hj)) (hd0 j hj)
            have hC1 : e0 * |z 1| ≤ W 1 * z 1 + (S.p + S.H1) * max (-z 1) 0 := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 h1mem hW1 hj0 he0 he0pos he0W he01 hNpos z hsum hE hA1 hd1 hB1
              have hw1 := he0W 1 h1mem
              rcases le_total 0 (z 1) with h | h
              · rw [abs_of_nonneg h, max_eq_right (by linarith)]
                nlinarith
              · rw [abs_of_nonpos h, max_eq_left (by linarith)]
                nlinarith
            rw [hsum]
            have hsp := hsplit (fun j => W j * d j)
            simp only [hd1] at hsp
            rw [hsp]
            have : e0 / S.N * ∑ k ∈ Finset.Icc 1 S.N, |z k| ≤ e0 * (|z 1| + E) := by
              calc e0 / S.N * ∑ k ∈ Finset.Icc 1 S.N, |z k| ≤ e0 / S.N * (S.N * (|z 1| + E)) :=
                    mul_le_mul_of_nonneg_left hA1 (by positivity)
                _ = e0 * (|z 1| + E) := by field_simp
            linarith
          have hbcoer : ∀ β ε, Coer β ε → ∀ z, TF z → ε * ∑ k ∈ Finset.Icc 1 S.N, |z k| ≤ b β z := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hbl_nonneg hΛ0 hbl_lower hbl_cont hbl_convex hsucc1 hM1 hm1 hb hCoer hcoer
            intro β ε hc z hz
            rw [hCoer] at hc
            rw [hb]
            refine (hc.2 z hz).trans ?_
            have := hpH.le
            gcongr
            exact max_le (hbl_lower _) (hbl_nonneg _)
          have hDm : ∀ t, Measurable (fun ω => D ω t) := by
            intro t
            simp only [hD]
            exact Finset.measurable_sum _ fun r _ => measurable_pi_apply _
          have hDad : ∀ (ω ω' : ℕ → ℝ) (a t : ℕ), a ≤ t → (∀ r, r + 1 < t → ω r = ω' r) → D ω a = D ω' a := by
            intro ω ω' a t hat h
            rw [hD, hD]
            refine Finset.sum_congr rfl fun r hr => ?_
            have := Finset.mem_Ico.1 hr
            exact h _ (by omega)
          have hOm : ∀ π, MeasurablePolicy π → ∀ q u, Measurable (fun ω => O π ω q u) := by
            intro π hπ q u
            simp only [hO]
            by_cases hu : 0 < u
            · simp only [if_pos hu]
              refine Measurable.add ?_ (hDm _)
              unfold decision
              exact (hπ _ _).comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
            · simp only [if_neg hu]
              exact measurable_const
          have hOad : ∀ (π : Policy) (ω ω' : ℕ → ℝ) (q : ℕ) (u : ℤ) (t : ℕ), u ≤ t → (∀ r, r + 1 < t → ω r = ω' r) → O π ω q u = O π ω' q u := by
            intro π ω ω' q u t hut h
            rw [hO, hO]
            by_cases hu : 0 < u
            · rw [if_pos hu, if_pos hu, hDad ω ω' _ t (by omega) h]
              congr 1
              unfold decision
              congr 1
              funext j
              have := j.2
              exact h _ (by omega)
            · rw [if_neg hu, if_neg hu]
          have hmk : ∀ G : (ℕ → ℝ) → ℕ → ℤ → ℝ, (∀ j u, Measurable (fun ω => G ω j u)) →
              (∀ (ω ω' : ℕ → ℝ) j (t : ℕ), (∀ r, r + 1 < t → ω r = ω' r) → G ω j t = G ω' j t) →
              ∃ π' : Policy, MeasurablePolicy π' ∧ ∀ ω j u, O π' ω j u = if 0 < u then G ω j u else x0 j (1 - u).toNat := by
            intro G hGm hGad
            obtain ⟨ex, hex⟩ : ∃ ex : (k : ℕ) → (Fin k → ℝ) → ℕ → ℝ, ∀ k x r, ex k x r =
                if h : r < k then x ⟨r, h⟩ else 0 := ⟨_, fun _ _ _ => rfl⟩
            obtain ⟨π', hπ'⟩ : ∃ π' : Policy, ∀ k x j, π' k x j = G (ex k x) j ((k + 1 : ℕ) : ℤ) - D (ex k x) (k+1) :=
              ⟨_, fun _ _ _ => rfl⟩
            refine ⟨π', ?_, ?_⟩
            · intro k j
              simp only [hπ']
              have hexm : Measurable (fun x : Fin k → ℝ => ex k x) := by
                refine measurable_pi_iff.2 fun r => ?_
                simp only [hex]
                by_cases hr : r < k
                · simp only [dif_pos hr]; fun_prop
                · simp only [dif_neg hr]; fun_prop
              exact ((hGm j _).comp hexm).sub ((hDm _).comp hexm)
            · intro ω j u
              rw [hO]
              by_cases hu : 0 < u
              · rw [if_pos hu, if_pos hu]
                obtain ⟨t, rfl⟩ : ∃ t : ℕ, u = ((t + 1 : ℕ) : ℤ) := ⟨(u - 1).toNat, by omega⟩
                rw [Int.toNat_natCast]
                change π' t (fun j : Fin t => ω j.val) j + D ω (t + 1) = G ω j ((t + 1 : ℕ) : ℤ)
                rw [hπ']
                have hag : ∀ r, r + 1 < t + 1 → ex t (fun j : Fin t => ω j.val) r = ω r := by
                  intro r hr
                  rw [hex, dif_pos (by omega)]
                rw [hGad _ ω j (t+1) hag, hDad _ ω (t+1) (t+1) le_rfl hag]
                ring
              · rw [if_neg hu, if_neg hu]
          have hDmono : ∀ ω : ℕ → ℝ, (∀ r, 0 ≤ ω r) → ∀ a c, a ≤ c → D ω a ≤ D ω c := by
            intro ω hω a c hac
            rw [hD, hD]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hac) fun r _ _ => hω _
          have hD0 : ∀ ω : ℕ → ℝ, D ω 0 = 0 := by
            intro ω; rw [hD]; simp
          have hDinf : ∀ᵐ ω ∂μ, Filter.Tendsto (fun t => D ω t) Filter.atTop Filter.atTop := by
            have hind : Pairwise (Function.onFun (fun X Y => ProbabilityTheory.IndepFun X Y μ) (fun (r : ℕ) (ω : ℕ → ℝ) => ω r)) := by
              intro a c hac
              rw [hμ]
              exact (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => S.ν) (X := fun _ x => x) (fun _ => measurable_id)).indepFun hac
            have hid : ∀ r, ProbabilityTheory.IdentDistrib (fun ω : ℕ → ℝ => ω r) (fun ω : ℕ → ℝ => ω 0) μ μ := by
              intro r
              refine ⟨(measurable_pi_apply r).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
              rw [hμ]
              exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) r).map_eq).trans ((measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) 0).map_eq).symm
            have hs := ProbabilityTheory.strong_law_ae_real (fun (r : ℕ) (ω : ℕ → ℝ) => ω r) (hcoord_int 0) hind hid
            filter_upwards [hs] with ω hω
            have hω' : Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ω j) / n) Filter.atTop (nhds (∫ x, x ∂S.ν)) := by
              have e := hcoord_mean 0
              rw [← e]; exact hω
            have h1 : Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ω j) / n * n) Filter.atTop Filter.atTop :=
              hω'.pos_mul_atTop hνmean tendsto_natCast_atTop_atTop
            have h2 : Filter.Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ω j) Filter.atTop Filter.atTop := by
              refine h1.congr' ?_
              filter_upwards [Filter.eventually_gt_atTop 0] with n hn
              have : (n:ℝ) ≠ 0 := by positivity
              field_simp
            have h3 : ∀ t, D ω (t + 1) = ∑ j ∈ Finset.range t, ω j := by
              intro t
              rw [hD, Finset.sum_Ico_eq_sum_range]
              simp
            rw [← Filter.tendsto_add_atTop_iff_nat 1]
            simpa only [h3] using h2
          obtain ⟨Fl, hFl⟩ : ∃ Fl : Policy → Prop, ∀ π, Fl π ↔ ∃ K : ℝ, ∀ᵐ ω ∂μ, ∀ v : ℕ, 1 ≤ v → ∀ k ∈ Finset.Icc 1 S.N,
              -K + D ω (v - m S.N) ≤ O π ω k v := ⟨_, fun _ => Iff.rfl⟩
          have hfloor : ∀ π, S.Feasible x0 π → ∃ π', S.Feasible x0 π' ∧ Fl π' ∧
              (∀ᵐ ω ∂μ, ∀ β ε, Coer β ε → ∀ τ : ℕ, b β (Z π' ω τ) ≤ b β (Z π ω τ)) := by
            intro π hπ
            obtain ⟨hπm, hπf⟩ := hπ
            rw [← hμ] at hπf
            obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ k ∈ Finset.Icc 1 S.N, ∑ s ∈ Finset.range (m S.N + 2), |x0 k s| := ⟨_, rfl⟩
            have hK0 : 0 ≤ K := by
              rw [hK]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
            have hKx : ∀ k ∈ Finset.Icc 1 S.N, ∀ s, s < m S.N + 2 → -K ≤ x0 k s := by
              intro k hk s hs
              have h1 : |x0 k s| ≤ ∑ s ∈ Finset.range (m S.N + 2), |x0 k s| :=
                Finset.single_le_sum (f := fun s => |x0 k s|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hs)
              have h2 : ∑ s ∈ Finset.range (m S.N + 2), |x0 k s| ≤ K := by
                rw [hK]
                exact Finset.single_le_sum (f := fun k => ∑ s ∈ Finset.range (m S.N + 2), |x0 k s|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hk
              have h3 := neg_abs_le (x0 k s)
              linarith
            have hNmem : S.N ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨hN1, le_rfl⟩
            have hmN : ∀ k ∈ Finset.Icc 1 S.N, m k ≤ m S.N := fun k hk =>
              hmmono k hk S.N hNmem (Finset.mem_Icc.1 hk).2
            obtain ⟨F, hF⟩ : ∃ F : (ℕ → ℝ) → ℕ → ℤ → ℝ, ∀ ω j u, F ω j u = -K + D ω (u - ((m S.N - m j : ℕ) : ℤ)).toNat := ⟨_, fun _ _ _ => rfl⟩
            obtain ⟨π', hπ'm, hπ'⟩ := hmk (fun ω j u => max (O π ω j u) (F ω j u))
              (fun j u => by
                refine (hOm π hπm j u).max ?_
                simp only [hF]
                exact (hDm _).const_add _)
              (fun ω ω' j t h => by
                rw [hOad π ω ω' j t t le_rfl h, hF, hF, hDad ω ω' _ t (by omega) h])
            have hF0 : ∀ ω j (u : ℤ), u ≤ ((m S.N - m j : ℕ) : ℤ) → F ω j u = -K := by
              intro ω j u hu
              rw [hF, show (u - ((m S.N - m j : ℕ) : ℤ)).toNat = 0 by omega, hD0, add_zero]
            have hO0 : ∀ π'' : Policy, ∀ ω k (u : ℤ), ¬ 0 < u → O π'' ω k u = x0 k (1 - u).toNat := by
              intro π'' ω k u hu
              rw [hO, if_neg hu]
            -- in the window the formula is uniform
            have hwin : ∀ ω, ∀ k ∈ Finset.Icc 1 S.N, ∀ u : ℤ, -(m k : ℤ) ≤ u → O π' ω k u = max (O π ω k u) (F ω k u) := by
              intro ω k hk u hu
              rw [hπ']
              by_cases h0 : 0 < u
              · rw [if_pos h0]
              · rw [if_neg h0, hO0 π ω k u h0, hF0 ω k u (by omega), max_eq_left]
                have := hmN k hk
                exact hKx k hk _ (by omega)
            have hge : ∀ ω k u, O π ω k u ≤ O π' ω k u := by
              intro ω k u
              rw [hπ']
              by_cases h0 : 0 < u
              · rw [if_pos h0]; exact le_max_left _ _
              · rw [if_neg h0, hO0 π ω k u h0]
            refine ⟨π', ⟨hπ'm, ?_⟩, ?_, ?_⟩
            · rw [← hμ]
              filter_upwards [hπf, hdemnn] with ω hf hω
              rw [hfeasO] at hf ⊢
              obtain ⟨hf1, hf2⟩ := hf
              have hFmono : ∀ j (u u' : ℤ), u ≤ u' → F ω j u ≤ F ω j u' := by
                intro j u u' huu
                rw [hF, hF]
                have := hDmono ω hω (u - ((m S.N - m j : ℕ) : ℤ)).toNat (u' - ((m S.N - m j : ℕ) : ℤ)).toNat (by omega)
                linarith
              refine ⟨fun q hq u => ?_, fun q hq k hk u => ?_⟩
              · by_cases h0 : 0 < u
                · rw [hwin ω q hq u (by omega), hwin ω q hq (u+1) (by omega)]
                  exact max_le_max (hf1 q hq u) (hFmono _ _ _ (by omega))
                · rw [hO0 π' ω q u h0, ← hO0 π ω q u h0]
                  exact (hf1 q hq u).trans (hge _ _ _)
              · have hk' := hk
                unfold Model.predecessors at hk'
                obtain ⟨hkI, hks⟩ := Finset.mem_filter.1 hk'
                have hk2 : k ∈ Finset.Icc 2 S.N := by
                  have h1 := Finset.mem_Icc.1 hkI
                  have h2 := Finset.mem_Icc.1 hq
                  refine Finset.mem_Icc.2 ⟨?_, h1.2⟩
                  by_contra hcon
                  have : k = 1 := by omega
                  rw [this, hs1] at hks
                  omega
                have hmr := hmrec k hk2
                rw [hks] at hmr
                by_cases h0 : 0 < u
                · rw [hwin ω q hq u (by omega), hwin ω k hkI (u - S.lead k) (by omega)]
                  refine max_le_max (hf2 q hq k hk u) (le_of_eq ?_)
                  have := hmN k hkI
                  rw [hF, hF]
                  congr 3
                  omega
                · rw [hO0 π' ω q u h0, ← hO0 π ω q u h0]
                  exact (hf2 q hq k hk u).trans (hge _ _ _)
            · rw [hFl]
              refine ⟨K, ?_⟩
              filter_upwards [hdemnn] with ω hω v hv k hk
              rw [hwin ω k hk v (by omega)]
              refine le_trans ?_ (le_max_right _ _)
              rw [hF]
              have := hDmono ω hω (v - m S.N) ((v:ℤ) - ((m S.N - m k : ℕ) : ℤ)).toNat (by omega)
              linarith
            · filter_upwards [hπf, hdemnn] with ω hf hω β ε hc τ
              have hTFz := hZTF π ω hf τ
              obtain ⟨f, hfd⟩ : ∃ f : ℝ, f = -K + D ω (τ - m S.N) - D ω τ := ⟨_, rfl⟩
              have hf0 : f ≤ 0 := by
                have := hDmono ω hω (τ - m S.N) τ (by omega)
                linarith
              have hz' : ∀ k ∈ Finset.Icc 1 S.N, Z π' ω τ k = max (Z π ω τ k) f := by
                intro k hk
                have hmk' := hmN k hk
                rw [hZ, hZ, hwin ω k hk _ (by omega), hF, hfd, ← max_sub_sub_right]
                congr 5
                omega
              generalize Z π' ω τ = z' at hz' ⊢
              generalize Z π ω τ = z at hz' hTFz ⊢
              obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ k, u k = min (z k - f) 0 := ⟨_, fun _ => rfl⟩
              have huTF : TF u := by
                rw [hTF] at hTFz ⊢
                intro k hk
                rw [hu, hu]
                exact min_le_min (by linarith [hTFz k hk]) le_rfl
              rw [hCoer] at hc
              have hcu := hc.2 u huTF
              have hcu0 : 0 ≤ ε * ∑ k ∈ Finset.Icc 1 S.N, |u k| := mul_nonneg hc.1.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              have hzu : ∀ k ∈ Finset.Icc 1 S.N, z' k = z k - u k := by
                intro k hk
                rw [hz' k hk, hu]
                rcases le_total (z k) f with h | h
                · rw [max_eq_right h, min_eq_left (by linarith)]; ring
                · rw [max_eq_left h, min_eq_right (by linarith)]; ring
              have h1mem : (1:ℕ) ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨le_rfl, hN1⟩
              have hblneg : ∀ y, y ≤ 0 → bl y = Λ - y := by
                intro y hy
                rw [hbl, hΛ]
                have e : ∫ x, max (x - y) 0 ∂S.leadDemandLaw = ∫ x, (x - y) ∂S.leadDemandLaw := by
                  refine integral_congr_ae ?_
                  filter_upwards [hlead_nn] with x hx
                  exact max_eq_left (by linarith)
                rw [e, integral_sub hlead_int (integrable_const y)]
                simp
              have hbl1 : bl (z' 1) - bl (z 1) ≤ u 1 := by
                rw [hz' 1 h1mem, hu]
                rcases le_total (z 1) f with h | h
                · rw [max_eq_right h, min_eq_left (by linarith), hblneg _ hf0, hblneg _ (h.trans hf0)]
                  linarith
                · rw [max_eq_left h, min_eq_right (by linarith)]; simp
              have hu1 : max (-u 1) 0 = -u 1 := max_eq_left (by rw [hu]; have := min_le_right (z 1 - f) 0; linarith)
              rw [hu1] at hcu
              rw [hb, hb]
              have e : ∑ k ∈ Finset.Icc 1 S.N, w β k * z' k = ∑ k ∈ Finset.Icc 1 S.N, w β k * z k - ∑ k ∈ Finset.Icc 1 S.N, w β k * u k := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun k hk => by rw [hzu k hk]; ring
              rw [e]
              have := mul_le_mul_of_nonneg_left hbl1 hpH.le
              linarith
          have hfinal : ∀ π : Policy, S.Feasible x0 π → Fl π → ∃ π' : Policy, S.Feasible x0 π' ∧
              (∀ᵐ ω ∂μ, ∃ T : ℕ, ∀ t ≥ T, 1 ≤ t → LocalBalanceAt S x0 π' ω i n t) ∧
              (∀ᵐ ω ∂μ, ∀ β : ℝ, 0 ≤ β → ∀ t ≥ 1,
                (atDiscount S β).periodCost π' ω t ≤ (atDiscount S β).periodCost π ω t) := by
            intro π hπ hfl
            obtain ⟨hπm, hπf⟩ := hπ
            rw [← hμ] at hπf
            obtain ⟨hnP, hnmin⟩ := hn
            have hi2 := Finset.mem_Icc.1 hi
            have hP : ∀ k ∈ S.predecessors i, k ∈ Finset.Icc 2 S.N ∧ S.succ k = i ∧ k ≠ i ∧ k ≠ 1 := by
              intro k hk
              unfold Model.predecessors at hk
              obtain ⟨hkI, hks⟩ := Finset.mem_filter.1 hk
              have h1 := Finset.mem_Icc.1 hkI
              have h1' : k ≠ 1 := by
                intro hk1
                rw [hk1, hs1] at hks
                omega
              have h2 := hsucclt k hkI
              exact ⟨Finset.mem_Icc.2 ⟨by omega, h1.2⟩, hks, by omega, h1'⟩
            have hPM : ∀ k ∈ S.predecessors i, S.M k = S.lead k + S.M i := by
              intro k hk
              have := hMrec k (hP k hk).1
              rwa [(hP k hk).2.1] at this
            have hNmem : S.N ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨hN1, le_rfl⟩
            have hleadN : ∀ k ∈ S.predecessors i, S.lead k ≤ m S.N := by
              intro k hk
              have h1 := hmrec k (hP k hk).1
              have h2 := hmmono k (h12 k (hP k hk).1) S.N hNmem (Finset.mem_Icc.1 (hP k hk).1).2
              omega
            obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Finset ℕ, ∀ k, Q k = insert k ((S.predecessors i).filter (fun q => S.lead k ≤ S.lead q)) := ⟨_, fun _ => rfl⟩
            have hQne : ∀ k, (Q k).Nonempty := fun k => by rw [hQ]; exact Finset.insert_nonempty _ _
            have hQmem : ∀ k ∈ S.predecessors i, ∀ q, q ∈ Q k ↔ (q ∈ S.predecessors i ∧ S.lead k ≤ S.lead q) := by
              intro k hk q
              rw [hQ, Finset.mem_insert, Finset.mem_filter]
              constructor
              · rintro (rfl | h)
                · exact ⟨hk, le_rfl⟩
                · exact h
              · exact Or.inr
            obtain ⟨c, hc⟩ : ∃ c : (ℕ → ℝ) → ℕ → ℤ → ℝ, ∀ ω k u, c ω k u =
                (Q k).inf' (hQne k) (fun q => O π ω q (u - ((S.lead q - S.lead k : ℕ) : ℤ))) := ⟨_, fun _ _ _ => rfl⟩
            have hcm : ∀ k u, Measurable (fun ω => c ω k u) := by
              intro k u
              refine measurable_of_Ici fun a => ?_
              have hset : (fun ω => c ω k u) ⁻¹' Set.Ici a
                  = ⋂ q ∈ Q k, {ω | a ≤ O π ω q (u - ((S.lead q - S.lead k : ℕ) : ℤ))} := by
                ext x; simp [hc, Finset.le_inf'_iff]
              rw [hset]
              exact Finset.measurableSet_biInter _ fun q _ => measurableSet_le measurable_const (hOm π hπm q _)
            obtain ⟨π1, hπ1m, hπ1⟩ := hmk (fun ω j u => if j ∈ S.predecessors i then max (x0 j 1) (c ω j u) else O π ω j u)
              (fun j u => by
                by_cases hj : j ∈ S.predecessors i
                · simp only [if_pos hj]
                  exact measurable_const.max (hcm j u)
                · simp only [if_neg hj]
                  exact hOm π hπm j u)
              (fun ω ω' j t h => by
                by_cases hj : j ∈ S.predecessors i
                · simp only [if_pos hj]
                  rw [hc, hc]
                  congr 1
                  refine Finset.inf'_congr _ rfl fun q _ => ?_
                  exact hOad π ω ω' q _ t (by omega) h
                · simp only [if_neg hj]
                  exact hOad π ω ω' j t t le_rfl h)
            have hO0 : ∀ π'' : Policy, ∀ ω k (u : ℤ), ¬ 0 < u → O π'' ω k u = x0 k (1 - u).toNat := by
              intro π'' ω k u hu
              rw [hO, if_neg hu]
            have hO1j : ∀ ω j u, j ∉ S.predecessors i → O π1 ω j u = O π ω j u := by
              intro ω j u hj
              rw [hπ1]
              by_cases hu : 0 < u
              · rw [if_pos hu, if_neg hj]
              · rw [if_neg hu, hO0 π ω j u hu]
            have hO1k : ∀ ω, ∀ k ∈ S.predecessors i, ∀ u, 0 < u → O π1 ω k u = max (x0 k 1) (c ω k u) := by
              intro ω k hk u hu
              rw [hπ1, if_pos hu, if_pos hk]
            have hO10 : ∀ ω j (u : ℤ), ¬ 0 < u → O π1 ω j u = O π ω j u := by
              intro ω j u hu
              rw [hO0 _ _ _ _ hu, hO0 _ _ _ _ hu]
            have hmono : ∀ ω, S.PathFeasible x0 π ω → ∀ q ∈ Finset.Icc 1 S.N, ∀ u u' : ℤ, u ≤ u' → O π ω q u ≤ O π ω q u' := by
              intro ω hf q hq u u' huu
              rw [hfeasO] at hf
              obtain ⟨d, rfl⟩ : ∃ d : ℕ, u' = u + d := ⟨(u' - u).toNat, by omega⟩
              clear huu
              induction d with
              | zero => simp
              | succ d ih =>
                refine ih.trans ?_
                have := hf.1 q hq (u + d)
                push_cast
                rwa [add_assoc] at this
            have hle1 : ∀ ω, S.PathFeasible x0 π ω → ∀ j u, O π1 ω j u ≤ O π ω j u := by
              intro ω hf j u
              by_cases hj : j ∈ S.predecessors i
              · by_cases hu : 0 < u
                · rw [hO1k ω j hj u hu]
                  refine max_le ?_ ?_
                  · have h1 := hmono ω hf j (h12 j (hP j hj).1) 0 u hu.le
                    rw [hO0 π ω j 0 (by omega)] at h1
                    simpa using h1
                  · rw [hc]
                    refine (Finset.inf'_le _ ((hQmem j hj j).2 ⟨hj, le_rfl⟩)).trans ?_
                    simp
                · exact (hO10 ω j u hu).le
              · exact (hO1j ω j u hj).le
            have hfeas1 : S.Feasible x0 π1 := by
              refine ⟨hπ1m, ?_⟩
              rw [← hμ]
              filter_upwards [hπf] with ω hf0
              have hle := hle1 ω hf0
              have hmo := hmono ω hf0
              have hf := hf0
              rw [hfeasO] at hf ⊢
              obtain ⟨hf1, hf2⟩ := hf
              refine ⟨fun q hq u => ?_, fun q hq k hk u => ?_⟩
              · by_cases hqP : q ∈ S.predecessors i
                · by_cases hu : 0 < u
                  · rw [hO1k ω q hqP u hu, hO1k ω q hqP (u+1) (by omega)]
                    refine max_le_max le_rfl ?_
                    rw [hc, hc]
                    refine Finset.le_inf' _ _ fun k hk => (Finset.inf'_le _ hk).trans ?_
                    have hk' := (hQmem q hqP k).1 hk
                    exact hmo k (h12 k (hP k hk'.1).1) _ _ (by omega)
                  · by_cases hu1 : 0 < u + 1
                    · rw [hO1k ω q hqP (u+1) hu1, hO0 π1 ω q u hu]
                      have : u = 0 := by omega
                      rw [this]
                      exact le_max_left _ _
                    · rw [hO10 ω q u hu, hO10 ω q (u+1) hu1]
                      exact hf1 q hq u
                · rw [hO1j ω q u hqP, hO1j ω q (u+1) hqP]
                  exact hf1 q hq u
              · by_cases hkP : k ∈ S.predecessors i
                · have hqi : q = i := by
                    have h1 := (hP k hkP).2.1
                    unfold Model.predecessors at hk
                    rw [← (Finset.mem_filter.1 hk).2, h1]
                  subst hqi
                  have hqn : q ∉ S.predecessors q := fun h => (hP q h).2.2.1 rfl
                  rw [hO1j ω q u hqn]
                  by_cases hu : 0 < u - S.lead k
                  · rw [hO1k ω k hkP _ hu]
                    refine le_trans ?_ (le_max_right _ _)
                    rw [hc]
                    refine Finset.le_inf' _ _ fun q' hq' => ?_
                    obtain ⟨hq'P, hq'l⟩ := (hQmem k hkP q').1 hq'
                    have := hf2 q hq q' hq'P u
                    rwa [show u - (S.lead k : ℤ) - ((S.lead q' - S.lead k : ℕ) : ℤ) = u - S.lead q' by omega]
                  · rw [hO10 ω k _ hu]
                    exact hf2 q hq k hk u
                · rw [hO1j ω k _ hkP]
                  exact (hle q u).trans (hf2 q hq k hk u)
            obtain ⟨π', hj', hi', hfeas', hcost'⟩ := hdom π1 hfeas1
            rw [← hμ] at hcost'
            refine ⟨π', hfeas', ?_, ?_⟩
            · obtain ⟨K, hK⟩ := (hFl π).1 hfl
              filter_upwards [hπf, hK, hDinf] with ω hf hKω hDω
              obtain ⟨T0, hT0⟩ := Filter.tendsto_atTop_atTop.1 hDω (K + ∑ k ∈ Finset.Icc 1 S.N, |x0 k 1|)
              obtain ⟨V, hV⟩ : ∃ V : ℤ, V = T0 + 2 * m S.N + 1 := ⟨_, rfl⟩
              -- eventually the cap is the active term
              have hck : ∀ k ∈ S.predecessors i, ∀ u : ℤ, V ≤ u → O π1 ω k u = c ω k u := by
                intro k hk u hu
                rw [hO1k ω k hk u (by omega)]
                refine max_eq_right ?_
                rw [hc]
                refine Finset.le_inf' _ _ fun q hq => ?_
                obtain ⟨hqP, hql⟩ := (hQmem k hk q).1 hq
                have hlq := hleadN q hqP
                obtain ⟨v, hv⟩ : ∃ v : ℕ, u - ((S.lead q - S.lead k : ℕ) : ℤ) = v := ⟨(u - ((S.lead q - S.lead k : ℕ) : ℤ)).toNat, by omega⟩
                rw [hv]
                have h1 := hKω v (by omega) q (h12 q (hP q hqP).1)
                have h2 := hT0 (v - m S.N) (by omega)
                have h3 : |x0 k 1| ≤ ∑ k ∈ Finset.Icc 1 S.N, |x0 k 1| :=
                  Finset.single_le_sum (f := fun k => |x0 k 1|) (fun _ _ => abs_nonneg _) (h12 k (hP k hk).1)
                have h4 := le_abs_self (x0 k 1)
                linarith
              have hcc : ∀ k ∈ S.predecessors i, ∀ q ∈ S.predecessors i, S.lead k ≤ S.lead q → ∀ u : ℤ,
                  c ω k u ≤ c ω q (u - ((S.lead q - S.lead k : ℕ) : ℤ)) := by
                intro k hk q hq hkq u
                rw [hc ω q, hc ω k]
                refine Finset.le_inf' _ _ fun q' hq' => ?_
                obtain ⟨h1, h2⟩ := (hQmem q hq q').1 hq'
                refine (Finset.inf'_le _ ((hQmem k hk q').2 ⟨h1, hkq.trans h2⟩)).trans (le_of_eq ?_)
                congr 1
                omega
              have hOk : ∀ k ∈ S.predecessors i, ∀ q ∈ S.predecessors i, S.lead k ≤ S.lead q → ∀ u : ℤ, V + m S.N ≤ u →
                  O π' ω k u ≤ O π' ω q (u - ((S.lead q - S.lead k : ℕ) : ℤ)) := by
                intro k hk q hq hkq u hu
                have hlq := hleadN q hq
                rw [hj' ω k _ (hP k hk).2.2.1, hj' ω q _ (hP q hq).2.2.1, hck k hk u (by omega), hck q hq _ (by omega)]
                exact hcc k hk q hq hkq u
              have hOi : ∀ u : ℤ, V + 2 * m S.N ≤ u → O π' ω i u = O π' ω n (u - S.lead n) := by
                intro u hu
                have hln := hleadN n hnP
                rw [hi' ω u (by omega)]
                apply le_antisymm
                · rw [hj' ω n _ (hP n hnP).2.2.1]
                  exact Finset.inf'_le _ hnP
                · refine Finset.le_inf' _ _ fun q hq => ?_
                  have h1 := hOk n hnP q hq (hnmin q hq) (u - S.lead n) (by omega)
                  have h2 := hnmin q hq
                  rw [hj' ω q _ (hP q hq).2.2.1] at h1
                  refine h1.trans (le_of_eq ?_)
                  congr 1
                  omega
              refine ⟨(V + 2 * m S.N).toNat + S.M S.N, fun t ht ht1 => ?_⟩
              have hMN : ∀ k ∈ Finset.Icc 1 S.N, S.M k ≤ S.M S.N := fun k hk =>
                hMmono' k (Finset.mem_Icc.1 hk).1 S.N (Finset.mem_Icc.1 hk).2 le_rfl
              have hMi := hMN i hi
              have hPn := hPM n hnP
              have hsec : ∀ μ' ≤ S.M i, S.pos x0 π' ω i t (S.M i - μ') = S.pos x0 π' ω n t (S.M n - μ') := by
                intro μ' hμ'
                rw [hposO, hposO, hOi _ (by omega)]
                congr 2
                omega
              refine ⟨?_, hsec, ?_⟩
              · intro k hk q hq hkq μ' hμ'
                have hkI := Finset.mem_Icc.1 (hP k hk).1
                have hqI := Finset.mem_Icc.1 (hP q hq).1
                have h1 := hPM k hk
                have h2 := hPM q hq
                have h3 := hMmono' k (by omega) q hkq.le hqI.2
                have h4 := hMN k (h12 k (hP k hk).1)
                rw [hposO, hposO]
                have h5 := hOk k hk q hq (by omega) ((t:ℤ) - ((S.M k - μ' : ℕ) : ℤ)) (by omega)
                rw [show (t:ℤ) - ((S.M k - μ' : ℕ) : ℤ) - ((S.lead q - S.lead k : ℕ) : ℤ) = (t:ℤ) - ((S.M q - μ' : ℕ) : ℤ) by omega] at h5
                linarith
              · have h1 := hOi t (by omega)
                rw [hOpos _ _ _ _ ht1] at h1
                rw [hposO]
                linarith
            · filter_upwards [hπf, hcost'] with ω hf hcω β hβ t ht
              refine (hcω β hβ t ht).trans ?_
              have hdle : ∀ j, decision π1 ω j t ≤ decision π ω j t := by
                intro j
                have := hle1 ω hf j t
                rw [hOpos _ _ _ _ ht, hOpos _ _ _ _ ht] at this
                linarith
              have hdeq : ∀ j, j ∉ S.predecessors i → decision π1 ω j t = decision π ω j t := by
                intro j hj
                have := hO1j ω j t hj
                rw [hOpos _ _ _ _ ht, hOpos _ _ _ _ ht] at this
                linarith
              unfold Model.periodCost
              refine add_le_add ?_ ?_
              · refine Finset.sum_le_sum fun j hj => ?_
                by_cases hjP : j ∈ S.predecessors i
                · have h1 : 0 ≤ β ^ S.lead j := by positivity
                  have h2 : 0 ≤ β ^ S.lead j * S.h j := mul_nonneg h1 (hPred j hjP).le
                  exact mul_le_mul_of_nonneg_left (hdle j) h2
                · rw [hdeq j hjP]
              · rw [hdeq 1 (fun h => (hP 1 h).2.2.2 rfl)]
          have hr : ∃ (r : ℕ → ℕ) (w' : ℕ → ℝ),
              (∀ k ∈ Finset.Icc 1 S.N, k ≤ r k ∧ r k ∈ Finset.Icc 1 S.N ∧ 0 < w' (r k)) ∧
              (∀ k ∈ Finset.Icc 1 S.N, 0 ≤ w' k) ∧
              (∀ k ∈ Finset.Icc 2 S.N, r (S.succ k) ≤ r k) ∧
              (∀ z, TF z → ∑ k ∈ Finset.Icc 1 S.N, w' k * z k ≤ ∑ k ∈ Finset.Icc 1 S.N, w S.α k * z k) ∧
              (∀ B : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 S.N, w S.α k * B (r k) = ∑ k ∈ Finset.Icc 1 S.N, w' k * B k) := by
            clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA1 hGA2 hstop hsucclt hiterle hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w hw TF hTF hcoer
            obtain ⟨sb, hsb⟩ : ∃ sb : ℕ → Finset ℕ, ∀ j k, k ∈ sb j ↔ (k ∈ Finset.Icc 1 S.N ∧ ∃ n, (S.succStop^[n]) k = j) :=
              ⟨fun j => (Finset.Icc 1 S.N).filter (fun k => ∃ n, (S.succStop^[n]) k = j), fun j k => by rw [Finset.mem_filter]⟩
            have sbsub : ∀ j, sb j ⊆ Finset.Icc 1 S.N := fun j k hk => ((hsb j k).1 hk).1
            have sbge : ∀ j k, k ∈ sb j → j ≤ k := by
              intro j k hk
              obtain ⟨hk1, n, hn⟩ := (hsb j k).1 hk
              have := hiterle n k (Finset.mem_Icc.1 hk1).2
              omega
            have sbself : ∀ j ∈ Finset.Icc 1 S.N, j ∈ sb j := fun j hj => (hsb j j).2 ⟨hj, 0, rfl⟩
            have sbclos : ∀ j, ∀ k ∈ Finset.Icc 2 S.N, S.succ k ∈ sb j → k ∈ sb j := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hstop hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hsb
              intro j k hk h
              have hk2 := Finset.mem_Icc.1 hk
              have hk' : k ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨by omega, hk2.2⟩
              obtain ⟨_, n, hn⟩ := (hsb _ _).1 h
              refine (hsb _ _).2 ⟨hk', n+1, ?_⟩
              rw [Function.iterate_succ_apply, hstop k hk', hn]
            have sbpar : ∀ j, 1 ≤ j → ∀ k ∈ sb j, k ≠ j → k ∈ Finset.Icc 2 S.N ∧ S.succ k ∈ sb j := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hstop hiterle hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hsb
              intro j hj k hk hne
              obtain ⟨hk1, n, hn⟩ := (hsb _ _).1 hk
              have hk2 := Finset.mem_Icc.1 hk1
              obtain _ | n := n
              · exact absurd hn hne
              rw [Function.iterate_succ_apply, hstop k hk1] at hn
              by_cases h1 : k = 1
              · rw [h1, hs1] at hn
                have := hiterle n 0 (by omega)
                omega
              · have hk3 : k ∈ Finset.Icc 2 S.N := Finset.mem_Icc.2 ⟨by omega, hk2.2⟩
                have hs := hsucc k hk3
                exact ⟨hk3, (hsb _ _).2 ⟨Finset.mem_Icc.2 ⟨hs.1, by omega⟩, n, hn⟩⟩
            have sbtrans : ∀ i j k, k ∈ sb i → i ∈ sb j → k ∈ sb j := by
              clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hsb
              intro i j k hk hij
              obtain ⟨hk1, n, hn⟩ := (hsb _ _).1 hk
              obtain ⟨_, n', hn'⟩ := (hsb _ _).1 hij
              refine (hsb _ _).2 ⟨hk1, n' + n, ?_⟩
              rw [Function.iterate_add_apply, hn, hn']
            have sbT : ∀ i ∈ Finset.Icc 1 S.N, ∀ j, j ≤ i → j ∈ Finset.Icc 1 S.N → ∀ q, q ∈ sb i → q ∈ sb j → i ∈ sb j := by
              clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hiterle hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hsb sbself
              intro i hi j hji hj q hq hq'
              obtain ⟨hq1, n1, h1⟩ := (hsb _ _).1 hq
              obtain ⟨_, n2, h2⟩ := (hsb _ _).1 hq'
              by_cases hn : n1 ≤ n2
              · refine (hsb _ _).2 ⟨hi, n2 - n1, ?_⟩
                rw [← h1, ← Function.iterate_add_apply, show n2 - n1 + n1 = n2 by omega, h2]
              · have h3 : (S.succStop^[n1 - n2]) j = i := by
                  rw [← h2, ← Function.iterate_add_apply, show n1 - n2 + n2 = n1 by omega, h1]
                have := hiterle (n1 - n2) j (Finset.mem_Icc.1 hj).2
                have : i = j := by omega
                rw [this]; exact sbself j hj
            have sbTF : ∀ z, TF z → ∀ j ∈ Finset.Icc 1 S.N, ∀ k ∈ sb j, z j ≤ z k := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hTF hcoer sbpar
              intro z hz j hj k hk
              rw [hTF] at hz
              induction k using Nat.strong_induction_on with
              | _ k ih =>
                by_cases hkj : k = j
                · rw [hkj]
                · obtain ⟨h2, h3⟩ := sbpar j (Finset.mem_Icc.1 hj).1 k hk hkj
                  exact (ih _ (hsucc k h2).2 h3).trans (hz k h2)
            have hcnt : ∀ n k, k ∈ Finset.Icc 1 S.N → 1 ≤ (S.succStop^[n]) k → n + (S.succStop^[n]) k ≤ k := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hstop hsucclt hiterle hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer
              intro n
              induction n with
              | zero => intro k _ _; simp
              | succ n ih =>
                intro k hk h
                rw [Function.iterate_succ_apply'] at h ⊢
                have h0 : (S.succStop^[n]) k ≠ 0 := by
                  intro h0; rw [h0] at h; simp [Model.succStop] at h
                have h1 := ih k hk (by omega)
                have h2 := hiterle n k (Finset.mem_Icc.1 hk).2
                have h3 : (S.succStop^[n]) k ∈ Finset.Icc 1 S.N :=
                  Finset.mem_Icc.2 ⟨by omega, h2.trans (Finset.mem_Icc.1 hk).2⟩
                have h4 := hsucclt _ h3
                rw [hstop _ h3]
                omega
            have sbeq : ∀ j ∈ Finset.Icc 1 S.N, sb j = insert j (allPredecessors S j) ∧ j ∉ allPredecessors S j := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hsb hcnt
              intro j hj
              have hj1 := Finset.mem_Icc.1 hj
              have hmem : ∀ k ∈ Finset.Icc 1 S.N, j ∈ S.successors k ↔ ∃ n ∈ Finset.Icc 1 S.N, (S.succStop^[n]) k = j := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hj hj1
                intro k hk
                unfold Model.successors
                rw [Finset.mem_inter, Finset.mem_biUnion]
                constructor
                · rintro ⟨⟨n, hn, hn'⟩, _⟩
                  exact ⟨n, hn, (Finset.mem_singleton.1 hn').symm⟩
                · rintro ⟨n, hn, hn'⟩
                  exact ⟨⟨n, hn, Finset.mem_singleton.2 hn'.symm⟩, hj⟩
              constructor
              · ext k
                rw [Finset.mem_insert, hsb]
                unfold allPredecessors
                rw [Finset.mem_filter]
                constructor
                · rintro ⟨hk, n, hn⟩
                  have hk2 := Finset.mem_Icc.1 hk
                  by_cases hkj : k = j
                  · exact Or.inl hkj
                  · right
                    refine ⟨hk, (hmem k hk).2 ⟨n, ?_, hn⟩⟩
                    have h1 := hcnt n k hk (by omega)
                    have h0 : n ≠ 0 := by rintro rfl; exact hkj hn
                    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
                · rintro (rfl | ⟨hk, hk'⟩)
                  · exact ⟨hj, 0, rfl⟩
                  · obtain ⟨n, _, hn⟩ := (hmem k hk).1 hk'
                    exact ⟨hk, n, hn⟩
              · intro h
                unfold allPredecessors at h
                rw [Finset.mem_filter] at h
                obtain ⟨n, hn, hn'⟩ := (hmem j hj).1 h.2
                have h1 := hcnt n j hj (by omega)
                have := (Finset.mem_Icc.1 hn).1
                omega
            have sbpos : ∀ j ∈ Finset.Icc 1 S.N, 0 < ∑ k ∈ sb j, w S.α k := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA1 hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hw hcoer sbeq
              intro j hj
              rw [(sbeq j hj).1, Finset.sum_insert (sbeq j hj).2]
              have := hGA1 j hj
              unfold weightedHolding at this
              simpa only [hw] using this
            have main : ∀ d j, 1 ≤ j → j + d = S.N + 1 → ∃ (r : ℕ → ℕ) (w' : ℕ → ℝ),
                (∀ k, j ≤ k → k ≤ S.N → k ≤ r k ∧ r k ≤ S.N ∧ 0 < w' (r k)) ∧
                (∀ k, j ≤ k → k ≤ S.N → 0 ≤ w' k) ∧
                (∀ k, k < j → r k = k) ∧
                (∀ k ∈ Finset.Icc 2 S.N, j ≤ S.succ k → r (S.succ k) ≤ r k) ∧
                (∀ z, TF z → ∑ k ∈ Finset.Icc 1 S.N, w' k * z k ≤ ∑ k ∈ Finset.Icc 1 S.N, w S.α k * z k) ∧
                (∀ B : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 S.N, w S.α k * B (r k) = ∑ k ∈ Finset.Icc 1 S.N, w' k * B k) ∧
                (∀ q, 1 ≤ q → q < j → ∀ k ∈ Finset.Icc 1 S.N, (k ∈ sb q ↔ r k ∈ sb q)) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w hcoer sb sbsub sbge sbself sbclos sbpar sbtrans sbT sbTF sbpos
              intro d
              induction d with
              | zero =>
                intro j hj hjd
                refine ⟨id, w S.α, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro k h1 h2; omega
                · intro k h1 h2; omega
                · intro k _; rfl
                · intro k hk h; have := hsucc k hk; have := Finset.mem_Icc.1 hk; omega
                · intro z _; exact le_rfl
                · intro B; rfl
                · intro q _ _ k _; rfl
              | succ d ih =>
                intro j hj hjd
                obtain ⟨r, w', h1, h2, h2'', h3, h4, h5, h7⟩ := ih (j+1) (by omega) (by omega)
                have hjN : j ≤ S.N := by omega
                have hjm : j ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨hj, hjN⟩
                have hfil : ∀ F : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 S.N, F k * (if k ∈ sb j then 1 else 0) = ∑ k ∈ sb j, F k := by
                  intro F
                  rw [← Finset.sum_subset (sbsub j) (f := fun k => F k * (if k ∈ sb j then 1 else 0))]
                  · exact Finset.sum_congr rfl fun k hk => by simp [hk]
                  · intro k _ hk; simp [hk]
                have hsum : 0 < ∑ k ∈ sb j, w' k := by
                  clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w hcoer sb sbpos j hj hjd r w' h5 h7 hjN hjm hfil
                  have e := h5 (fun k => if k ∈ sb j then 1 else 0)
                  rw [hfil w'] at e
                  rw [← e]
                  have : ∑ k ∈ Finset.Icc 1 S.N, w S.α k * (if r k ∈ sb j then 1 else 0) = ∑ k ∈ Finset.Icc 1 S.N, w S.α k * (if k ∈ sb j then 1 else 0) := by
                    refine Finset.sum_congr rfl fun k hk => ?_
                    have := h7 j hj (by omega) k hk
                    simp only [this]
                  rw [this, hfil]
                  exact sbpos j hjm
                have hex : ∃ l, 0 < ∑ k ∈ (sb j).filter (fun k => k ≤ l), w' k := by
                  refine ⟨S.N, ?_⟩
                  rw [Finset.filter_true_of_mem]
                  · exact hsum
                  · intro k hk; exact (Finset.mem_Icc.1 (sbsub j hk)).2
                obtain ⟨l, hl, hlmin⟩ : ∃ l, 0 < ∑ k ∈ (sb j).filter (fun k => k ≤ l), w' k ∧
                    ∀ l' < l, ¬ 0 < ∑ k ∈ (sb j).filter (fun k => k ≤ l'), w' k :=
                  ⟨Nat.find hex, Nat.find_spec hex, fun l' h => Nat.find_min hex h⟩
                have hjl : j ≤ l := by
                  by_contra hcon
                  rw [Finset.filter_false_of_mem] at hl
                  · simp at hl
                  · intro k hk; have := sbge j k hk; omega
                have hlsb : l ∈ sb j := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hj hjd hjN hjm hsum hex l hl hlmin hjl
                  by_contra hcon
                  refine hlmin (l-1) (by omega) ?_
                  convert hl using 2
                  refine Finset.filter_congr fun k hk => ?_
                  have : k ≠ l := by rintro rfl; exact hcon hk
                  omega
                have hlN : l ≤ S.N := (Finset.mem_Icc.1 (sbsub j hlsb)).2
                obtain ⟨p, hp⟩ : ∃ p, p = ∑ k ∈ (sb j).filter (fun k => k ≤ l), w' k := ⟨_, rfl⟩
                have hp0 : 0 < p := by rw [hp]; exact hl
                have hple : p ≤ w' l := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer sb j hj hjd hjN hjm hsum hex l hl hlmin hjl hlsb hlN hp hp0
                  have e : (sb j).filter (fun k => k ≤ l) = insert l ((sb j).filter (fun k => k ≤ l - 1)) := by
                    clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hj hjd hjN hjm hsum hex l hl hjl hlsb hlN hp hp0
                    ext k
                    simp only [Finset.mem_filter, Finset.mem_insert]
                    constructor
                    · rintro ⟨a, b'⟩
                      by_cases hkl : k = l
                      · exact Or.inl hkl
                      · exact Or.inr ⟨a, by omega⟩
                    · rintro (rfl | ⟨a, b'⟩)
                      · exact ⟨hlsb, le_rfl⟩
                      · exact ⟨a, by omega⟩
                  have hn : l ∉ (sb j).filter (fun k => k ≤ l - 1) := by
                    rw [Finset.mem_filter]; rintro ⟨_, h⟩; omega
                  rw [hp, e, Finset.sum_insert hn]
                  have := hlmin (l-1) (by omega)
                  linarith
                obtain ⟨w2, hw2⟩ : ∃ w2 : ℕ → ℝ, ∀ k, w2 k = if k ∈ sb j then (if k < l then 0 else if k = l then p else w' k) else w' k := ⟨_, fun _ => rfl⟩
                obtain ⟨r2, hr2⟩ : ∃ r2 : ℕ → ℕ, ∀ k, r2 k = if k ∈ sb j then max (r k) l else r k := ⟨_, fun _ => rfl⟩
                have hrj : r j = j := h2'' j (by omega)
                have hK : ∀ B : ℕ → ℝ, ∑ k ∈ sb j, w' k * B (max k l) = ∑ k ∈ sb j, w2 k * B k := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer sb j hj hjd w' hjN hjm hsum hex l hl hjl hlsb hlN p hp hp0 hple w2 hw2 hrj
                  intro B
                  rw [← Finset.sum_filter_add_sum_filter_not (sb j) (fun k => k ≤ l) (fun k => w' k * B (max k l)),
                    ← Finset.sum_filter_add_sum_filter_not (sb j) (fun k => k ≤ l) (fun k => w2 k * B k)]
                  congr 1
                  · have e1 : ∑ k ∈ (sb j).filter (fun k => k ≤ l), w' k * B (max k l) = p * B l := by
                      rw [hp, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun k hk => ?_
                      rw [max_eq_right (Finset.mem_filter.1 hk).2]
                    rw [e1, Finset.sum_eq_single l]
                    · rw [hw2, if_pos hlsb, if_neg (lt_irrefl _), if_pos rfl]
                    · intro k hk hkl
                      rw [Finset.mem_filter] at hk
                      rw [hw2, if_pos hk.1, if_pos (by omega), zero_mul]
                    · intro h; exact (h (by rw [Finset.mem_filter]; exact ⟨hlsb, le_rfl⟩)).elim
                  · refine Finset.sum_congr rfl fun k hk => ?_
                    rw [Finset.mem_filter] at hk
                    rw [max_eq_left (by omega), hw2, if_pos hk.1, if_neg (by omega), if_neg (by omega)]
                have hsplit : ∀ F : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 S.N, F k = ∑ k ∈ Finset.Icc 1 S.N \ sb j, F k + ∑ k ∈ sb j, F k :=
                  fun F => (Finset.sum_sdiff (sbsub j)).symm
                have hout : ∀ k ∈ Finset.Icc 1 S.N \ sb j, w2 k = w' k := by
                  intro k hk
                  rw [hw2, if_neg (Finset.mem_sdiff.1 hk).2]
                have hrsb : ∀ k ∈ sb j, r k ∈ sb j := fun k hk => (h7 j hj (by omega) k (sbsub j hk)).1 hk
                refine ⟨r2, w2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro k hk hkN
                  by_cases hks : k ∈ sb j
                  · rw [hr2, if_pos hks]
                    have hrk : k ≤ r k ∧ r k ≤ S.N ∧ (l < r k → 0 < w' (r k)) := by
                      by_cases hkj : k = j
                      · rw [hkj, hrj]; exact ⟨le_rfl, hjN, fun h => by omega⟩
                      · have := h1 k (by omega) hkN
                        exact ⟨this.1, this.2.1, fun _ => this.2.2⟩
                    refine ⟨hrk.1.trans (le_max_left _ _), max_le hrk.2.1 hlN, ?_⟩
                    by_cases hrl : l < r k
                    · rw [max_eq_left hrl.le, hw2, if_pos (hrsb k hks), if_neg (by omega), if_neg (by omega)]
                      exact hrk.2.2 hrl
                    · rw [max_eq_right (by omega), hw2, if_pos hlsb, if_neg (lt_irrefl _), if_pos rfl]
                      exact hp0
                  · have hkj : k ≠ j := by rintro rfl; exact hks (sbself _ hjm)
                    have hk1 := h1 k (by omega) hkN
                    rw [hr2, if_neg hks]
                    refine ⟨hk1.1, hk1.2.1, ?_⟩
                    have : r k ∉ sb j := fun h => hks ((h7 j hj (by omega) k (Finset.mem_Icc.2 ⟨by omega, hkN⟩)).2 h)
                    rw [hw2, if_neg this]
                    exact hk1.2.2
                · intro k hk hkN
                  rw [hw2]
                  split_ifs with a b' c
                  · exact le_rfl
                  · exact hp0.le
                  · exact h2 k (by omega) hkN
                  · refine h2 k ?_ hkN
                    have : k ≠ j := by rintro rfl; exact a (sbself _ hjm)
                    omega
                · intro k hk
                  have : k ∉ sb j := fun h => by have := sbge j k h; omega
                  rw [hr2, if_neg this]
                  exact h2'' k (by omega)
                · intro k hk hjk
                  have hs := hsucc k hk
                  have hk2 := Finset.mem_Icc.1 hk
                  by_cases hss : S.succ k ∈ sb j
                  · rw [hr2, hr2, if_pos hss, if_pos (sbclos j k hk hss)]
                    by_cases hsj : S.succ k = j
                    · rw [hsj, hrj, max_eq_right hjl]; exact le_max_right _ _
                    · exact max_le_max (h3 k hk (by omega)) le_rfl
                  · have hks : k ∉ sb j := by
                      intro h
                      exact hss (sbpar j hj k h (by omega)).2
                    have hsj : S.succ k ≠ j := by intro h; rw [h] at hss; exact hss (sbself j hjm)
                    rw [hr2, hr2, if_neg hss, if_neg hks]
                    exact h3 k hk (by omega)
                · intro z hz
                  refine le_trans ?_ (h4 z hz)
                  rw [hsplit (fun k => w2 k * z k), hsplit (fun k => w' k * z k)]
                  have e1 : ∑ k ∈ Finset.Icc 1 S.N \ sb j, w2 k * z k = ∑ k ∈ Finset.Icc 1 S.N \ sb j, w' k * z k :=
                    Finset.sum_congr rfl fun k hk => by rw [hout k hk]
                  have e2 := hK (fun _ => 1)
                  simp only [mul_one] at e2
                  have e3 : 0 ≤ ∑ k ∈ sb j, (w' k - w2 k) * (z k - z j) := by
                    clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer sbsub sbge sbTF j hj hjd h2 hjN hjm hsum hex hl hjl hlsb hlN hp hp0 hple hw2 hrj z hz e1 e2
                    refine Finset.sum_nonneg fun k hk => ?_
                    by_cases hkj : k = j
                    · rw [hkj]; simp
                    · have hkge := sbge j k hk
                      have hkN := (Finset.mem_Icc.1 (sbsub j hk)).2
                      refine mul_nonneg ?_ (sub_nonneg.2 (sbTF z hz j hjm k hk))
                      rw [hw2, if_pos hk]
                      split_ifs with a b'
                      · rw [sub_zero]; exact h2 k (by omega) hkN
                      · rw [b']; linarith
                      · simp
                  have e4 : ∑ k ∈ sb j, (w' k - w2 k) * (z k - z j) = ∑ k ∈ sb j, w' k * z k - ∑ k ∈ sb j, w2 k * z k
                      - z j * (∑ k ∈ sb j, w' k - ∑ k ∈ sb j, w2 k) := by
                    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl fun k _ => by ring
                  rw [e4, e2, sub_self, mul_zero, sub_zero] at e3
                  linarith
                · intro B
                  have e := h5 (fun k => if k ∈ sb j then B (max k l) else B k)
                  have e1 : ∑ k ∈ Finset.Icc 1 S.N, w S.α k * B (r2 k) =
                      ∑ k ∈ Finset.Icc 1 S.N, w S.α k * (if r k ∈ sb j then B (max (r k) l) else B (r k)) := by
                    clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer sb j hj hjd h7 hjN hjm hsum hex hl hjl hlsb hlN hp hp0 hple hr2 hrj e
                    refine Finset.sum_congr rfl fun k hk => ?_
                    have := h7 j hj (by omega) k hk
                    rw [hr2]
                    by_cases hks : k ∈ sb j
                    · rw [if_pos hks, if_pos (this.1 hks)]
                    · rw [if_neg hks, if_neg (fun h => hks (this.2 h))]
                  rw [e1, e, hsplit (fun k => w' k * (if k ∈ sb j then B (max k l) else B k)), hsplit (fun k => w2 k * B k), ← hK B]
                  congr 1
                  · refine Finset.sum_congr rfl fun k hk => ?_
                    rw [hout k hk, if_neg (Finset.mem_sdiff.1 hk).2]
                  · exact Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
                · intro q hq hqj k hk
                  have hqm : q ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨hq, by omega⟩
                  by_cases hks : k ∈ sb j
                  · have hr2s : r2 k ∈ sb j := by
                      rw [hr2, if_pos hks]
                      rcases max_choice (r k) l with h | h
                      · rw [h]; exact hrsb k hks
                      · rw [h]; exact hlsb
                    constructor
                    · intro h; exact sbtrans _ _ _ hr2s (sbT j hjm q hqj.le hqm k hks h)
                    · intro h; exact sbtrans _ _ _ hks (sbT j hjm q hqj.le hqm _ hr2s h)
                  · rw [hr2, if_neg hks]
                    exact h7 q hq (by omega) k hk
            obtain ⟨r, w', h1, h2, h2'', h3, h4, h5, h7⟩ := main S.N 1 le_rfl (by omega)
            refine ⟨r, w', ?_, ?_, ?_, h4, h5⟩
            · intro k hk
              have hk' := Finset.mem_Icc.1 hk
              have := h1 k hk'.1 hk'.2
              exact ⟨this.1, Finset.mem_Icc.2 ⟨by omega, this.2.1⟩, this.2.2⟩
            · intro k hk
              exact h2 k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
            · intro k hk
              exact h3 k hk (hsucc k hk).1
          obtain ⟨νs, hνs⟩ : ∃ νs : ℕ → Measure ℝ, ∀ n, νs n = μ.map (fun ω => ∑ j ∈ Finset.range n, ω j) := ⟨_, fun _ => rfl⟩
          have hνs_prob : ∀ n, IsProbabilityMeasure (νs n) := by
            intro n
            rw [hνs]
            exact Measure.isProbabilityMeasure_map (by fun_prop)
          have hνs_int : ∀ n, Integrable (fun x : ℝ => x) (νs n) := by
            intro n
            rw [hνs, integrable_map_measure (by fun_prop) (by fun_prop)]
            exact integrable_finsetSum _ fun j _ => hcoord_int j
          have hνs_nn : ∀ n, ∀ᵐ x ∂(νs n), 0 ≤ x := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs hνs_prob
            intro n
            have hfm : AEMeasurable (fun ω : ℕ → ℝ => ∑ j ∈ Finset.range n, ω j) μ := by fun_prop
            rw [hνs]
            refine (ae_map_iff (p := fun x : ℝ => 0 ≤ x) hfm measurableSet_Ici).2 ?_
            filter_upwards [hdemnn] with ω h
            exact Finset.sum_nonneg fun j _ => h j
          have hDPstep : ∀ (ν' : Measure ℝ), IsProbabilityMeasure ν' → Integrable (fun x : ℝ => x) ν' → (∀ᵐ x ∂ν', 0 ≤ x) →
              ∀ (G : ℝ → ℝ) (a v : ℝ), 0 ≤ v → v < a →
              (ConvexOn ℝ Set.univ G ∧ Antitone G ∧ (∀ x, a * max (-x) 0 ≤ G x) ∧ ∃ c, 0 ≤ c ∧ ∀ x, G x ≤ c * (1 + |x|)) →
              ∃ (f G' : ℝ → ℝ) (s : ℝ), (∀ y, f y = v * y + ∫ ζ, G (y - ζ) ∂ν') ∧ (∀ x y, y ≤ x → G' x ≤ f y) ∧
                (∀ x, G' x = f (if 0 < v then min x s else x)) ∧ (0 < v → ∀ y, f s ≤ f y) ∧
                (ConvexOn ℝ Set.univ G' ∧ Antitone G' ∧ (∀ x, (a - v) * max (-x) 0 ≤ G' x) ∧ ∃ c, 0 ≤ c ∧ ∀ x, G' x ≤ c * (1 + |x|)) := by
            clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob
            intro ν' hp hint hnn G a v hv hva ⟨hGc, hGa, hGl, c, hc0, hGu⟩
            have hG0 : ∀ x, 0 ≤ G x := fun x => (mul_nonneg (by linarith) (le_max_right _ _)).trans (hGl x)
            have hGm : Measurable G := hGa.measurable
            have habs : Integrable (fun x : ℝ => |x|) ν' := hint.abs
            have hdomi : ∀ y, Integrable (fun ζ : ℝ => c * (1 + |y| + |ζ|)) ν' := fun y =>
              ((integrable_const _).add habs).const_mul c
            have hbd : ∀ y ζ, G (y - ζ) ≤ c * (1 + |y| + |ζ|) := by
              intro y ζ
              refine (hGu _).trans ?_
              have : |y - ζ| ≤ |y| + |ζ| := abs_sub _ _
              exact mul_le_mul_of_nonneg_left (by linarith) hc0
            have hKi : ∀ y, Integrable (fun ζ => G (y - ζ)) ν' := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hp hint hnn hv hva hGc hGa hc0 hG0 hGm habs hdomi hbd
              intro y
              refine (hdomi y).mono' (hGm.comp (by fun_prop)).aestronglyMeasurable ?_
              refine Filter.Eventually.of_forall fun ζ => ?_
              rw [Real.norm_of_nonneg (hG0 _)]
              exact hbd y ζ
            obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, ∀ y, K y = ∫ ζ, G (y - ζ) ∂ν' := ⟨_, fun _ => rfl⟩
            obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ y, f y = v * y + K y := ⟨_, fun _ => rfl⟩
            have hKanti : Antitone K := by
              intro x y hxy
              rw [hK, hK]
              exact integral_mono (hKi y) (hKi x) fun ζ => hGa (by linarith)
            have hKconv : ∀ x y α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 → K (α * x + β * y) ≤ α * K x + β * K y := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hp hint hnn hv hva hGc hGa hc0 hGm habs hKi hK hKanti
              intro x y α β hα hβ hαβ
              rw [hK, hK, hK, ← integral_const_mul, ← integral_const_mul, ← integral_add ((hKi x).const_mul α) ((hKi y).const_mul β)]
              refine integral_mono (hKi _) (((hKi x).const_mul α).add ((hKi y).const_mul β)) fun ζ => ?_
              have := hGc.2 (Set.mem_univ (x - ζ)) (Set.mem_univ (y - ζ)) hα hβ hαβ
              simp only [smul_eq_mul] at this
              have e : α * x + β * y - ζ = α * (x - ζ) + β * (y - ζ) := by
                have : ζ = (α + β) * ζ := by rw [hαβ, one_mul]
                linear_combination (-1) * this
              simp only
              rw [e]; exact this
            have hKl : ∀ y, G y ≤ K y := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob ν' hp hint hnn G hv hva hGc hGa hc0 hGm habs hKi hK hKanti
              intro y
              rw [hK]
              have h1 : ∫ _ζ, G y ∂ν' = G y := by simp
              rw [← h1]
              refine integral_mono_ae (integrable_const _) (hKi y) ?_
              filter_upwards [hnn] with ζ hζ
              exact hGa (by linarith)
            obtain ⟨c', hc', hKu⟩ : ∃ c', 0 ≤ c' ∧ ∀ y, K y ≤ c' * (1 + |y|) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob ν' hp hint hnn hv hva hGc hGa c hc0 hGm habs hdomi hbd hKi hK hKanti
              have hE : 0 ≤ ∫ x, |x| ∂ν' := integral_nonneg fun x => abs_nonneg x
              refine ⟨c * (1 + ∫ x, |x| ∂ν'), by positivity, fun y => ?_⟩
              rw [hK]
              refine (integral_mono (hKi y) (hdomi y) (hbd y)).trans ?_
              rw [integral_const_mul, integral_add (integrable_const _) habs]
              simp only [integral_const, probReal_univ, one_smul]
              have := abs_nonneg y
              nlinarith [mul_nonneg hc0 (mul_nonneg hE this)]
            have hfconv : ∀ x y α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 → f (α * x + β * y) ≤ α * f x + β * f y := by
              intro x y α β hα hβ hαβ
              rw [hf, hf, hf]
              have := hKconv x y α β hα hβ hαβ
              linarith
            have hfc : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => by
              simpa only [smul_eq_mul] using hfconv x y α β hα hβ hαβ⟩
            have hfl : ∀ y, v * y + a * max (-y) 0 ≤ f y := by
              intro y
              rw [hf]
              linarith [hGl y, hKl y]
            obtain ⟨s, hs⟩ : ∃ s : ℝ, 0 < v → ∀ y, f s ≤ f y := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hp hint hnn a v hv hva hGc hGa hc0 hGm habs f hKanti hc' hfc hfl
              by_cases hv0 : 0 < v
              · have hcont : Continuous f := by
                  rw [← continuousOn_univ]
                  exact hfc.continuousOn isOpen_univ
                have ht : Filter.Tendsto f (Filter.cocompact ℝ) Filter.atTop := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hp hint hnn a v hv hva hGc hGa hc0 hGm habs f hKanti hc' hfc hfl hv0 hcont
                  have hmin : 0 < min v (a - v) := lt_min hv0 (by linarith)
                  refine Filter.tendsto_atTop_mono (f := fun y : ℝ => min v (a - v) * ‖y‖) (fun y => ?_)
                    (Filter.Tendsto.const_mul_atTop hmin (tendsto_norm_cocompact_atTop))
                  refine le_trans ?_ (hfl y)
                  rw [Real.norm_eq_abs]
                  rcases le_total 0 y with hy | hy
                  · rw [abs_of_nonneg hy, max_eq_right (by linarith)]
                    have := min_le_left v (a - v)
                    nlinarith
                  · rw [abs_of_nonpos hy, max_eq_left (by linarith)]
                    have := min_le_right v (a - v)
                    nlinarith
                obtain ⟨s, hs⟩ := hcont.exists_forall_le ht
                exact ⟨s, fun _ => hs⟩
              · exact ⟨0, fun h => absurd h hv0⟩
            obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, ∀ x, q x = if 0 < v then min x s else x := ⟨_, fun _ => rfl⟩
            have hqle : ∀ x, q x ≤ x := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hp hint hnn hv hva hGc hGa hc0 hGm habs hKanti hc' hfc hq
              intro x
              rw [hq]
              split_ifs
              · exact min_le_left _ _
              · exact le_rfl
            have hmin : ∀ x y, y ≤ x → f (q x) ≤ f y := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hp hint hnn v hv hva hGc hGa hc0 hGm habs hf hKanti hc' hfc s hs hq
              intro x y hyx
              rw [hq]
              by_cases hv0 : 0 < v
              · rw [if_pos hv0]
                rcases le_total x s with hxs | hxs
                · rw [min_eq_left hxs]
                  have := hfc.le_max_of_mem_Icc (Set.mem_univ y) (Set.mem_univ s) (Set.mem_Icc.2 ⟨hyx, hxs⟩)
                  rwa [max_eq_left (hs hv0 y)] at this
                · rw [min_eq_right hxs]
                  exact hs hv0 y
              · rw [if_neg hv0, hf, hf]
                have : v = 0 := le_antisymm (not_lt.1 hv0) hv
                rw [this]
                have := hKanti hyx
                linarith
            refine ⟨f, fun x => f (q x), s, fun y => by rw [hf, hK], hmin, fun x => by simp only [hq], hs, ?_, ?_, ?_, ?_⟩
            · refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
              simp only [smul_eq_mul]
              refine (hmin _ (α * q x + β * q y) ?_).trans (hfconv _ _ _ _ hα hβ hαβ)
              exact add_le_add (mul_le_mul_of_nonneg_left (hqle x) hα) (mul_le_mul_of_nonneg_left (hqle y) hβ)
            · intro x y hxy
              exact hmin _ _ ((hqle x).trans hxy)
            · intro x
              refine le_trans ?_ (hfl (q x))
              have h1 := hqle x
              rcases le_total 0 (q x) with h2 | h2
              · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
                nlinarith
              · rw [max_eq_left (show 0 ≤ - q x by linarith)]
                have h3 : max (-x) 0 ≤ - q x := max_le (by linarith) (by linarith)
                have : (a - v) * max (-x) 0 ≤ (a - v) * (- q x) := mul_le_mul_of_nonneg_left h3 (by linarith)
                linarith
            · refine ⟨c', hc', fun x => ?_⟩
              refine (hmin x (min x 0) (min_le_left _ _)).trans ?_
              rw [hf]
              have h1 : v * min x 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv (min_le_right _ _)
              have h2 : |min x 0| ≤ |x| := by
                rcases le_total x 0 with h | h
                · rw [min_eq_left h]
                · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
              have h3 := hKu (min x 0)
              have : c' * (1 + |min x 0|) ≤ c' * (1 + |x|) := mul_le_mul_of_nonneg_left (by linarith) hc'
              linarith
          have hDP : ∀ (w' : ℕ → ℝ) (_ : ∀ k ∈ Finset.Icc 1 S.N, 0 ≤ w' k)
              (_ : ∑ k ∈ Finset.Icc 1 S.N, w' k < S.p + S.H1) (n : ℕ → ℕ),
              ∃ (f G : ℕ → ℝ → ℝ) (s : ℕ → ℝ), (∀ x, G 0 x = (S.p + S.H1) * bl x) ∧
                (∀ j < S.N, (∀ y, f (j+1) y = w' (j+1) * y + ∫ ζ, G j (y - ζ) ∂νs (n (j+1))) ∧
                  (∀ x y, y ≤ x → G (j+1) x ≤ f (j+1) y) ∧
                  (∀ x, G (j+1) x = f (j+1) (if 0 < w' (j+1) then min x (s (j+1)) else x)) ∧
                  (0 < w' (j+1) → ∀ y, f (j+1) (s (j+1)) ≤ f (j+1) y)) ∧
                (∀ j ≤ S.N, Antitone (G j) ∧ (∀ x, 0 ≤ G j x) ∧ ∃ c, 0 ≤ c ∧ ∀ x, G j x ≤ c * (1 + |x|)) := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn bl Λ hΛ hlead_nn hbl_anti hbl_nonneg hΛ0 hbl_lower hbl_upper hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr νs hνs_prob hνs_int hνs_nn hDPstep
            intro w' hw0 hwsum n
            obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ j, a j = S.p + S.H1 - ∑ k ∈ Finset.Icc 1 j, w' k := ⟨_, fun _ => rfl⟩
            have hapos : ∀ j ≤ S.N, 0 < a j := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob w' hw0 hwsum ha
              intro j hj
              rw [ha]
              have : ∑ k ∈ Finset.Icc 1 j, w' k ≤ ∑ k ∈ Finset.Icc 1 S.N, w' k :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hj) fun k hk _ => hw0 k hk
              linarith
            have hasucc : ∀ j, a (j+1) = a j - w' (j+1) := by
              intro j
              rw [ha, ha, Finset.sum_Icc_succ_top (by omega)]
              ring
            have hst : ∀ (j : ℕ) (G : ℝ → ℝ), ∃ (f G' : ℝ → ℝ) (s : ℝ), j < S.N →
                (ConvexOn ℝ Set.univ G ∧ Antitone G ∧ (∀ x, a j * max (-x) 0 ≤ G x) ∧ ∃ c, 0 ≤ c ∧ ∀ x, G x ≤ c * (1 + |x|)) →
                (∀ y, f y = w' (j+1) * y + ∫ ζ, G (y - ζ) ∂νs (n (j+1))) ∧ (∀ x y, y ≤ x → G' x ≤ f y) ∧
                (∀ x, G' x = f (if 0 < w' (j+1) then min x s else x)) ∧ (0 < w' (j+1) → ∀ y, f s ≤ f y) ∧
                (ConvexOn ℝ Set.univ G' ∧ Antitone G' ∧ (∀ x, a (j+1) * max (-x) 0 ≤ G' x) ∧ ∃ c, 0 ≤ c ∧ ∀ x, G' x ≤ c * (1 + |x|)) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr νs hνs_prob hνs_int hνs_nn hDPstep w' hw0 hwsum n a hapos hasucc
              intro j G
              by_cases hj : j < S.N ∧ (ConvexOn ℝ Set.univ G ∧ Antitone G ∧ (∀ x, a j * max (-x) 0 ≤ G x) ∧ ∃ c, 0 ≤ c ∧ ∀ x, G x ≤ c * (1 + |x|))
              · have h1 := hapos (j+1) (by omega)
                rw [hasucc] at h1
                obtain ⟨f, G', s, h⟩ := hDPstep (νs (n (j+1))) (hνs_prob _) (hνs_int _) (hνs_nn _) G (a j) (w' (j+1))
                  (hw0 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (by linarith) hj.2
                refine ⟨f, G', s, fun _ _ => ?_⟩
                rw [hasucc]
                exact h
              · exact ⟨0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
            choose Φ Γ σ hst using hst
            obtain ⟨G, hG0, hGs⟩ : ∃ G : ℕ → ℝ → ℝ, G 0 = (fun x => (S.p + S.H1) * bl x) ∧ ∀ j, G (j+1) = Γ j (G j) :=
              ⟨fun j => Nat.rec (fun x => (S.p + S.H1) * bl x) (fun j g => Γ j g) j, rfl, fun _ => rfl⟩
            have hInv : ∀ j, j ≤ S.N → (ConvexOn ℝ Set.univ (G j) ∧ Antitone (G j) ∧ (∀ x, a j * max (-x) 0 ≤ G j x) ∧ ∃ c, 0 ≤ c ∧ ∀ x, G j x ≤ c * (1 + |x|)) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn bl Λ hΛ hlead_nn hbl_anti hbl_nonneg hΛ0 hbl_lower hbl_upper hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hwsum ha hst G hG0 hGs
              intro j
              induction j with
              | zero =>
                intro _
                rw [hG0]
                refine ⟨hbl_convex.smul hpH.le, ?_, ?_, ?_⟩
                · intro x y hxy
                  exact mul_le_mul_of_nonneg_left (hbl_anti hxy) hpH.le
                · intro x
                  rw [ha]
                  simp only [show Finset.Icc 1 0 = (∅ : Finset ℕ) from rfl, Finset.sum_empty, sub_zero]
                  exact mul_le_mul_of_nonneg_left (max_le (hbl_lower x) (hbl_nonneg x)) hpH.le
                · refine ⟨(S.p + S.H1) * (1 + Λ), by positivity, fun x => ?_⟩
                  have h1 := hbl_upper x
                  have h2 := abs_nonneg x
                  have : bl x ≤ (1 + Λ) * (1 + |x|) := by nlinarith [mul_nonneg hΛ0 h2]
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left this hpH.le
              | succ j ih =>
                intro hj
                have := (hst j (G j) (by omega) (ih (by omega))).2.2.2.2
                rw [hGs]
                exact this
            refine ⟨fun j => Φ (j-1) (G (j-1)), G, fun j => σ (j-1) (G (j-1)), fun x => by rw [hG0], ?_, ?_⟩
            · intro j hj
              have h := hst j (G j) hj (hInv j hj.le)
              simp only [Nat.add_sub_cancel]
              rw [hGs]
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
            · intro j hj
              have h := hInv j hj
              exact ⟨h.2.1, fun x => (mul_nonneg (hapos j hj).le (le_max_right _ _)).trans (h.2.2.1 x), h.2.2.2⟩
          have hindep : ∀ (X : (ℕ → ℝ) → ℝ) (a n : ℕ) (F : ℝ → ℝ), Measurable X →
              (∀ ω ω' : ℕ → ℝ, (∀ j < a, ω j = ω' j) → X ω = X ω') → Integrable X μ →
              Antitone F → (∃ c, 0 ≤ c ∧ ∀ x, |F x| ≤ c * (1 + |x|)) →
              Integrable (fun ω => F (X ω - ∑ j ∈ Finset.Ico a (a+n), ω j)) μ ∧
              Integrable (fun ω => ∫ ζ, F (X ω - ζ) ∂νs n) μ ∧
              ∫ ω, F (X ω - ∑ j ∈ Finset.Ico a (a+n), ω j) ∂μ = ∫ ω, (∫ ζ, F (X ω - ζ) ∂νs n) ∂μ := by
            clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hcoord_int hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr νs hνs hνs_prob
            intro X a n F hXm hXloc hXint hFa ⟨c, hc0, hFb⟩
            have hFm : Measurable F := hFa.measurable
            obtain ⟨Y, hY⟩ : ∃ Y : (ℕ → ℝ) → ℝ, Y = fun ω => ∑ j ∈ Finset.Ico a (a+n), ω j := ⟨_, rfl⟩
            have hYm : Measurable Y := by rw [hY]; fun_prop
            have hYint : Integrable Y μ := by
              rw [hY]; exact integrable_finsetSum _ fun j _ => hcoord_int j
            have hI : ProbabilityTheory.iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) => ω n) μ := by
              rw [hμ]
              exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => S.ν) (X := fun _ x => x) (by fun_prop)
            have hXY : ProbabilityTheory.IndepFun X Y μ := by
              clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob X a n hXm hXloc hXint hFa hc0 hFm Y hY hYm hYint hI
              have h1 := hI.indepFun_finset (Finset.range a) (Finset.Ico a (a+n)) (by
                rw [Finset.disjoint_left]; intro j h1 h2
                have := Finset.mem_range.1 h1; have := Finset.mem_Ico.1 h2; omega) (fun j => measurable_pi_apply j)
              obtain ⟨e, he⟩ : ∃ e : (↥(Finset.range a) → ℝ) → ℕ → ℝ, ∀ g j, e g j = if h : j ∈ Finset.range a then g ⟨j, h⟩ else 0 :=
                ⟨_, fun _ _ => rfl⟩
              have hem : Measurable e := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob a hXm hXint hFa hc0 hFm hY hYm hYint hI h1 he
                refine measurable_pi_iff.2 fun j => ?_
                simp only [he]
                by_cases h : j ∈ Finset.range a
                · simp only [dif_pos h]; fun_prop
                · simp only [dif_neg h]; fun_prop
              have h2 := h1.comp (φ := fun g : ↥(Finset.range a) → ℝ => X (e g)) (ψ := fun g : ↥(Finset.Ico a (a+n)) → ℝ => ∑ j, g j) (hXm.comp hem) (by fun_prop)
              have e1 : ((fun g => X (e g)) ∘ fun (ω : ℕ → ℝ) (i : ↥(Finset.range a)) => ω i) = X := by
                funext ω
                refine hXloc _ _ fun j hj => ?_
                rw [he, dif_pos (Finset.mem_range.2 hj)]
              have e2 : ((fun g : ↥(Finset.Ico a (a+n)) → ℝ => ∑ j, g j) ∘ fun (ω : ℕ → ℝ) (i : ↥(Finset.Ico a (a+n))) => ω i) = Y := by
                funext ω
                rw [hY]
                exact Finset.sum_coe_sort (Finset.Ico a (a+n)) (fun j => ω j)
              rw [e1, e2] at h2
              exact h2
            have hYlaw : μ.map Y = νs n := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs hνs_prob X a hXm hXint hFa hc0 hFm hY hYm hYint hI hXY
              have hI' : ProbabilityTheory.iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) => ω (a + j)) μ :=
                hI.precomp (g := fun j => a + j) (fun x y h => by simpa using h)
              have hshift : μ.map (fun ω (j : ℕ) => ω (a + j)) = μ := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob X a hXm hXint hFa hc0 hFm hY hYm hYint hI hXY hI'
                have h3 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (j : ℕ) (ω : ℕ → ℝ) => ω (a + j)) (fun j => by fun_prop)).1 hI'
                rw [h3]
                have h4 : ∀ j, μ.map (fun ω : ℕ → ℝ => ω (a + j)) = S.ν := by
                  intro j
                  rw [hμ]
                  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) (a + j)).map_eq
                simp only [h4]
                exact hμ.symm
              rw [hνs]
              conv_rhs => rw [← hshift]
              rw [Measure.map_map (by fun_prop) (by fun_prop)]
              congr 1
              rw [hY]
              funext ω
              simp only [Function.comp]
              rw [Finset.sum_Ico_eq_sum_range]
              simp
            have hprod : μ.map (fun ω => (X ω, Y ω)) = (μ.map X).prod (νs n) := by
              rw [← hYlaw]
              exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hXY
            have hFi : Integrable (fun ω => F (X ω - Y ω)) μ := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob X hXm hXint hFa c hc0 hFb hFm Y hY hYm hYint hI hXY hYlaw hprod
              refine (((integrable_const (1:ℝ)).add (hXint.abs.add hYint.abs)).const_mul c).mono' (hFm.comp (hXm.sub hYm)).aestronglyMeasurable ?_
              refine Filter.Eventually.of_forall fun ω => ?_
              rw [Real.norm_eq_abs]
              refine (hFb _).trans (mul_le_mul_of_nonneg_left ?_ hc0)
              have : |X ω - Y ω| ≤ |X ω| + |Y ω| := abs_sub _ _
              simp only [Pi.add_apply]
              linarith
            have hFpm : Measurable (fun p : ℝ × ℝ => F (p.1 - p.2)) := hFm.comp (by fun_prop)
            have hFp : Integrable (fun p : ℝ × ℝ => F (p.1 - p.2)) ((μ.map X).prod (νs n)) := by
              rw [← hprod, integrable_map_measure hFpm.aestronglyMeasurable (hXm.prodMk hYm).aemeasurable]
              exact hFi
            have hXp : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hXm.aemeasurable
            have hL := hFp.integral_prod_left
            have hcore : ∫ ω, F (X ω - Y ω) ∂μ = ∫ ω, (∫ ζ, F (X ω - ζ) ∂νs n) ∂μ := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr νs hνs_prob X n F hXm hXint hFa hc0 hFm Y hY hYm hYint hI hXY hYlaw hprod hFi hFpm hFp hXp hL
              calc ∫ ω, F (X ω - Y ω) ∂μ = ∫ p : ℝ × ℝ, F (p.1 - p.2) ∂(μ.map (fun ω => (X ω, Y ω))) := by
                    rw [integral_map (hXm.prodMk hYm).aemeasurable hFpm.aestronglyMeasurable]
                _ = ∫ x, ∫ ζ, F (x - ζ) ∂νs n ∂(μ.map X) := by
                    rw [hprod, integral_prod _ hFp]
                _ = _ := by
                    rw [integral_map hXm.aemeasurable hL.aestronglyMeasurable]
            have hL2 : Integrable (fun ω => ∫ ζ, F (X ω - ζ) ∂νs n) μ :=
              (integrable_map_measure hL.aestronglyMeasurable hXm.aemeasurable).1 hL
            rw [hY] at hFi hcore
            exact ⟨hFi, hL2, hcore⟩
          have hstatic : S.α = 1 → ∃ (π : Policy) (g : ℝ), S.Feasible x0 π ∧ 0 ≤ g ∧
              (∀ τ, ∫⁻ ω, ENNReal.ofReal (b 1 (Z π ω τ)) ∂μ ≠ ⊤) ∧
              Filter.Tendsto (fun τ : ℕ => ∫⁻ ω, ENNReal.ofReal (b 1 (Z π ω τ)) ∂μ) Filter.atTop (nhds (ENNReal.ofReal g)) ∧
              ∀ σ, S.Feasible x0 σ → ∀ τ : ℕ, m S.N < τ → ENNReal.ofReal g ≤ ∫⁻ ω, ENNReal.ofReal (b 1 (Z σ ω τ)) ∂μ := by
            clear * - S x0 i hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hx0mono hx0pred hGA2 hall1 hpH hpredne D hD O hO hOpos hfeasO hlead_int hlead_prob μ hμ hμprob hdemnn hcoord_int hcoord_mean bl Λ hΛ hlead_nn hbl_anti hbl_nonneg hΛ0 hbl_upper hbl_lip hbl_cont hbl_convex m hm hsucc1 hM1 hm1 hmrec hmmono w hw TF hTF Z hZ b hb hZTF hZmeas hCoer hcoer hbcoer hr νs hνs_prob hDP hindep
            intro hαone
            obtain ⟨r, w', hr1, hw'0, hr3, hr4, hr5⟩ := hr
            obtain ⟨ε, hcε⟩ := hcoer
            rw [hαone] at hr4 hr5 hcε
            have hε0 : 0 < ε := by rw [hCoer] at hcε; exact hcε.1
            have hw'sum : ∑ k ∈ Finset.Icc 1 S.N, w' k < S.p + S.H1 := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hw hνs_prob hαone hr5 hcε hε0
              have h1 := hr5 (fun _ => 1)
              simp only [mul_one] at h1
              rw [← h1]
              refine lt_of_eq_of_lt ?_ hGA2
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hw, weightedHolding, hαone]
            obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, ∀ j, n j = m j - m (j - 1) := ⟨_, fun _ => rfl⟩
            obtain ⟨f, G, s, hG0, hfG, hGp⟩ := hDP w' hw'0 hw'sum n
            have hm0 : m 0 = 0 := by rw [hm]; simp [Model.M]
            have hmm : ∀ j, j + 1 ≤ S.N → m j ≤ m (j+1) := by
              intro j hj
              by_cases h0 : j = 0
              · subst h0; rw [hm0]; omega
              · exact hmmono j (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (j+1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (by omega)
            have hmN : ∀ j, j ≤ S.N → m j ≤ m S.N := by
              intro j hj
              by_cases h0 : j = 0
              · subst h0; rw [hm0]; omega
              · exact hmmono j (Finset.mem_Icc.2 ⟨by omega, by omega⟩) S.N (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) hj
            -- top survivor
            have h1mem : 1 ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨le_rfl, hN1⟩
            obtain ⟨K, hK⟩ : ∃ K, K = ((Finset.Icc 1 S.N).filter (fun k => 0 < w' k)).sup id := ⟨_, rfl⟩
            have hsne : ((Finset.Icc 1 S.N).filter (fun k => 0 < w' k)).Nonempty :=
              ⟨r 1, Finset.mem_filter.2 ⟨(hr1 1 h1mem).2.1, (hr1 1 h1mem).2.2⟩⟩
            have hKmem : K ∈ Finset.Icc 1 S.N ∧ 0 < w' K := by
              obtain ⟨x, hx, hx2⟩ := Finset.exists_mem_eq_sup _ hsne id
              rw [hK, hx2]
              exact Finset.mem_filter.1 hx
            have hKmax : ∀ k ∈ Finset.Icc 1 S.N, 0 < w' k → k ≤ K := by
              intro k hk hk2
              rw [hK]
              exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hk, hk2⟩)
            have hK1 := (Finset.mem_Icc.1 hKmem.1).1
            have hKN := (Finset.mem_Icc.1 hKmem.1).2
            have hsumK : ∀ B : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 S.N, w' k * B k = ∑ k ∈ Finset.Icc 1 K, w' k * B k := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone w' hw'0 hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hKmax hK1 hKN
              intro B
              symm
              refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hKN) fun k hk hk2 => ?_
              have : w' k = 0 := by
                by_contra hne
                have h1 := hKmax k hk (lt_of_le_of_ne (hw'0 k hk) (Ne.symm hne))
                exact hk2 (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, h1⟩)
              rw [this, zero_mul]
            -- demand sums
            have hDr : ∀ ω t, D ω t = ∑ j ∈ Finset.range (t - 1), ω j := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hD hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN
              intro ω t
              rw [hD, Finset.sum_Ico_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              omega
            have hDm : ∀ t, Measurable (fun ω => D ω t) := by
              intro t
              simp only [hDr]
              fun_prop
            have hDi : ∀ t, Integrable (fun ω => D ω t) μ := by
              intro t
              simp only [hDr]
              exact integrable_finsetSum _ fun j _ => hcoord_int j
            obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ∫ x, x ∂S.ν := ⟨_, rfl⟩
            have hDmean : ∀ t, ∫ ω, D ω t ∂μ = ((t - 1 : ℕ) : ℝ) * lam := by
              intro t
              simp only [hDr]
              rw [integral_finsetSum _ fun j _ => hcoord_int j]
              simp [hcoord_mean, hlam]
            have hDdep : ∀ t a, t ≤ a + 1 → ∀ ω ω' : ℕ → ℝ, (∀ j < a, ω j = ω' j) → D ω t = D ω' t := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hDr hlam
              intro t a ht ω ω' h
              rw [hDr, hDr]
              refine Finset.sum_congr rfl fun j hj => h j ?_
              have := Finset.mem_range.1 hj
              omega
            -- generic chain
            have hchain : ∀ (τ : ℕ) (B : ℕ → (ℕ → ℝ) → ℝ), m S.N < τ →
                (∀ j ∈ Finset.Icc 1 K, Measurable (B j)) →
                (∀ j ∈ Finset.Icc 1 K, Integrable (B j) μ) →
                (∀ j ∈ Finset.Icc 1 K, ∀ ω ω' : ℕ → ℝ, (∀ q < τ - m j - 1, ω q = ω' q) → B j ω = B j ω') →
                (∀ j, 1 ≤ j → j + 1 ≤ K → ∀ ω, B j ω ≤ B (j+1) ω) →
                ∀ j, 1 ≤ j → j ≤ K →
                  Integrable (fun ω => f j (B j ω - D ω (τ - m j))) μ ∧
                  Integrable (fun ω => G 0 (B 1 ω - D ω τ)) μ ∧
                  ∫ ω, f j (B j ω - D ω (τ - m j)) ∂μ ≤ (∑ i ∈ Finset.Icc 1 j, w' i * ∫ ω, (B i ω - D ω (τ - m i)) ∂μ) + ∫ ω, G 0 (B 1 ω - D ω τ) ∂μ ∧
                  ((∀ i, 1 ≤ i → i + 1 ≤ K → ∀ ω, f i (B i ω - D ω (τ - m i)) = G i (B (i+1) ω - D ω (τ - m i))) →
                  ∫ ω, f j (B j ω - D ω (τ - m j)) ∂μ = (∑ i ∈ Finset.Icc 1 j, w' i * ∫ ω, (B i ω - D ω (τ - m i)) ∂μ) + ∫ ω, G 0 (B 1 ω - D ω τ) ∂μ) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 νs hνs_prob hindep hαone w' hcε hε0 hw'sum n hn f G hfG hGp hm0 hmm hmN h1mem K hK hsne hKmem hK1 hKN hDr hDm hDi hlam hDdep
              intro τ B hτ hBm hBi hBd hBmono
              -- one stage
              have hstage : ∀ j, j + 1 ≤ K →
                  Integrable (fun ω => f (j+1) (B (j+1) ω - D ω (τ - m (j+1)))) μ ∧
                  Integrable (fun ω => G j (B (j+1) ω - D ω (τ - m j))) μ ∧
                  ∫ ω, f (j+1) (B (j+1) ω - D ω (τ - m (j+1))) ∂μ =
                    w' (j+1) * ∫ ω, (B (j+1) ω - D ω (τ - m (j+1))) ∂μ + ∫ ω, G j (B (j+1) ω - D ω (τ - m j)) ∂μ := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 νs hνs_prob hindep hαone w' hcε hε0 hw'sum n hn f G hfG hGp hm0 hmm hmN h1mem K hK hsne hKmem hK1 hKN hDr hDm hDi hlam hDdep τ B hτ hBm hBi hBd
                intro j hj
                have hjm : j + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, hj⟩
                have hX1 : Measurable (fun ω => B (j+1) ω - D ω (τ - m (j+1))) := (hBm _ hjm).sub (hDm _)
                have hX2 : Integrable (fun ω => B (j+1) ω - D ω (τ - m (j+1))) μ := (hBi _ hjm).sub (hDi _)
                have hGj := hGp j (by omega)
                obtain ⟨hGa, hGn, c, hc0, hc⟩ := hGj
                have h := hindep (fun ω => B (j+1) ω - D ω (τ - m (j+1))) (τ - m (j+1) - 1) (n (j+1)) (G j) hX1
                  (by
                    intro ω ω' hωω
                    show B (j+1) ω - D ω (τ - m (j+1)) = B (j+1) ω' - D ω' (τ - m (j+1))
                    rw [hBd _ hjm ω ω' hωω, hDdep (τ - m (j+1)) (τ - m (j+1) - 1) (by omega) ω ω' hωω])
                  hX2 hGa ⟨c, hc0, fun x => by rw [abs_of_nonneg (hGn x)]; exact hc x⟩
                have hmj1 := hmm j (by omega)
                have hmjN := hmN (j+1) (by omega)
                have e1 : ∀ ω, B (j+1) ω - D ω (τ - m (j+1)) - ∑ q ∈ Finset.Ico (τ - m (j+1) - 1) (τ - m (j+1) - 1 + n (j+1)), ω q
                    = B (j+1) ω - D ω (τ - m j) := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum n hn hm0 h1mem hK hsne hKmem hK1 hKN hDr hlam τ hτ j hj hjm hX1 hX2 hGa hc0 h hmj1 hmjN
                  intro ω
                  have hn1 : n (j+1) = m (j+1) - m j := by rw [hn]; simp
                  have e2 : τ - m (j+1) - 1 + n (j+1) = τ - m j - 1 := by omega
                  have e3 := Finset.sum_range_add_sum_Ico (fun q => ω q) (show τ - m (j+1) - 1 ≤ τ - m j - 1 by omega)
                  rw [e2, hDr, hDr, ← e3]
                  ring
                simp only [e1] at h
                obtain ⟨h1, h2, h3⟩ := h
                have e4 : ∀ ω, f (j+1) (B (j+1) ω - D ω (τ - m (j+1))) = w' (j+1) * (B (j+1) ω - D ω (τ - m (j+1))) +
                    ∫ ζ, G j (B (j+1) ω - D ω (τ - m (j+1)) - ζ) ∂νs (n (j+1)) := fun ω => (hfG j (by omega)).1 _
                simp only [e4]
                refine ⟨(hX2.const_mul _).add h2, h1, ?_⟩
                rw [integral_add (hX2.const_mul _) h2, integral_const_mul, h3]
              intro j hj1
              induction j, hj1 using Nat.le_induction with
              | base =>
                intro hjK
                obtain ⟨h1, h2, h3⟩ := hstage 0 hjK
                simp only [zero_add] at h1 h2 h3
                rw [hm0, Nat.sub_zero] at h2 h3
                refine ⟨h1, h2, ?_, fun _ => ?_⟩
                · rw [h3]; simp
                · rw [h3]; simp
              | succ j hj1 ih =>
                intro hjK
                obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
                obtain ⟨h1, h2, h3⟩ := hstage j hjK
                refine ⟨h1, i2, ?_, fun heq => ?_⟩
                · rw [h3, Finset.sum_Icc_succ_top (by omega)]
                  have : ∫ ω, G j (B (j+1) ω - D ω (τ - m j)) ∂μ ≤ ∫ ω, f j (B j ω - D ω (τ - m j)) ∂μ := by
                    clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hfG hm0 h1mem hK hsne hKmem hK1 hKN hlam hτ hBmono j hj1 hjK i1 i2 i3 h1 h2 h3
                    refine integral_mono h2 i1 fun ω => ?_
                    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
                    refine (hfG j' (by omega)).2.1 _ _ ?_
                    have := hBmono (j'+1) hj1 hjK ω
                    linarith
                  linarith
                · rw [h3, Finset.sum_Icc_succ_top (by omega)]
                  have : ∫ ω, G j (B (j+1) ω - D ω (τ - m j)) ∂μ = ∫ ω, f j (B j ω - D ω (τ - m j)) ∂μ := by
                    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
                    exact (heq j hj1 hjK ω).symm
                  have i5 := i4 heq
                  linarith
            -- shift of constants
            have hshift : ∀ (τ : ℕ) (B : ℕ → (ℕ → ℝ) → ℝ), m S.N < τ → (∀ j ∈ Finset.Icc 1 K, Integrable (B j) μ) →
                ∑ i ∈ Finset.Icc 1 K, w' i * ∫ ω, (B i ω - D ω (τ - m i)) ∂μ =
                ∑ i ∈ Finset.Icc 1 K, w' i * ∫ ω, (B i ω - D ω τ) ∂μ + ∑ i ∈ Finset.Icc 1 K, w' i * (m i * lam) := by
              clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 hmN h1mem hK hsne hKmem hK1 hKN hDi hlam hDmean
              intro τ B hτ hBi
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [integral_sub (hBi i hi) (hDi _), integral_sub (hBi i hi) (hDi _), hDmean, hDmean]
              have := hmN i ((Finset.mem_Icc.1 hi).2.trans hKN)
              have e : τ - m i - 1 = τ - 1 - m i := by omega
              rw [e, Nat.cast_sub (by omega)]
              ring
            obtain ⟨g, hg⟩ : ∃ g : ℝ, g = f K (s K) - ∑ i ∈ Finset.Icc 1 K, w' i * (m i * lam) := ⟨_, rfl⟩
            have hfKmin : ∀ y, f K (s K) ≤ f K y := by
              obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
              exact (hfG K' (by omega)).2.2.2 hKmem.2
            have hbmeas : ∀ π, MeasurablePolicy π → ∀ τ, Measurable (fun ω => b 1 (Z π ω τ)) := by
              intro π hπ τ
              simp only [hb]
              refine Measurable.add (Finset.measurable_sum _ fun k _ => (hZmeas π hπ τ k).const_mul _) ?_
              exact (hbl_cont.measurable.comp (hZmeas π hπ τ 1)).const_mul _
            have hbcoer1 := hbcoer 1 ε hcε
            have hbnn : ∀ z, TF z → 0 ≤ b 1 z := by
              intro z hz
              refine le_trans ?_ (hbcoer1 z hz)
              exact mul_nonneg hε0.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            have hTF1 : ∀ z, TF z → ∀ k ∈ Finset.Icc 1 S.N, z 1 ≤ z k := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hTF hνs_prob hαone hcε hε0 hw'sum n hm0 h1mem hK hsne hKmem hK1 hKN hlam hg
              intro z hz
              rw [hTF] at hz
              have key : ∀ n k, k ≤ n → k ∈ Finset.Icc 1 S.N → z 1 ≤ z k := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum n hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hz
                intro n
                induction n with
                | zero => intro k hk hk'; have := (Finset.mem_Icc.1 hk').1; omega
                | succ n ih =>
                  intro k hk hk'
                  by_cases h1 : k = 1
                  · rw [h1]
                  · have hk2 := Finset.mem_Icc.1 hk'
                    have hk3 : k ∈ Finset.Icc 2 S.N := Finset.mem_Icc.2 ⟨by omega, hk2.2⟩
                    have hs := hsucc k hk3
                    exact (ih (S.succ k) (by omega) (Finset.mem_Icc.2 ⟨hs.1, by omega⟩)).trans (hz k hk3)
              exact fun k hk => key k k le_rfl hk
            have hlow : ∀ σ, S.Feasible x0 σ → ∀ τ : ℕ, m S.N < τ → ENNReal.ofReal g ≤ ∫⁻ ω, ENNReal.ofReal (b 1 (Z σ ω τ)) ∂μ := by
              clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D O hOpos hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hmmono TF Z hZ b hb hZTF hZmeas hνs_prob hαone w' hw'0 hr4 ε hcε hε0 hw'sum f G s hG0 hm0 hmN h1mem K hK hsne hKmem hK1 hKN hsumK hDm hDi hlam hDdep hchain hshift hg hfKmin hbmeas hbcoer1 hbnn hTF1
              intro σ hσ τ hτ
              by_cases hfin : ∫⁻ ω, ENNReal.ofReal (b 1 (Z σ ω τ)) ∂μ = ⊤
              · rw [hfin]; exact le_top
              obtain ⟨hσm, hσf⟩ := hσ
              rw [← hμ] at hσf
              have hTFae : ∀ᵐ ω ∂μ, TF (Z σ ω τ) := hσf.mono fun ω h => hZTF σ ω h τ
              have hbint : Integrable (fun ω => b 1 (Z σ ω τ)) μ := by
                refine ⟨(hbmeas σ hσm τ).aestronglyMeasurable, ?_⟩
                rw [hasFiniteIntegral_iff_ofReal (hTFae.mono fun ω h => hbnn _ h)]
                exact lt_top_iff_ne_top.2 hfin
              have hZint : ∀ k ∈ Finset.Icc 1 S.N, Integrable (fun ω => Z σ ω τ k) μ := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 Z hZmeas hνs_prob hαone ε hcε hε0 hw'sum f hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hbcoer1 σ τ hτ hfin hσm hσf hTFae hbint
                intro k hk
                refine (hbint.const_mul ε⁻¹).mono' (hZmeas σ hσm τ k).aestronglyMeasurable ?_
                filter_upwards [hTFae] with ω h
                have h1 := hbcoer1 _ h
                have h2 : |Z σ ω τ k| ≤ ∑ k ∈ Finset.Icc 1 S.N, |Z σ ω τ k| :=
                  Finset.single_le_sum (f := fun k => |Z σ ω τ k|) (fun _ _ => abs_nonneg _) hk
                rw [Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ hε0]
                nlinarith
              have hIne : ∀ j, (insert S.N (Finset.Icc j S.N)).Nonempty := fun j => ⟨S.N, Finset.mem_insert_self _ _⟩
              obtain ⟨B, hB⟩ : ∃ B : ℕ → (ℕ → ℝ) → ℝ, ∀ j ω, B j ω =
                  (insert S.N (Finset.Icc j S.N)).inf' (hIne j) (fun q => O σ ω q ((τ:ℤ) - m q)) := ⟨_, fun _ _ => rfl⟩
              have hOZ : ∀ q ω, O σ ω q ((τ:ℤ) - m q) = Z σ ω τ q + D ω τ := by
                intro q ω; rw [hZ]; ring
              have hinf_meas : ∀ (A : Finset ℕ) (hA : A.Nonempty) (F : ℕ → (ℕ → ℝ) → ℝ), (∀ q ∈ A, Measurable (F q)) →
                  Measurable (fun ω => A.inf' hA (fun q => F q ω)) := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hτ hfin hσm hσf hTFae hbint
                intro A hA F hF
                refine measurable_of_Ici fun a => ?_
                have hset : (fun ω => A.inf' hA (fun q => F q ω)) ⁻¹' Set.Ici a = ⋂ q ∈ A, {ω | a ≤ F q ω} := by
                  ext x; simp [Finset.le_inf'_iff]
                rw [hset]
                exact Finset.measurableSet_biInter _ fun q hq => measurableSet_le measurable_const (hF q hq)
              have hOm : ∀ q, Measurable (fun ω => O σ ω q ((τ:ℤ) - m q)) := by
                intro q
                simp only [hOZ]
                exact (hZmeas σ hσm τ q).add (hDm τ)
              have hBm : ∀ j, Measurable (B j) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne O hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg σ τ hτ hfin hσm hσf hTFae hbint hIne B hB hinf_meas hOm
                intro j
                have : B j = fun ω => (insert S.N (Finset.Icc j S.N)).inf' (hIne j) (fun q => O σ ω q ((τ:ℤ) - m q)) := by
                  funext ω; exact hB j ω
                rw [this]
                exact hinf_meas _ _ (fun q ω => O σ ω q ((τ:ℤ) - m q)) fun q _ => hOm q
              have hImem : ∀ j, 1 ≤ j → ∀ q ∈ insert S.N (Finset.Icc j S.N), q ∈ Finset.Icc 1 S.N := by
                intro j hj q hq
                rw [Finset.mem_insert, Finset.mem_Icc] at hq
                rw [Finset.mem_Icc]; omega
              have hBi : ∀ j, 1 ≤ j → Integrable (B j) μ := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D O hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hνs_prob hαone hcε hε0 hw'sum f hm0 h1mem hK hsne hKmem hK1 hKN hDi hlam hg σ τ hτ hfin hσm hσf hTFae hbint hZint hIne hB hOZ hBm hImem
                intro j hj
                have hd : Integrable (fun ω => (∑ k ∈ Finset.Icc 1 S.N, |Z σ ω τ k|) + |D ω τ|) μ :=
                  (integrable_finsetSum _ fun k hk => (hZint k hk).abs).add (hDi τ).abs
                refine hd.mono' (hBm j).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
                obtain ⟨q, hq, hq2⟩ := Finset.exists_mem_eq_inf' (hIne j) (fun q => O σ ω q ((τ:ℤ) - m q))
                rw [hB, hq2, hOZ, Real.norm_eq_abs]
                have h2 : |Z σ ω τ q| ≤ ∑ k ∈ Finset.Icc 1 S.N, |Z σ ω τ k| :=
                  Finset.single_le_sum (f := fun k => |Z σ ω τ k|) (fun _ _ => abs_nonneg _) (hImem j hj q hq)
                exact (abs_add_le _ _).trans (by linarith)
              have hBd : ∀ j ∈ Finset.Icc 1 K, ∀ ω ω' : ℕ → ℝ, (∀ q < τ - m j - 1, ω q = ω' q) → B j ω = B j ω' := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hOpos hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hmmono hνs_prob hαone hcε hε0 hw'sum hm0 hmN h1mem hK hsne hKmem hK1 hKN hlam hDdep hg τ hτ hfin hσm hσf hTFae hbint hB hImem
                intro j hj ω ω' hωω
                have hj1 := Finset.mem_Icc.1 hj
                rw [hB, hB]
                refine Finset.inf'_congr _ rfl fun q hq => ?_
                have hq1 := hImem j hj1.1 q hq
                have hjq : j ≤ q := by
                  rw [Finset.mem_insert, Finset.mem_Icc] at hq; omega
                have hmq := hmmono j (Finset.mem_Icc.2 ⟨hj1.1, by omega⟩) q hq1 hjq
                have hmqN := hmN q (Finset.mem_Icc.1 hq1).2
                have e : (τ:ℤ) - m q = ((τ - m q : ℕ) : ℤ) := by omega
                rw [e, hOpos _ _ _ _ (by omega), hOpos _ _ _ _ (by omega),
                  hDdep (τ - m q) (τ - m j - 1) (by omega) ω ω' hωω]
                congr 1
                unfold decision
                congr 1
                funext x
                have := x.2
                exact hωω _ (by omega)
              have hBmono : ∀ j, 1 ≤ j → j + 1 ≤ K → ∀ ω, B j ω ≤ B (j+1) ω := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hτ hfin hσm hσf hTFae hbint hB
                intro j _ _ ω
                rw [hB, hB]
                refine Finset.inf'_mono _ ?_ _
                intro q hq
                rw [Finset.mem_insert, Finset.mem_Icc] at hq ⊢
                omega
              obtain ⟨c1, c2, c3, _⟩ := hchain τ B hτ (fun j _ => hBm j) (fun j hj => hBi j (Finset.mem_Icc.1 hj).1) hBd hBmono K hK1 le_rfl
              rw [hshift τ B hτ (fun j hj => hBi j (Finset.mem_Icc.1 hj).1)] at c3
              have hge : f K (s K) ≤ ∫ ω, f K (B K ω - D ω (τ - m K)) ∂μ := by
                have := integral_mono (μ := μ) (integrable_const (f K (s K))) c1 (fun ω => hfKmin _)
                simpa using this
              have hcmp : ∑ i ∈ Finset.Icc 1 K, w' i * ∫ ω, (B i ω - D ω τ) ∂μ + ∫ ω, G 0 (B 1 ω - D ω τ) ∂μ ≤ ∫ ω, b 1 (Z σ ω τ) ∂μ := by
                clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D O hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z b hb hνs_prob hαone w' hw'0 hr4 hcε hε0 hw'sum G hG0 hm0 h1mem K hK hsne hKmem hK1 hKN hsumK hDi hlam hg hTF1 σ τ hτ hfin hσm hσf hTFae hbint B hB hOZ hImem hBi c1 c2 c3 hge
                have hi1 : ∀ i ∈ Finset.Icc 1 K, Integrable (fun ω => w' i * (B i ω - D ω τ)) μ := fun i hi =>
                  ((hBi i (Finset.mem_Icc.1 hi).1).sub (hDi τ)).const_mul _
                have e1 : ∑ i ∈ Finset.Icc 1 K, w' i * ∫ ω, (B i ω - D ω τ) ∂μ = ∫ ω, ∑ i ∈ Finset.Icc 1 K, w' i * (B i ω - D ω τ) ∂μ := by
                  rw [integral_finsetSum _ hi1]
                  refine Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
                rw [e1, ← integral_add (integrable_finsetSum _ hi1) c2]
                refine integral_mono_ae ((integrable_finsetSum _ hi1).add c2) hbint ?_
                filter_upwards [hTFae] with ω h
                show ∑ i ∈ Finset.Icc 1 K, w' i * (B i ω - D ω τ) + G 0 (B 1 ω - D ω τ) ≤ b 1 (Z σ ω τ)
                have h1 := hr4 _ h
                have h2 : B 1 ω - D ω τ = Z σ ω τ 1 := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D O hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hTF1 σ τ hτ hfin hσm hσf hTFae hbint B hB hOZ hImem c1 c2 c3 hge e1 ω h h1
                  have : B 1 ω = Z σ ω τ 1 + D ω τ := by
                    clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne O hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hTF1 σ τ hτ hfin hσm hσf hTFae hbint hB hOZ hImem c1 c2 c3 hge e1 ω h h1
                    rw [hB]
                    apply le_antisymm
                    · rw [← hOZ]; exact Finset.inf'_le (fun q => O σ ω q ((τ:ℤ) - m q)) (Finset.mem_insert_of_mem h1mem)
                    · refine Finset.le_inf' _ _ fun q hq => ?_
                      rw [hOZ]
                      have := hTF1 _ h q (hImem 1 le_rfl q hq)
                      linarith
                  linarith
                rw [h2, hG0, hb]
                refine add_le_add (le_trans ?_ h1) le_rfl
                rw [← hsumK (fun i => B i ω - D ω τ)]
                refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw'0 k hk)
                have : B k ω ≤ O σ ω k ((τ:ℤ) - m k) := by
                  rw [hB]
                  exact Finset.inf'_le (fun q => O σ ω q ((τ:ℤ) - m q)) (Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨le_rfl, (Finset.mem_Icc.1 hk).2⟩))
                rw [hOZ] at this
                linarith
              rw [← ofReal_integral_eq_lintegral_ofReal hbint (hTFae.mono fun ω h => hbnn _ h)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [hg]
              linarith
            -- the base-stock solution
            have hFne : ∀ j, (insert K ((Finset.Icc j K).filter (fun i => 0 < w' i))).Nonempty := fun j => ⟨K, Finset.mem_insert_self _ _⟩
            obtain ⟨Bs, hBs⟩ : ∃ Bs : ℕ → (ℕ → ℝ) → ℕ → ℝ, ∀ j ω τ, Bs j ω τ =
                (insert K ((Finset.Icc j K).filter (fun i => 0 < w' i))).inf' (hFne j) (fun i => s i + D ω (τ - m i)) := ⟨_, fun _ _ _ => rfl⟩
            have hFmem : ∀ j, 1 ≤ j → ∀ i ∈ insert K ((Finset.Icc j K).filter (fun i => 0 < w' i)), i ∈ Finset.Icc 1 K := by
              intro j hj q hq
              rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hq
              rw [Finset.mem_Icc]; omega
            have hFge : ∀ j, j ≤ K → ∀ i ∈ insert K ((Finset.Icc j K).filter (fun i => 0 < w' i)), j ≤ i := by
              intro j hj q hq
              rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hq
              omega
            have hBsmeas : ∀ j τ, Measurable (fun ω => Bs j ω τ) := by
              clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hνs_prob hαone w' hcε hε0 hw'sum s hm0 h1mem K hK hsne hKmem hK1 hKN hDm hlam hg Bs hBs
              intro j τ
              refine measurable_of_Ici fun a => ?_
              have hset : (fun ω => Bs j ω τ) ⁻¹' Set.Ici a = ⋂ q ∈ (insert K ((Finset.Icc j K).filter (fun i => 0 < w' i))), {ω | a ≤ s q + D ω (τ - m q)} := by
                ext x; simp only [Set.mem_preimage, Set.mem_Ici, hBs, Finset.le_inf'_iff, Set.mem_iInter, Set.mem_ofPred_eq]
              rw [hset]
              exact Finset.measurableSet_biInter _ fun q hq => measurableSet_le measurable_const (measurable_const.add (hDm _))
            have hBsint : ∀ j τ, Integrable (fun ω => Bs j ω τ) μ := by
              clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hνs_prob hαone w' hcε hε0 hw'sum f s hm0 h1mem K hK hsne hKmem hK1 hKN hDi hlam hg hFne hBs hBsmeas
              intro j τ
              have hd : Integrable (fun ω => ∑ i ∈ insert K ((Finset.Icc j K).filter (fun i => 0 < w' i)), (|s i| + |D ω (τ - m i)|)) μ :=
                integrable_finsetSum _ fun k _ => (integrable_const _).add (hDi _).abs
              refine hd.mono' (hBsmeas j τ).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
              obtain ⟨q, hq, hq2⟩ := Finset.exists_mem_eq_inf' (hFne j) (fun i => s i + D ω (τ - m i))
              rw [hBs, hq2, Real.norm_eq_abs]
              refine (abs_add_le _ _).trans ?_
              exact Finset.single_le_sum (f := fun i => |s i| + |D ω (τ - m i)|) (fun _ _ => by positivity) hq
            have hBsdep : ∀ j τ a, (∀ i ∈ insert K ((Finset.Icc j K).filter (fun i => 0 < w' i)), τ - m i ≤ a + 1) →
                ∀ ω ω' : ℕ → ℝ, (∀ q < a, ω q = ω' q) → Bs j ω τ = Bs j ω' τ := by
              intro j τ a ha ω ω' h
              rw [hBs, hBs]
              refine Finset.inf'_congr _ rfl fun q hq => ?_
              rw [hDdep (τ - m q) a (ha q hq) ω ω' h]
            have hBsmono : ∀ j j' ω τ, j ≤ j' → Bs j ω τ ≤ Bs j' ω τ := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hBs
              intro j j' ω τ hjj
              rw [hBs, hBs]
              refine Finset.inf'_mono _ ?_ _
              refine Finset.insert_subset_insert _ ?_
              refine Finset.filter_subset_filter _ (Finset.Icc_subset_Icc hjj le_rfl)
            have hDmono : ∀ ω : ℕ → ℝ, (∀ q, 0 ≤ ω q) → ∀ t t', t ≤ t' → D ω t ≤ D ω t' := by
              intro ω hω t t' h
              rw [hDr, hDr]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => hω _
            have hBsτ : ∀ ω : ℕ → ℝ, (∀ q, 0 ≤ ω q) → ∀ j τ τ', τ ≤ τ' → Bs j ω τ ≤ Bs j ω τ' := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hBs hDmono
              intro ω hω j τ τ' h
              rw [hBs, hBs]
              refine Finset.le_inf' _ _ fun q hq => (Finset.inf'_le _ hq).trans ?_
              have := hDmono ω hω (τ - m q) (τ' - m q) (by omega)
              linarith
            have hrK : ∀ k ∈ Finset.Icc 1 S.N, r k ≤ K := fun k hk => hKmax _ (hr1 k hk).2.1 (hr1 k hk).2.2
            have hr1min : ∀ k ∈ Finset.Icc 1 S.N, r 1 ≤ r k := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone r hr3 hcε hε0 hw'sum n hm0 h1mem hK hsne hKmem hK1 hKN hlam hg
              have key : ∀ n k, k ≤ n → k ∈ Finset.Icc 1 S.N → r 1 ≤ r k := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hr3 hcε hε0 hw'sum n hm0 h1mem hK hsne hKmem hK1 hKN hlam hg
                intro n
                induction n with
                | zero => intro k hk hk'; have := (Finset.mem_Icc.1 hk').1; omega
                | succ n ih =>
                  intro k hk hk'
                  by_cases h1 : k = 1
                  · rw [h1]
                  · have hk2 := Finset.mem_Icc.1 hk'
                    have hk3 : k ∈ Finset.Icc 2 S.N := Finset.mem_Icc.2 ⟨by omega, hk2.2⟩
                    have hs := hsucc k hk3
                    exact (ih (S.succ k) (by omega) (Finset.mem_Icc.2 ⟨hs.1, by omega⟩)).trans (hr3 k hk3)
              exact fun k hk => key k k le_rfl hk
            have hr1surv : ∀ j ∈ Finset.Icc 1 S.N, 0 < w' j → r 1 ≤ j := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w hνs_prob hαone r hr5 hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hr1min
              intro j hj hjw
              have h1 := hr5 (fun q => if q = j then 1 else 0)
              by_contra hcon
              have h2 : ∑ k ∈ Finset.Icc 1 S.N, w 1 k * (if r k = j then (1:ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                rw [if_neg, mul_zero]
                rintro rfl
                exact hcon (hr1min k hk)
              rw [h2, Finset.sum_eq_single_of_mem j hj (by intro q _ hq; simp [hq])] at h1
              simp at h1
              linarith
            have hBs1 : ∀ ω τ, Bs (r 1) ω τ = Bs 1 ω τ := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hr1 hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hBs hBsmono hr1surv
              intro ω τ
              apply le_antisymm
              · rw [hBs, hBs]
                refine Finset.inf'_mono _ ?_ _
                refine Finset.insert_subset_insert _ ?_
                intro q hq
                rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
                have := hr1surv q (Finset.mem_Icc.2 ⟨hq.1.1, by omega⟩) hq.2
                exact ⟨⟨this, hq.1.2⟩, hq.2⟩
              · exact hBsmono _ _ _ _ (hr1 1 h1mem).1
            -- stationary vector
            obtain ⟨Zs, hZs⟩ : ∃ Zs : (ℕ → ℝ) → ℕ → ℕ → ℝ, ∀ ω τ k, Zs ω τ k = Bs (r k) ω τ - D ω τ := ⟨_, fun _ _ _ => rfl⟩
            have hZsTF : ∀ ω τ, TF (Zs ω τ) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hTF hνs_prob hαone hr3 hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hBsmono hZs
              intro ω τ
              rw [hTF]
              intro k hk
              rw [hZs, hZs]
              have := hBsmono _ _ ω τ (hr3 k hk)
              linarith
            have hbZs : ∀ ω τ, b 1 (Zs ω τ) = ∑ i ∈ Finset.Icc 1 K, w' i * (Bs i ω τ - D ω τ) + G 0 (Bs 1 ω τ - D ω τ) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hb hνs_prob hαone hr5 hcε hε0 hw'sum hG0 hm0 h1mem hK hsne hKmem hK1 hKN hsumK hlam hg Bs hBs1 hZs
              intro ω τ
              rw [hb, hG0]
              have h1 := hr5 (fun k => Bs k ω τ - D ω τ)
              rw [hsumK] at h1
              rw [← h1]
              simp only [hZs, hBs1]
            have hval : ∀ τ, m S.N < τ → Integrable (fun ω => b 1 (Zs ω τ)) μ ∧ ∫ ω, b 1 (Zs ω τ) ∂μ = g := by
              clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hmmono hνs_prob hαone w' hcε hε0 hw'sum s hfG hm0 h1mem K hK hsne hKmem hK1 hKN hDi hlam hchain hshift hg Bs hBs hFmem hFge hBsmeas hBsint hBsdep hBsmono hbZs
              intro τ hτ
              have hBd : ∀ j ∈ Finset.Icc 1 K, ∀ ω ω' : ℕ → ℝ, (∀ q < τ - m j - 1, ω q = ω' q) → Bs j ω τ = Bs j ω' τ := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hmmono hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hFmem hFge hBsdep τ hτ
                intro j hj
                have hj1 := Finset.mem_Icc.1 hj
                refine hBsdep j τ _ fun q hq => ?_
                have hq1 := Finset.mem_Icc.1 (hFmem j hj1.1 q hq)
                have hq2 := hFge j hj1.2 q hq
                have := hmmono j (Finset.mem_Icc.2 ⟨hj1.1, by omega⟩) q (Finset.mem_Icc.2 ⟨hq1.1, by omega⟩) hq2
                omega
              obtain ⟨c1, c2, _, c4⟩ := hchain τ (fun j ω => Bs j ω τ) hτ (fun j _ => hBsmeas j τ) (fun j _ => hBsint j τ) hBd
                (fun j _ _ ω => hBsmono _ _ _ _ (by omega)) K hK1 le_rfl
              have c5 := c4 (by
                intro j hj1 hjK ω
                obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
                rw [(hfG j' (by omega)).2.2.1]
                congr 1
                show Bs (j'+1) ω τ - D ω (τ - m (j'+1)) = _
                by_cases hwj : 0 < w' (j'+1)
                · rw [if_pos hwj]
                  have : Bs (j'+1) ω τ = min (Bs (j'+1+1) ω τ) (s (j'+1) + D ω (τ - m (j'+1))) := by
                    apply le_antisymm
                    · refine le_min (hBsmono _ _ _ _ (by omega)) ?_
                      rw [hBs]
                      refine Finset.inf'_le (fun i => s i + D ω (τ - m i)) ?_
                      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
                      exact Or.inr ⟨⟨le_rfl, by omega⟩, hwj⟩
                    · rw [hBs (j'+1)]
                      refine Finset.le_inf' _ _ fun q hq => ?_
                      by_cases hqj : q = j'+1
                      · rw [hqj]; exact min_le_right _ _
                      · refine (min_le_left _ _).trans ?_
                        rw [hBs]
                        refine Finset.inf'_le (fun i => s i + D ω (τ - m i)) ?_
                        rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
                        rcases hq with hq | hq
                        · exact Or.inl hq
                        · exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
                  rw [this, ← min_sub_sub_right]
                  congr 1
                  ring
                · rw [if_neg hwj]
                  have : Bs (j'+1) ω τ = Bs (j'+1+1) ω τ := by
                    apply le_antisymm
                    · exact hBsmono _ _ _ _ (by omega)
                    · rw [hBs, hBs]
                      refine Finset.inf'_mono _ ?_ _
                      refine Finset.insert_subset_insert _ ?_
                      intro q hq
                      rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
                      have : q ≠ j' + 1 := by rintro rfl; exact hwj hq.2
                      exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
                  rw [this])
              rw [hshift τ (fun j ω => Bs j ω τ) hτ (fun j _ => hBsint j τ)] at c5
              have hBK : ∀ ω, Bs K ω τ - D ω (τ - m K) = s K := by
                intro ω
                have : Bs K ω τ = s K + D ω (τ - m K) := by
                  rw [hBs]
                  apply le_antisymm
                  · exact Finset.inf'_le (fun i => s i + D ω (τ - m i)) (Finset.mem_insert_self _ _)
                  · refine Finset.le_inf' _ _ fun q hq => ?_
                    have h1 := Finset.mem_Icc.1 (hFmem K hK1 q hq)
                    have h2 := hFge K le_rfl q hq
                    have : q = K := by omega
                    rw [this]
                linarith
              simp only [hBK] at c5
              rw [integral_const] at c5
              simp only [probReal_univ, one_smul] at c5
              have hi1 : ∀ i ∈ Finset.Icc 1 K, Integrable (fun ω => w' i * (Bs i ω τ - D ω τ)) μ := fun i hi =>
                ((hBsint i τ).sub (hDi τ)).const_mul _
              simp only [hbZs]
              refine ⟨(integrable_finsetSum _ hi1).add c2, ?_⟩
              rw [integral_add (integrable_finsetSum _ hi1) c2, integral_finsetSum _ hi1]
              simp only [integral_const_mul]
              rw [hg]
              linarith
            have hg0 : 0 ≤ g := by
              rw [← (hval (m S.N + 1) (by omega)).2]
              exact integral_nonneg fun ω => hbnn _ (hZsTF ω _)
            -- the policy
            obtain ⟨ex, hex⟩ : ∃ ex : (k : ℕ) → (Fin k → ℝ) → ℕ → ℝ, ∀ k x n, ex k x n =
                if h : n < k then x ⟨n, h⟩ else 0 := ⟨_, fun _ _ _ => rfl⟩
            have hexm : ∀ k, Measurable (ex k) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum n hn hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hg0 hex
              intro k
              refine measurable_pi_iff.2 fun n => ?_
              simp only [hex]
              by_cases hn : n < k
              · simp only [dif_pos hn]; fun_prop
              · simp only [dif_neg hn]; fun_prop
            obtain ⟨π, hπ⟩ : ∃ π : Policy, ∀ k x j, π k x j =
                (if k + 1 + m j ≤ m S.N then x0 j 1 else max (x0 j 1) (Bs (r j) (ex k x) (k + 1 + m j))) - D (ex k x) (k+1) :=
              ⟨_, fun _ _ _ => rfl⟩
            have hπm : MeasurablePolicy π := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hDm hlam hg hBsmeas hg0 hexm hπ
              intro k j
              simp only [hπ]
              refine Measurable.sub ?_ ((hDm _).comp (hexm k))
              by_cases hk : k + 1 + m j ≤ m S.N
              · simp only [if_pos hk]; exact measurable_const
              · simp only [if_neg hk]
                exact measurable_const.max ((hBsmeas _ _).comp (hexm k))
            have hOπ : ∀ ω, ∀ j ∈ Finset.Icc 1 S.N, ∀ u : ℤ, O π ω j u =
                if u ≤ 0 then x0 j (1 - u).toNat else if u + m j ≤ m S.N then x0 j 1 else max (x0 j 1) (Bs (r j) ω (u + m j).toNat) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hO hOpos hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hmmono hνs_prob hαone r hr1 hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hDdep hg hFmem hFge hBsdep hrK hg0 ex hex π hπ hπm
              intro ω j hj u
              by_cases hu : u ≤ 0
              · rw [if_pos hu, hO, if_neg (by omega)]
              · rw [if_neg hu]
                obtain ⟨k, rfl⟩ : ∃ k : ℕ, u = ((k + 1 : ℕ) : ℤ) := ⟨(u - 1).toNat, by omega⟩
                rw [hOpos _ _ _ _ (by omega)]
                have hdec : decision π ω j (k+1) = π k (fun j => ω j.val) j := rfl
                rw [hdec, hπ]
                have hee : ∀ q < k, ex k (fun j : Fin k => ω j.val) q = ω q := by
                  intro q hq; rw [hex, dif_pos hq]
                rw [hDdep (k+1) k le_rfl _ ω hee]
                have hj1 := Finset.mem_Icc.1 hj
                rw [hBsdep (r j) (k+1+m j) k (by
                  intro q hq
                  have h1 := Finset.mem_Icc.1 (hFmem (r j) (by have := (hr1 j hj).1; omega) q hq)
                  have h2 := hFge (r j) (hrK j hj) q hq
                  have h3 := (hr1 j hj).1
                  have := hmmono j hj q (Finset.mem_Icc.2 ⟨h1.1, by omega⟩) (by omega)
                  omega) _ ω hee]
                have e : (((k+1:ℕ):ℤ) + m j).toNat = k + 1 + m j := by omega
                rw [e]
                by_cases hc : k + 1 + m j ≤ m S.N
                · rw [if_pos hc, if_pos (by omega)]; ring
                · rw [if_neg hc, if_neg (by omega)]; ring
            have hx0anti : ∀ q ∈ Finset.Icc 1 S.N, ∀ a c, 1 ≤ a → a ≤ c → x0 q c ≤ x0 q a := by
              intro q hq a c ha hac
              induction c, hac using Nat.le_induction with
              | base => exact le_rfl
              | succ c hc ih => exact (hx0mono q hq c (by omega)).trans ih
            have hpath : ∀ ω : ℕ → ℝ, (∀ q, 0 ≤ ω q) → S.PathFeasible x0 π ω := by
              clear * - S x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hx0pred hGA2 hall1 hpH hpredne hfeasO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hmrec hνs_prob hαone hr3 hcε hε0 hw'sum hm0 hmN h1mem hK hsne hKmem hK1 hKN hlam hg hBsmono hBsτ hg0 hπm hOπ hx0anti
              intro ω hω
              rw [hfeasO]
              refine ⟨fun q hq u => ?_, fun q hq k hk u => ?_⟩
              · rw [hOπ _ _ hq, hOπ _ _ hq]
                by_cases h1 : u ≤ 0
                · rw [if_pos h1]
                  have h2 : x0 q (1 - u).toNat ≤ x0 q 1 := hx0anti q hq _ _ le_rfl (by omega)
                  by_cases h3 : u + 1 ≤ 0
                  · rw [if_pos h3]
                    exact hx0anti q hq _ _ (by omega) (by omega)
                  · rw [if_neg h3]
                    split_ifs
                    · exact h2
                    · exact h2.trans (le_max_left _ _)
                · rw [if_neg h1, if_neg (show ¬ u + 1 ≤ 0 by omega)]
                  by_cases h2 : u + m q ≤ m S.N
                  · rw [if_pos h2]
                    split_ifs
                    · exact le_rfl
                    · exact le_max_left _ _
                  · rw [if_neg h2, if_neg (show ¬ u + 1 + (m q:ℤ) ≤ m S.N by omega)]
                    exact max_le_max le_rfl (hBsτ ω hω _ _ _ (by omega))
              · have hk1 : k ∈ Finset.Icc 1 S.N ∧ S.succ k = q := by
                  unfold Model.predecessors at hk; exact Finset.mem_filter.1 hk
                have hk2 : k ∈ Finset.Icc 2 S.N := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hg0 hπm hq k hk hk1
                  have h1 := Finset.mem_Icc.1 hk1.1
                  have h2 := Finset.mem_Icc.1 hq
                  refine Finset.mem_Icc.2 ⟨?_, h1.2⟩
                  by_contra hcon
                  have : k = 1 := by omega
                  rw [this, hs1] at hk1
                  omega
                have hmk := hmrec k hk2
                rw [hk1.2] at hmk
                have hx1 := hx0pred q hq k hk
                have hx2 : x0 q 1 ≤ x0 k 1 := (hx1 1 le_rfl).trans (hx0anti k hk1.1 _ _ le_rfl (by omega))
                have hrr := hr3 k hk2
                rw [hk1.2] at hrr
                rw [hOπ _ _ hq, hOπ _ _ hk1.1]
                by_cases h1 : u ≤ 0
                · rw [if_pos h1, if_pos (by omega)]
                  refine (hx1 _ (by omega)).trans (le_of_eq ?_)
                  congr 1
                  omega
                · rw [if_neg h1]
                  by_cases h2 : u + m q ≤ m S.N
                  · rw [if_pos h2]
                    by_cases h3 : u - S.lead k ≤ 0
                    · rw [if_pos h3]
                      exact (hx1 1 le_rfl).trans (hx0anti k hk1.1 _ _ (by omega) (by omega))
                    · rw [if_neg h3, if_pos (by omega)]
                      exact hx2
                  · have hkN := hmN k (Finset.mem_Icc.1 hk1.1).2
                    rw [if_neg h2, if_neg (by omega), if_neg (by omega)]
                    refine max_le_max hx2 ?_
                    have e : (u - (S.lead k : ℤ) + m k).toNat = (u + m q).toNat := by omega
                    rw [e]
                    exact hBsmono _ _ _ _ hrr
            have hπfeas : S.Feasible x0 π := by
              refine ⟨hπm, ?_⟩
              rw [← hμ]
              exact hdemnn.mono fun ω h => hpath ω h
            have hDtop : ∀ᵐ ω ∂μ, Filter.Tendsto (fun t => D ω t) Filter.atTop Filter.atTop := by
              clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hcoord_int hcoord_mean hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum n hn hm0 h1mem hK hsne hKmem hK1 hKN hDr hlam hg hg0 hπm hπfeas
              have hindepf : ProbabilityTheory.iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) => ω n) μ := by
                rw [hμ]
                exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => S.ν) (X := fun _ x => x) (fun _ => measurable_id)
              have hSL := ProbabilityTheory.strong_law_ae_real (fun (n : ℕ) (ω : ℕ → ℝ) => ω n) (hcoord_int 0)
                (fun a c hac => hindepf.indepFun hac)
                (fun a => by
                  refine ⟨(measurable_pi_apply a).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
                  rw [hμ]
                  have e1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) a).map_eq
                  have e2 := (measurePreserving_eval_infinitePi (fun _ : ℕ => S.ν) 0).map_eq
                  exact e1.trans e2.symm)
              filter_upwards [hSL] with ω h
              rw [hcoord_mean 0] at h
              have h2 : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ω i) Filter.atTop Filter.atTop := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hνs_prob hαone hcε hε0 hw'sum n hn hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hg0 hπm hπfeas hindepf hSL h
                have h3 := h.pos_mul_atTop hνmean tendsto_natCast_atTop_atTop
                refine h3.congr' ?_
                filter_upwards [Filter.eventually_gt_atTop 0] with n hn
                have : (n:ℝ) ≠ 0 := by positivity
                field_simp
              have h4 := h2.comp (Filter.tendsto_sub_atTop_nat 1)
              refine h4.congr fun t => ?_
              rw [hDr]; rfl
            have hZform : ∀ τ, m S.N < τ → ∀ k ∈ Finset.Icc 1 S.N, ∀ ω, Z π ω τ k = max (x0 k 1) (Bs (r k) ω τ) - D ω τ := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hZ hνs_prob hαone hcε hε0 hw'sum hm0 hmN h1mem hK hsne hKmem hK1 hKN hlam hg hg0 hπm hOπ hπfeas hDtop
              intro τ hτ k hk ω
              have := hmN k (Finset.mem_Icc.1 hk).2
              rw [hZ, hOπ _ _ hk, if_neg (by omega), if_neg (by omega)]
              congr 3
              omega
            have hZπint : ∀ τ, ∀ k ∈ Finset.Icc 1 S.N, Integrable (fun ω => Z π ω τ k) μ := by
              clear * - S x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hZ hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hDi hlam hg hBsint hg0 π hπm hOπ hπfeas hDtop hZform
              intro τ k hk
              by_cases hτ : m S.N < τ
              · simp only [hZform τ hτ k hk]
                exact ((integrable_const _).sup (hBsint _ _)).sub (hDi _)
              · have : ∀ ω, Z π ω τ k = (if (τ:ℤ) - m k ≤ 0 then x0 k (1 - ((τ:ℤ) - m k)).toNat else x0 k 1) - D ω τ := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hZ hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hg0 hπm hOπ hπfeas hDtop τ k hk hτ
                  intro ω
                  rw [hZ, hOπ _ _ hk]
                  congr 1
                  by_cases h1 : (τ:ℤ) - m k ≤ 0
                  · rw [if_pos h1, if_pos h1]
                  · rw [if_neg h1, if_neg h1, if_pos (by omega)]
                simp only [this]
                exact (integrable_const _).sub (hDi _)
            have hbπint : ∀ τ, Integrable (fun ω => b 1 (Z π ω τ)) μ := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn Λ hΛ hlead_nn hbl_anti hbl_nonneg hΛ0 hbl_upper hbl_cont hbl_convex hsucc1 hM1 hm1 hb hZmeas hνs_prob hαone hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hg0 π hπm hπfeas hDtop hZπint
              intro τ
              simp only [hb]
              refine (integrable_finsetSum _ fun k hk => (hZπint τ k hk).const_mul _).add (Integrable.const_mul ?_ _)
              refine ((hZπint τ 1 h1mem).abs.add (integrable_const Λ)).mono' (hbl_cont.measurable.comp (hZmeas π hπm τ 1)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (hbl_nonneg _)]
              exact hbl_upper _
            have hπTF : ∀ τ, ∀ᵐ ω ∂μ, TF (Z π ω τ) := fun τ => hdemnn.mono fun ω h => hZTF π ω (hpath ω h) τ
            have hbdiff : ∀ z z' : ℕ → ℝ, |b 1 z - b 1 z'| ≤ ∑ k ∈ Finset.Icc 1 S.N, (|w 1 k| + (S.p + S.H1)) * |z k - z' k| := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn bl hΛ hlead_nn hbl_anti hΛ0 hbl_lip hbl_cont hbl_convex hsucc1 hM1 hm1 w b hb hνs_prob hαone hcε hε0 hw'sum f hm0 h1mem hK hsne hKmem hK1 hKN hlam hg hg0 hπm hπfeas hDtop
              intro z z'
              have e : b 1 z - b 1 z' = ∑ k ∈ Finset.Icc 1 S.N, w 1 k * (z k - z' k) + (S.p + S.H1) * (bl (z 1) - bl (z' 1)) := by
                rw [hb, hb]
                simp only [mul_sub, Finset.sum_sub_distrib]
                ring
              rw [e]
              refine (abs_add_le _ _).trans ?_
              have e2 : ∑ k ∈ Finset.Icc 1 S.N, (|w 1 k| + (S.p + S.H1)) * |z k - z' k| =
                  ∑ k ∈ Finset.Icc 1 S.N, |w 1 k| * |z k - z' k| + ∑ k ∈ Finset.Icc 1 S.N, (S.p + S.H1) * |z k - z' k| := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => add_mul _ _ _
              rw [e2]
              refine add_le_add ?_ ?_
              · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                exact Finset.sum_congr rfl fun k _ => abs_mul _ _
              · rw [abs_mul, abs_of_pos hpH]
                refine (mul_le_mul_of_nonneg_left (hbl_lip _ _) hpH.le).trans ?_
                exact Finset.single_le_sum (f := fun k => (S.p + S.H1) * |z k - z' k|) (fun _ _ => mul_nonneg hpH.le (abs_nonneg _)) h1mem
            have hediff : ∀ k ∈ Finset.Icc 1 S.N, Filter.Tendsto (fun τ : ℕ => ∫ ω, |max (x0 k 1) (Bs (r k) ω τ) - Bs (r k) ω τ| ∂μ) Filter.atTop (nhds 0) := by
              clear * - x0 i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hνs_prob hαone r w' hcε hε0 hw'sum f s hm0 h1mem K hK hsne hKmem hK1 hKN hDr hlam hg hFne Bs hBs hBsmeas hg0 hπm hπfeas hDtop
              intro k hk
              have hb0 : ∀ x y : ℝ, |max x y - y| = max (x - y) 0 := by
                intro x y
                rw [abs_of_nonneg (sub_nonneg.2 (le_max_right _ _)), ← max_sub_sub_right, sub_self]
              simp only [hb0]
              have h0 : ∫ _ω : ℕ → ℝ, (0:ℝ) ∂μ = 0 := by simp
              suffices hT : Filter.Tendsto (fun τ : ℕ => ∫ ω, max (x0 k 1 - Bs (r k) ω τ) 0 ∂μ) Filter.atTop (nhds (∫ _ω : ℕ → ℝ, (0:ℝ) ∂μ)) by
                rw [h0] at hT; exact hT
              refine tendsto_integral_of_dominated_convergence
                (fun _ => |x0 k 1| + ∑ i ∈ insert K ((Finset.Icc (r k) K).filter (fun i => 0 < w' i)), |s i|) ?_ (integrable_const _) ?_ ?_
              · intro τ
                exact ((measurable_const.sub (hBsmeas _ _)).max measurable_const).aestronglyMeasurable
              · intro τ
                filter_upwards [hdemnn] with ω hω
                rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                refine max_le ?_ (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
                obtain ⟨q, hq, hq2⟩ := Finset.exists_mem_eq_inf' (hFne (r k)) (fun i => s i + D ω (τ - m i))
                rw [hBs, hq2]
                have h1 : |s q| ≤ ∑ i ∈ insert K ((Finset.Icc (r k) K).filter (fun i => 0 < w' i)), |s i| :=
                  Finset.single_le_sum (f := fun i => |s i|) (fun _ _ => abs_nonneg _) hq
                have h2 : 0 ≤ D ω (τ - m q) := by
                  rw [hDr]; exact Finset.sum_nonneg fun _ _ => hω _
                have h3 := le_abs_self (x0 k 1)
                have h4 := neg_abs_le (s q)
                linarith
              · filter_upwards [hDtop] with ω hω
                have hev : ∀ᶠ τ in Filter.atTop, ∀ q ∈ insert K ((Finset.Icc (r k) K).filter (fun i => 0 < w' i)), x0 k 1 - s q ≤ D ω (τ - m q) := by
                  rw [Filter.eventually_all_finset]
                  intro q _
                  exact (hω.comp (Filter.tendsto_sub_atTop_nat (m q))).eventually_ge_atTop _
                refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
                filter_upwards [hev] with τ hτ
                symm
                refine max_eq_right ?_
                have : x0 k 1 ≤ Bs (r k) ω τ := by
                  rw [hBs]
                  refine Finset.le_inf' _ _ fun q hq => ?_
                  have := hτ q hq
                  linarith
                linarith
            have hlim : Filter.Tendsto (fun τ : ℕ => ∫ ω, b 1 (Z π ω τ) ∂μ) Filter.atTop (nhds g) := by
              clear * - S x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 w Z b hνs_prob hαone r hcε hε0 hw'sum hm0 h1mem hK hsne hKmem hK1 hKN hlam hg Bs hBsint Zs hZs hval hg0 π hπm hπfeas hDtop hZform hbπint hbdiff hediff
              have hsum0 : Filter.Tendsto (fun τ : ℕ => ∑ k ∈ Finset.Icc 1 S.N, (|w 1 k| + (S.p + S.H1)) *
                  ∫ ω, |max (x0 k 1) (Bs (r k) ω τ) - Bs (r k) ω τ| ∂μ) Filter.atTop (nhds 0) := by
                have := tendsto_finsetSum (Finset.Icc 1 S.N) (fun k hk => (hediff k hk).const_mul (|w 1 k| + (S.p + S.H1)))
                simpa using this
              rw [tendsto_iff_norm_sub_tendsto_zero]
              refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum0
              filter_upwards [Filter.eventually_gt_atTop (m S.N)] with τ hτ
              obtain ⟨v1, v2⟩ := hval τ hτ
              rw [← v2, ← integral_sub (hbπint τ) v1]
              refine (norm_integral_le_integral_norm _).trans ?_
              have hi2 : ∀ k ∈ Finset.Icc 1 S.N, Integrable (fun ω => (|w 1 k| + (S.p + S.H1)) * |max (x0 k 1) (Bs (r k) ω τ) - Bs (r k) ω τ|) μ :=
                fun k _ => (((integrable_const _).sup (hBsint _ _)).sub (hBsint _ _)).abs.const_mul _
              have e1 : ∑ k ∈ Finset.Icc 1 S.N, (|w 1 k| + (S.p + S.H1)) * ∫ ω, |max (x0 k 1) (Bs (r k) ω τ) - Bs (r k) ω τ| ∂μ
                  = ∫ ω, ∑ k ∈ Finset.Icc 1 S.N, (|w 1 k| + (S.p + S.H1)) * |max (x0 k 1) (Bs (r k) ω τ) - Bs (r k) ω τ| ∂μ := by
                rw [integral_finsetSum _ hi2]
                exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
              rw [e1]
              refine integral_mono ((hbπint τ).sub v1).norm (integrable_finsetSum _ hi2) fun ω => ?_
              show |b 1 (Z π ω τ) - b 1 (Zs ω τ)| ≤ _
              refine (hbdiff _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [hZform τ hτ k hk, hZs]
              congr 2
              ring
            have hofr : ∀ τ, ∫⁻ ω, ENNReal.ofReal (b 1 (Z π ω τ)) ∂μ = ENNReal.ofReal (∫ ω, b 1 (Z π ω τ) ∂μ) := fun τ =>
              (ofReal_integral_eq_lintegral_ofReal (hbπint τ) ((hπTF τ).mono fun ω h => hbnn _ h)).symm
            refine ⟨π, g, hπfeas, hg0, ?_, ?_, hlow⟩
            · intro τ
              rw [hofr]
              exact ENNReal.ofReal_ne_top
            · simp only [hofr]
              exact ENNReal.tendsto_ofReal hlim
          have hE1 : S.α < 1 → ∃ π : Policy, S.Feasible x0 π ∧ J S.α π ≠ ⊤ ∧ ∀ σ, S.Feasible x0 σ → J S.α π ≤ J S.α σ := by
            clear * - S x0 i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hx0mono hx0pred hGA2 hall1 hpH hpredne D hD O hO hOpos hfeasO hlead_int hlead_prob μ hμ hμprob hdemnn hcoord_int hcoord_mean bl Λ hΛ hlead_nn hbl_anti hΛ0 hbl_upper hbl_cont hbl_convex m hsucc1 hM1 hm1 w Z hZ b hb J hJ hZTF hZmeas hCoer hcoer hbcoer hr hνs_prob
            intro hαlt
            have hfe : ∀ π, S.Feasible x0 π ↔ (MeasurablePolicy π ∧ ∀ᵐ ω ∂μ, S.PathFeasible x0 π ω) := by
              intro π; rw [hμ]; rfl
            have hbmeas : ∀ π, MeasurablePolicy π → ∀ τ, Measurable (fun ω => b S.α (Z π ω τ)) := by
              intro π hπ τ
              simp only [hb]
              refine Measurable.add (Finset.measurable_sum _ fun k _ => (hZmeas π hπ τ k).const_mul _) ?_
              exact (hbl_cont.measurable.comp (hZmeas π hπ τ 1)).const_mul _
            have htm : ∀ π, MeasurablePolicy π → ∀ n : ℕ, Measurable (fun ω => ENNReal.ofReal (S.α ^ n * b S.α (Z π ω (n+1)))) := by
              intro π hπ n
              exact ((hbmeas π hπ (n+1)).const_mul _).ennreal_ofReal
            obtain ⟨ε, hε⟩ := hcoer
            have hε0 : 0 < ε := ((hCoer _ _).1 hε).1
            have hbnn : ∀ π ω, S.PathFeasible x0 π ω → ∀ τ, 0 ≤ b S.α (Z π ω τ) := by
              intro π ω hf τ
              refine le_trans ?_ (hbcoer _ _ hε _ (hZTF π ω hf τ))
              exact mul_nonneg hε0.le (Finset.sum_nonneg fun k _ => abs_nonneg _)
            have h1mem : 1 ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨le_rfl, hN1⟩
            -- lazy policy
            have hx0anti : ∀ q ∈ Finset.Icc 1 S.N, ∀ a c : ℕ, 1 ≤ a → a ≤ c → x0 q c ≤ x0 q a := by
              intro q hq a c ha hac
              induction c, hac using Nat.le_induction with
              | base => exact le_rfl
              | succ c hc ih => exact (hx0mono q hq c (by omega)).trans ih
            have hlazy : ∃ π : Policy, S.Feasible x0 π ∧ J S.α π ≠ ⊤ := by
              clear * - S x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hx0pred hGA2 hall1 hpH hpredne D hD O hO hfeasO hlead_int hlead_prob μ hμ hμprob hdemnn hcoord_int hcoord_mean Λ hΛ hlead_nn hbl_anti hΛ0 hbl_upper hbl_cont hbl_convex m hsucc1 hM1 hm1 w Z hZ b hb hJ hr hνs_prob hαlt hfe htm hε hε0 hbnn h1mem hx0anti
              obtain ⟨π, hπ⟩ : ∃ π : Policy, ∀ k x j, π k x j = x0 j 1 - ∑ r : Fin k, x r := ⟨_, fun _ _ _ => rfl⟩
              have hdec : ∀ ω q t, 1 ≤ t → decision π ω q t = x0 q 1 - D ω t := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hD hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hπ
                intro ω q t ht
                obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
                unfold decision
                rw [hπ, hD, Finset.sum_Ico_eq_sum_range]
                simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
                rw [Finset.sum_range]
                simp
              have hOl : ∀ ω q u, O π ω q u = if 0 < u then x0 q 1 else x0 q (1 - u).toNat := by
                intro ω q u
                by_cases hu : 0 < u
                · rw [hO, if_pos hu, if_pos hu, hdec _ _ _ (by omega)]; ring
                · rw [hO, if_neg hu, if_neg hu]
              have hmeasp : MeasurablePolicy π := by
                intro k j
                simp only [hπ]
                fun_prop
              have hpf : ∀ ω, S.PathFeasible x0 π ω := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hx0pred hGA2 hall1 hpH hpredne hfeasO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hx0anti hOl hmeasp
                intro ω
                rw [hfeasO]
                refine ⟨fun q hq u => ?_, fun q hq k hk u => ?_⟩
                · rw [hOl, hOl]
                  by_cases hu : 0 < u
                  · rw [if_pos hu, if_pos (by omega)]
                  · rw [if_neg hu]
                    by_cases hu1 : 0 < u + 1
                    · rw [if_pos hu1]
                      exact hx0anti q hq _ _ le_rfl (by omega)
                    · rw [if_neg hu1]
                      exact hx0anti q hq _ _ (by omega) (by omega)
                · have hkm : k ∈ Finset.Icc 1 S.N := by
                    unfold Model.predecessors at hk
                    exact (Finset.mem_filter.1 hk).1
                  rw [hOl, hOl]
                  by_cases hu : 0 < u
                  · rw [if_pos hu]
                    have h1 := hx0pred q hq k hk 1 le_rfl
                    by_cases hu1 : 0 < u - S.lead k
                    · rw [if_pos hu1]
                      exact h1.trans (hx0anti k hkm _ _ le_rfl (by omega))
                    · rw [if_neg hu1]
                      exact h1.trans (hx0anti k hkm _ _ (by omega) (by omega))
                  · rw [if_neg hu, if_neg (by omega)]
                    have h1 := hx0pred q hq k hk (1-u).toNat (by omega)
                    rwa [show (1-u).toNat + S.lead k = (1 - (u - S.lead k)).toNat by omega] at h1
              refine ⟨π, (hfe π).2 ⟨hmeasp, Filter.Eventually.of_forall hpf⟩, ?_⟩
              -- finite cost
              obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ k ∈ Finset.Icc 1 S.N, ∑ s ∈ Finset.range (m k + 2), |x0 k s| := ⟨_, rfl⟩
              have hCk : ∀ k ∈ Finset.Icc 1 S.N, ∀ s < m k + 2, |x0 k s| ≤ C := by
                intro k hk s hs
                rw [hC]
                refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ s ∈ Finset.range (m k + 2), |x0 k s|) (fun k _ => Finset.sum_nonneg fun s _ => abs_nonneg _) hk)
                exact Finset.single_le_sum (f := fun s => |x0 k s|) (fun s _ => abs_nonneg _) (Finset.mem_range.2 hs)
              have hZb : ∀ ω, (∀ n, 0 ≤ ω n) → ∀ n : ℕ, ∀ k ∈ Finset.Icc 1 S.N, |Z π ω (n+1) k| ≤ C + D ω (n+1) := by
                clear * - x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hD hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hZ hr hνs_prob hαlt hε hε0 h1mem hOl hmeasp C hC hCk
                intro ω hω n k hk
                have hD0 : 0 ≤ D ω (n+1) := by rw [hD]; exact Finset.sum_nonneg fun r _ => hω _
                rw [hZ, hOl]
                have : |if 0 < (((n+1 : ℕ):ℤ) - m k) then x0 k 1 else x0 k (1 - (((n+1:ℕ):ℤ) - m k)).toNat| ≤ C := by
                  split_ifs with hu
                  · exact hCk k hk 1 (by omega)
                  · exact hCk k hk _ (by omega)
                rw [abs_le] at this ⊢
                constructor <;> linarith [this.1, this.2]
              obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ k ∈ Finset.Icc 1 S.N, |w S.α k| + (S.p + S.H1) := ⟨_, rfl⟩
              have hW0 : 0 ≤ W := by
                rw [hW]; exact add_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _) hpH.le
              have hbb : ∀ ω, (∀ n, 0 ≤ ω n) → ∀ n : ℕ, b S.α (Z π ω (n+1)) ≤ W * (C + D ω (n+1)) + (S.p + S.H1) * Λ := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_upper hbl_cont hbl_convex hsucc1 hM1 hm1 w hb hr hνs_prob hαlt hε hε0 h1mem hmeasp hC hZb hW hW0
                intro ω hω n
                rw [hb, hW, add_mul (∑ k ∈ Finset.Icc 1 S.N, |w S.α k|), Finset.sum_mul, add_assoc]
                refine add_le_add ?_ ?_
                · refine Finset.sum_le_sum fun k hk => ?_
                  refine (le_abs_self _).trans ?_
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left (hZb ω hω n k hk) (abs_nonneg _)
                · rw [← mul_add]
                  refine mul_le_mul_of_nonneg_left ?_ hpH.le
                  exact (hbl_upper _).trans (by have := hZb ω hω n 1 h1mem; linarith)
              have hDint : ∀ t, Integrable (fun ω => D ω t) μ := by
                intro t
                simp only [hD]
                exact integrable_finsetSum _ fun r _ => hcoord_int _
              obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ∫ x, x ∂S.ν := ⟨_, rfl⟩
              have hDmean : ∀ n : ℕ, ∫ ω, D ω (n+1) ∂μ = n * lam := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hD hlead_int hlead_prob hμ hμprob hdemnn hcoord_int hcoord_mean hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hmeasp hC hW hW0 hlam
                intro n
                simp only [hD]
                rw [integral_finsetSum _ fun r _ => hcoord_int _]
                simp only [hcoord_mean, ← hlam]
                simp
              have hterm : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (S.α ^ n * b S.α (Z π ω (n+1))) ∂μ ≤
                  ENNReal.ofReal (S.α ^ n * ((W * C + (S.p + S.H1) * Λ) + W * lam * n)) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob μ hμ hμprob hdemnn Λ hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 Z b hr hνs_prob hαlt hε hε0 hbnn h1mem π hmeasp hpf C hC W hW hW0 hbb hDint hlam hDmean
                intro n
                have hint : Integrable (fun ω => S.α ^ n * (W * (C + D ω (n+1)) + (S.p + S.H1) * Λ)) μ :=
                  ((((integrable_const C).add (hDint (n+1))).const_mul W).add (integrable_const _)).const_mul _
                have hae : ∀ᵐ ω ∂μ, S.α ^ n * b S.α (Z π ω (n+1)) ≤ S.α ^ n * (W * (C + D ω (n+1)) + (S.p + S.H1) * Λ) := by
                  filter_upwards [hdemnn] with ω hω
                  exact mul_le_mul_of_nonneg_left (hbb ω hω n) (by positivity)
                have hae0 : 0 ≤ᵐ[μ] fun ω => S.α ^ n * (W * (C + D ω (n+1)) + (S.p + S.H1) * Λ) := by
                  filter_upwards [hae] with ω h
                  refine le_trans ?_ h
                  exact mul_nonneg (by positivity) (hbnn π ω (hpf ω) _)
                calc _ ≤ ∫⁻ ω, ENNReal.ofReal (S.α ^ n * (W * (C + D ω (n+1)) + (S.p + S.H1) * Λ)) ∂μ := by
                      refine lintegral_mono_ae ?_
                      filter_upwards [hae] with ω h
                      exact ENNReal.ofReal_le_ofReal h
                  _ = ENNReal.ofReal (∫ ω, S.α ^ n * (W * (C + D ω (n+1)) + (S.p + S.H1) * Λ) ∂μ) :=
                      (ofReal_integral_eq_lintegral_ofReal hint hae0).symm
                  _ = _ := by
                      clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hmeasp C hC W hW hW0 hDint hlam hDmean n hint hae hae0
                      congr 1
                      have e1 : Integrable (fun ω => W * (C + D ω (n+1))) μ := ((integrable_const C).add (hDint (n+1))).const_mul W
                      rw [integral_const_mul, integral_add e1 (integrable_const _), integral_const_mul, integral_add (integrable_const C) (hDint (n+1)), hDmean]
                      simp only [integral_const, probReal_univ, one_smul]
                      ring
              rw [hJ, lintegral_tsum fun n => (htm π hmeasp n).aemeasurable]
              refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
              have hsum : Summable (fun n : ℕ => S.α ^ n * ((W * C + (S.p + S.H1) * Λ) + W * lam * n)) := by
                have h1 := (summable_geometric_of_lt_one hα0.le hαlt).mul_right (W * C + (S.p + S.H1) * Λ)
                have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖S.α‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hα0]; exact hαlt)).mul_left (W * lam)
                refine (h1.add h2).congr fun n => ?_
                simp only [pow_one]; ring
              exact hsum.tsum_ofReal_ne_top
            -- lower semicontinuity
            have hlsc : ∀ (σ : ℕ → Policy) (π : Policy) (K : ENNReal), (∀ j, S.Feasible x0 (σ j)) → MeasurablePolicy π →
                (∀ᵐ ω ∂μ, ∀ t ≥ 1, ∀ k ∈ Finset.Icc 1 S.N, Filter.Tendsto (fun j => decision (σ j) ω k t) Filter.atTop (nhds (decision π ω k t))) →
                (∀ᶠ j in Filter.atTop, J S.α (σ j) ≤ K) → S.Feasible x0 π ∧ J S.α π ≤ K := by
              clear * - S x0 i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne O hO hfeasO hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 Z hZ b hb hJ hr hνs_prob hαlt hfe htm hε hε0 h1mem hlazy
              intro σ π K hσ hπm hlim hK
              have hOlim : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc 1 S.N, ∀ u, Filter.Tendsto (fun j => O (σ j) ω k u) Filter.atTop (nhds (O π ω k u)) := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy hπm hlim hK
                filter_upwards [hlim] with ω hω k hk u
                simp only [hO]
                by_cases hu : 0 < u
                · simp only [if_pos hu]
                  exact (hω _ (by omega) k hk).add tendsto_const_nhds
                · simp only [if_neg hu]
                  exact tendsto_const_nhds
              have hpfall : ∀ᵐ ω ∂μ, ∀ j, S.PathFeasible x0 (σ j) ω := by
                rw [ae_all_iff]
                exact fun j => ((hfe _).1 (hσ j)).2
              refine ⟨(hfe π).2 ⟨hπm, ?_⟩, ?_⟩
              · filter_upwards [hOlim, hpfall] with ω hω hpf
                rw [hfeasO]
                refine ⟨fun q hq u => ?_, fun q hq k hk u => ?_⟩
                · exact le_of_tendsto_of_tendsto' (hω q hq u) (hω q hq (u+1)) fun j => ((hfeasO _ _).1 (hpf j)).1 q hq u
                · have hkm : k ∈ Finset.Icc 1 S.N := by
                    unfold Model.predecessors at hk
                    exact (Finset.mem_filter.1 hk).1
                  exact le_of_tendsto_of_tendsto' (hω q hq u) (hω k hkm _) fun j => ((hfeasO _ _).1 (hpf j)).2 q hq k hk u
              · rw [hJ, lintegral_tsum fun n => (htm π hπm n).aemeasurable]
                refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
                rw [← lintegral_finsetSum _ fun i _ => htm π hπm i]
                have hptw : ∀ᵐ ω ∂μ, ∑ i ∈ Finset.range n, ENNReal.ofReal (S.α ^ i * b S.α (Z π ω (i+1))) =
                    Filter.liminf (fun j => ∑ i ∈ Finset.range n, ENNReal.ofReal (S.α ^ i * b S.α (Z (σ j) ω (i+1)))) Filter.atTop := by
                  clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 Z hZ hb hr hνs_prob hαlt hε hε0 h1mem hlazy σ π hπm hlim hK hOlim hpfall
                  filter_upwards [hOlim] with ω hω
                  symm
                  apply Filter.Tendsto.liminf_eq
                  refine tendsto_finsetSum _ fun i _ => ?_
                  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
                  refine Filter.Tendsto.const_mul _ ?_
                  have hZlim : ∀ k ∈ Finset.Icc 1 S.N, Filter.Tendsto (fun j => Z (σ j) ω (i+1) k) Filter.atTop (nhds (Z π ω (i+1) k)) := by
                    intro k hk
                    simp only [hZ]
                    exact (hω k hk _).sub tendsto_const_nhds
                  simp only [hb]
                  refine Filter.Tendsto.add (tendsto_finsetSum _ fun k hk => (hZlim k hk).const_mul _) ?_
                  exact ((hbl_cont.tendsto _).comp (hZlim 1 h1mem)).const_mul _
                rw [lintegral_congr_ae hptw]
                refine (lintegral_liminf_le fun j => Finset.measurable_sum _ fun i _ => htm (σ j) ((hfe _).1 (hσ j)).1 i).trans ?_
                refine Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
                filter_upwards [hK] with j hj
                refine le_trans (lintegral_mono fun ω => ?_) ((hJ _ _).symm.le.trans hj)
                exact ENNReal.sum_le_tsum _
            -- lattice
            obtain ⟨mx, hmx⟩ : ∃ mx : Policy → Policy → Policy, ∀ π σ k x j, mx π σ k x j = max (π k x j) (σ k x j) :=
              ⟨_, fun _ _ _ _ _ => rfl⟩
            obtain ⟨mn, hmn⟩ : ∃ mn : Policy → Policy → Policy, ∀ π σ k x j, mn π σ k x j = min (π k x j) (σ k x j) :=
              ⟨_, fun _ _ _ _ _ => rfl⟩
            have hOmx : ∀ π σ ω k u, O (mx π σ) ω k u = max (O π ω k u) (O σ ω k u) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy hmx
              intro π σ ω k u
              simp only [hO]
              by_cases hu : 0 < u
              · simp only [if_pos hu]
                unfold decision
                rw [hmx, max_add_add_right]
              · simp only [if_neg hu, max_self]
            have hOmn : ∀ π σ ω k u, O (mn π σ) ω k u = min (O π ω k u) (O σ ω k u) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy hmn
              intro π σ ω k u
              simp only [hO]
              by_cases hu : 0 < u
              · simp only [if_pos hu]
                unfold decision
                rw [hmn, min_add_add_right]
              · simp only [if_neg hu, min_self]
            have hlat : ∀ π σ, S.Feasible x0 π → S.Feasible x0 σ → S.Feasible x0 (mx π σ) ∧ S.Feasible x0 (mn π σ) ∧
                J S.α (mx π σ) + J S.α (mn π σ) = J S.α π + J S.α σ := by
              clear * - S x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hfeasO hlead_int hlead_prob hμ hμprob hdemnn bl hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w Z hZ b hb hJ hr hνs_prob hαlt hfe htm hε hε0 hbnn h1mem hlazy mx hmx mn hmn hOmx hOmn
              intro π σ hπ hσ
              have h1 : S.Feasible x0 (mx π σ) := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hfeasO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hfe hε hε0 h1mem hlazy hmx hOmx hπ hσ
                refine (hfe _).2 ⟨fun k j => ?_, ?_⟩
                · simp only [hmx]
                  exact (((hfe _).1 hπ).1 k j).max (((hfe _).1 hσ).1 k j)
                · filter_upwards [((hfe _).1 hπ).2, ((hfe _).1 hσ).2] with ω h1 h2
                  rw [hfeasO] at h1 h2 ⊢
                  simp only [hOmx]
                  exact ⟨fun q hq u => max_le_max (h1.1 q hq u) (h2.1 q hq u), fun q hq k hk u => max_le_max (h1.2 q hq k hk u) (h2.2 q hq k hk u)⟩
              have h2 : S.Feasible x0 (mn π σ) := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hfeasO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hfe hε hε0 h1mem hlazy hmn hOmn hπ hσ h1
                refine (hfe _).2 ⟨fun k j => ?_, ?_⟩
                · simp only [hmn]
                  exact (((hfe _).1 hπ).1 k j).min (((hfe _).1 hσ).1 k j)
                · filter_upwards [((hfe _).1 hπ).2, ((hfe _).1 hσ).2] with ω h1 h2
                  rw [hfeasO] at h1 h2 ⊢
                  simp only [hOmn]
                  exact ⟨fun q hq u => min_le_min (h1.1 q hq u) (h2.1 q hq u), fun q hq k hk u => min_le_min (h1.2 q hq k hk u) (h2.2 q hq k hk u)⟩
              refine ⟨h1, h2, ?_⟩
              have hm' : ∀ π, S.Feasible x0 π → Measurable (fun ω => ∑' n : ℕ, ENNReal.ofReal (S.α ^ n * b S.α (Z π ω (n+1)))) :=
                fun π hπ => Measurable.tsum (htm π ((hfe _).1 hπ).1)
              simp only [hJ]
              rw [← lintegral_add_left (hm' _ h1), ← lintegral_add_left (hm' _ hπ)]
              refine lintegral_congr_ae ?_
              filter_upwards [((hfe _).1 hπ).2, ((hfe _).1 hσ).2, ((hfe _).1 h1).2, ((hfe _).1 h2).2] with ω e1 e2 e3 e4
              rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
              refine tsum_congr fun n => ?_
              have hp : 0 ≤ S.α ^ n := by positivity
              rw [← ENNReal.ofReal_add (mul_nonneg hp (hbnn _ _ e3 _)) (mul_nonneg hp (hbnn _ _ e4 _)),
                ← ENNReal.ofReal_add (mul_nonneg hp (hbnn _ _ e1 _)) (mul_nonneg hp (hbnn _ _ e2 _)), ← mul_add, ← mul_add]
              congr 2
              have hZmx : ∀ k, Z (mx π σ) ω (n+1) k = max (Z π ω (n+1) k) (Z σ ω (n+1) k) := by
                intro k; simp only [hZ, hOmx, max_sub_sub_right]
              have hZmn : ∀ k, Z (mn π σ) ω (n+1) k = min (Z π ω (n+1) k) (Z σ ω (n+1) k) := by
                intro k; simp only [hZ, hOmn, min_sub_sub_right]
              have hbl2 : bl (Z (mx π σ) ω (n+1) 1) + bl (Z (mn π σ) ω (n+1) 1) = bl (Z π ω (n+1) 1) + bl (Z σ ω (n+1) 1) := by
                rw [hZmx, hZmn]
                rcases le_total (Z π ω (n+1) 1) (Z σ ω (n+1) 1) with h | h
                · rw [max_eq_right h, min_eq_left h, add_comm]
                · rw [max_eq_left h, min_eq_right h]
              have hs2 : ∑ k ∈ Finset.Icc 1 S.N, w S.α k * Z (mx π σ) ω (n+1) k + ∑ k ∈ Finset.Icc 1 S.N, w S.α k * Z (mn π σ) ω (n+1) k
                  = ∑ k ∈ Finset.Icc 1 S.N, w S.α k * Z π ω (n+1) k + ∑ k ∈ Finset.Icc 1 S.N, w S.α k * Z σ ω (n+1) k := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← mul_add, ← mul_add, hZmx, hZmn, max_add_min]
              simp only [hb]
              linear_combination hs2 + (S.p + S.H1) * hbl2
            -- minimising sequence
            obtain ⟨I, hI⟩ : ∃ I : ENNReal, I = ⨅ π : {π : Policy // S.Feasible x0 π}, J S.α π.1 := ⟨_, rfl⟩
            have hIle : ∀ σ, S.Feasible x0 σ → I ≤ J S.α σ := by
              intro σ hσ; rw [hI]; exact iInf_le (fun π : {π : Policy // S.Feasible x0 π} => J S.α π.1) ⟨σ, hσ⟩
            have hItop : I ≠ ⊤ := by
              obtain ⟨π, hπ, hπJ⟩ := hlazy
              exact ne_top_of_le_ne_top hπJ (hIle π hπ)
            obtain ⟨δ, hδ0, hδs⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero ℕ
            have hδtop : ∑' i, δ i ≠ ⊤ := (hδs.trans ENNReal.one_lt_top).ne
            have hseq : ∀ n, ∃ π : Policy, S.Feasible x0 π ∧ J S.α π ≤ I + δ n := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy I hI hItop δ hδ0 hδs hδtop
              intro n
              have : I < I + δ n := ENNReal.lt_add_right hItop (hδ0 n).ne'
              conv_lhs at this => rw [hI]
              rw [iInf_lt_iff] at this
              obtain ⟨π, hπ⟩ := this
              exact ⟨π.1, π.2, hπ.le⟩
            choose P hPf hPJ using hseq
            obtain ⟨B, hB⟩ : ∃ B : ℕ → ℕ → Policy, ∀ n j, B n j = Nat.rec (P n) (fun j q => mx q (P (n+j+1))) j := ⟨_, fun _ _ => rfl⟩
            have hB0 : ∀ n, B n 0 = P n := fun n => hB n 0
            have hBs : ∀ n j, B n (j+1) = mx (B n j) (P (n+j+1)) := fun n j => by rw [hB, hB]
            have hBf : ∀ n j, S.Feasible x0 (B n j) := by
              intro n j
              induction j with
              | zero => rw [hB0]; exact hPf n
              | succ j ih => rw [hBs]; exact (hlat _ _ ih (hPf _)).1
            have hBJ1 : ∀ n j, J S.α (B n j) ≤ I + ∑ i ∈ Finset.range (j+1), δ (i+n) := by
              clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 J hr hνs_prob hαlt hε hε0 h1mem hlazy mx mn hlat I hI hIle hItop δ hδs hδtop P hPf hPJ B hB0 hBs hBf
              intro n j
              induction j with
              | zero => rw [hB0]; simpa using hPJ n
              | succ j ih =>
                rw [hBs]
                obtain ⟨_, h2, h3⟩ := hlat _ _ (hBf n j) (hPf (n+j+1))
                have h4 : J S.α (mx (B n j) (P (n+j+1))) + I ≤ (I + ∑ i ∈ Finset.range (j+1+1), δ (i+n)) + I := by
                  calc _ ≤ J S.α (mx (B n j) (P (n+j+1))) + J S.α (mn (B n j) (P (n+j+1))) := by gcongr; exact hIle _ h2
                    _ = _ := h3
                    _ ≤ (I + ∑ i ∈ Finset.range (j+1), δ (i+n)) + (I + δ (n+j+1)) := add_le_add ih (hPJ _)
                    _ = _ := by
                      rw [Finset.sum_range_succ _ (j+1), show j + 1 + n = n + j + 1 by ring]; ring
                exact ENNReal.le_of_add_le_add_right hItop h4
            obtain ⟨E, hE⟩ : ∃ E : ℕ → ENNReal, ∀ n, E n = ∑' i, δ (i + n) := ⟨_, fun _ => rfl⟩
            have hElim : Filter.Tendsto E Filter.atTop (nhds 0) := by
              have := ENNReal.tendsto_sum_nat_add δ hδtop
              exact this.congr fun n => (hE n).symm
            have hEtop : ∀ n, E n ≠ ⊤ := by
              intro n
              rw [hE]
              exact ne_top_of_le_ne_top hδtop (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) δ)
            have hBJ : ∀ n j, J S.α (B n j) ≤ I + E n := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy hI hItop hδs hδtop hBJ1 hE hElim
              intro n j
              refine (hBJ1 n j).trans ?_
              rw [hE]
              gcongr
              exact ENNReal.sum_le_tsum _
            have hBmono : ∀ n ω k t, Monotone (fun j => decision (B n j) ω k t) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy hmx hI hItop hδs hδtop hBs hElim
              intro n ω k t
              refine monotone_nat_of_le_succ fun j => ?_
              rw [hBs]
              unfold decision
              rw [hmx]
              exact le_max_left _ _
            have hBcross : ∀ n j ω k t, decision (B (n+1) j) ω k t ≤ decision (B n (j+1)) ω k t := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy hmx hI hItop hδs hδtop hB0 hBs hElim
              intro n j ω k t
              induction j with
              | zero =>
                rw [hB0, hBs]
                unfold decision
                rw [hmx]
                exact le_max_right _ _
              | succ j ih =>
                rw [hBs (n+1) j, hBs n (j+1), show n + 1 + j + 1 = n + (j+1) + 1 by ring]
                unfold decision at ih ⊢
                rw [hmx, hmx]
                exact max_le_max ih le_rfl
            have hBlim : ∀ n, ∀ᵐ ω ∂μ, ∀ t ≥ 1, ∀ k ∈ Finset.Icc 1 S.N, ∃ l, Filter.Tendsto (fun j => decision (B n j) ω k t) Filter.atTop (nhds l) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hOpos hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hZ hJ hZTF hZmeas hbcoer hr hνs_prob hαlt hfe ε hε hε0 h1mem hlazy I hI hItop hδs hδtop B hBf E hElim hEtop hBJ hBmono
              intro n
              have key : ∀ t ≥ 1, ∀ k ∈ Finset.Icc 1 S.N, ∀ᵐ ω ∂μ, ∃ l, Filter.Tendsto (fun j => decision (B n j) ω k t) Filter.atTop (nhds l) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hOpos hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hZ hJ hZTF hZmeas hbcoer hr hνs_prob hαlt hfe ε hε hε0 h1mem hlazy I hI hItop hδs hδtop B hBf E hElim hEtop hBJ hBmono n
                intro t ht k hk
                obtain ⟨n', hn'⟩ : ∃ n', t + m k = n' + 1 := ⟨t + m k - 1, by omega⟩
                obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = S.α ^ n' * ε := ⟨_, rfl⟩
                have hcc0 : 0 < cc := by rw [hcc]; positivity
                have hfm : ∀ j, Measurable (fun ω => ENNReal.ofReal (cc * |Z (B n j) ω (n'+1) k|)) := by
                  intro j
                  have hz := hZmeas (B n j) ((hfe _).1 (hBf n j)).1 (n'+1) k
                  exact ((continuous_abs.measurable.comp hz).const_mul cc).ennreal_ofReal
                have hfb : ∀ j, ∫⁻ ω, ENNReal.ofReal (cc * |Z (B n j) ω (n'+1) k|) ∂μ ≤ I + E n := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 Z hJ hZTF hbcoer hr hνs_prob hαlt hfe hε hε0 h1mem hlazy hI hItop hδs hδtop B hBf hElim hBJ n ht k hk n' hn' hcc hcc0
                  intro j
                  refine le_trans (lintegral_mono_ae ?_) ((hJ _ _).symm.le.trans (hBJ n j))
                  filter_upwards [((hfe _).1 (hBf n j)).2] with ω hω
                  refine le_trans ?_ (ENNReal.le_tsum n')
                  refine ENNReal.ofReal_le_ofReal ?_
                  rw [hcc, mul_assoc]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  refine le_trans ?_ (hbcoer _ _ hε _ (hZTF _ ω hω _))
                  refine mul_le_mul_of_nonneg_left ?_ hε0.le
                  exact Finset.single_le_sum (f := fun k => |Z (B n j) ω (n'+1) k|) (fun k _ => abs_nonneg _) hk
                have hli : ∫⁻ ω, Filter.liminf (fun j => ENNReal.ofReal (cc * |Z (B n j) ω (n'+1) k|)) Filter.atTop ∂μ ≠ ⊤ := by
                  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hItop, hEtop n⟩) ((lintegral_liminf_le hfm).trans ?_)
                  exact Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hfb)
                filter_upwards [ae_lt_top (Measurable.liminf hfm) hli] with ω hω
                rcases tendsto_atTop_of_monotone (hBmono n ω k t) with h | h
                · exfalso
                  refine hω.ne ?_
                  apply Filter.Tendsto.liminf_eq
                  refine ENNReal.tendsto_ofReal_atTop.comp ?_
                  refine Filter.Tendsto.const_mul_atTop hcc0 ?_
                  refine Filter.tendsto_abs_atTop_atTop.comp ?_
                  have hZe : ∀ j, Z (B n j) ω (n'+1) k = decision (B n j) ω k t + (D ω t - D ω (n'+1)) := by
                    intro j
                    rw [hZ, show (((n'+1:ℕ):ℤ) - m k) = (t:ℤ) by omega, hOpos _ _ _ _ ht]
                    ring
                  simp only [hZe]
                  exact Filter.tendsto_atTop_add_const_right _ _ h
                · exact h
              rw [ae_all_iff]; intro t
              by_cases ht : t ≥ 1
              · have := (Finset.eventually_all (Finset.Icc 1 S.N) (l := ae μ) (p := fun k ω => ∃ l, Filter.Tendsto (fun j => decision (B n j) ω k t) Filter.atTop (nhds l))).2 (key t ht)
                filter_upwards [this] with ω hω _ k hk
                exact hω k hk
              · exact Filter.Eventually.of_forall fun ω h => absurd h ht
            obtain ⟨C, hC⟩ : ∃ C : ℕ → Policy, ∀ n k x j, C n k x j = ⨆ i, B n i k x j := ⟨_, fun _ _ _ _ => rfl⟩
            have hCm : ∀ n, MeasurablePolicy (C n) := by
              intro n k j
              simp only [hC]
              exact Measurable.iSup fun i => ((hfe _).1 (hBf n i)).1 k j
            have hClim : ∀ n, ∀ᵐ ω ∂μ, ∀ t ≥ 1, ∀ k ∈ Finset.Icc 1 S.N, Filter.Tendsto (fun j => decision (B n j) ω k t) Filter.atTop (nhds (decision (C n) ω k t)) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy hI hItop hδs hδtop hElim hBmono hBlim C hC
              intro n
              filter_upwards [hBlim n] with ω hω t ht k hk
              obtain ⟨l, hl⟩ := hω t ht k hk
              have h1 := (isLUB_of_tendsto_atTop (hBmono n ω k t) hl).ciSup_eq
              have h2 : decision (C n) ω k t = l := by
                rw [← h1]; unfold decision; rw [hC]
              rw [h2]; exact hl
            have hCfJ : ∀ n, S.Feasible x0 (C n) ∧ J S.α (C n) ≤ I + E n := fun n =>
              hlsc (B n) (C n) (I + E n) (hBf n) (hCm n) (hClim n) (Filter.Eventually.of_forall (hBJ n))
            obtain ⟨R, hR⟩ : ∃ R : Policy, ∀ k x j, R k x j = ⨅ n, C n k x j := ⟨_, fun _ _ _ => rfl⟩
            have hRm : MeasurablePolicy R := by
              intro k j
              simp only [hR]
              exact Measurable.iInf fun n => hCm n k j
            have hRlim : ∀ᵐ ω ∂μ, ∀ t ≥ 1, ∀ k ∈ Finset.Icc 1 S.N, Filter.Tendsto (fun n => decision (C n) ω k t) Filter.atTop (nhds (decision R ω k t)) := by
              clear * - x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D O hO hOpos hfeasO hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hfe hε hε0 h1mem hlazy hI hItop hδs hδtop hElim hBcross C hClim hCfJ R hR hRm
              have h1 := (ae_all_iff (μ := μ)).2 hClim
              have h2 := (ae_all_iff (μ := μ)).2 fun n => ((hfe _).1 (hCfJ n).1).2
              filter_upwards [h1, h2] with ω h1 h2 t ht k hk
              have hanti : Antitone (fun n => decision (C n) ω k t) := by
                refine antitone_nat_of_succ_le fun n => ?_
                exact le_of_tendsto_of_tendsto' (h1 (n+1) t ht k hk) ((Filter.tendsto_add_atTop_iff_nat 1).2 (h1 n t ht k hk)) fun j => hBcross n j ω k t
              have hlow : ∀ n, x0 k 1 - D ω t ≤ decision (C n) ω k t := by
                clear * - x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne O hO hOpos hfeasO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy hI hItop hδs hδtop hElim C hRm h1 h2 ω t ht k hk hanti
                intro n
                have hf := ((hfeasO _ _).1 (h2 n)).1 k hk
                have h3 : ∀ t : ℕ, O (C n) ω k 0 ≤ O (C n) ω k t := by
                  intro t
                  induction t with
                  | zero => simp
                  | succ t ih => exact ih.trans (by have := hf t; push_cast; exact this)
                have h4 := h3 t
                rw [hOpos _ _ _ _ ht] at h4
                have h5 : O (C n) ω k 0 = x0 k 1 := by rw [hO]; simp
                linarith
              rcases tendsto_atTop_of_antitone hanti with h | ⟨l, hl⟩
              · exfalso
                obtain ⟨n, hn⟩ := (h.eventually (Filter.eventually_lt_atBot (x0 k 1 - D ω t))).exists
                exact absurd (hlow n) (not_le.2 hn)
              · have e1 := (isGLB_of_tendsto_atTop hanti hl).ciInf_eq
                have e2 : decision R ω k t = l := by
                  rw [← e1]; unfold decision; rw [hR]
                rw [e2]; exact hl
            have hfin : ∀ N, S.Feasible x0 R ∧ J S.α R ≤ I + E N := by
              clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hαlt hε hε0 h1mem hlazy hlsc I hI hItop δ hδs hδtop E hE hElim C hCfJ R hRm hRlim
              intro N
              refine hlsc C R (I + E N) (fun n => (hCfJ n).1) hRm hRlim ?_
              filter_upwards [Filter.eventually_ge_atTop N] with n hn
              refine (hCfJ n).2.trans ?_
              gcongr
              rw [hE, hE]
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
              have := ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective d) (fun i => δ (i + N))
              refine le_trans (le_of_eq ?_) this
              refine tsum_congr fun i => ?_
              congr 1; ring
            have hRI : J S.α R ≤ I := by
              have h1 : Filter.Tendsto (fun N => I + E N) Filter.atTop (nhds (I + 0)) := tendsto_const_nhds.add hElim
              rw [add_zero] at h1
              exact ge_of_tendsto' h1 fun N => (hfin N).2
            exact ⟨R, (hfin 0).1, ne_top_of_le_ne_top hItop hRI, fun σ hσ => hRI.trans (hIle σ hσ)⟩
          have hA : ∃ (ρ : ℝ → ℝ) (ρ1 : ℝ), Filter.Tendsto (fun β => (1 - β) * ρ β) (nhdsWithin 1 (Set.Iio 1)) (nhds ρ1) ∧
              ∀ β, 0 < β → β < 1 → ∀ ε, Coer β ε → ∀ π, S.Feasible x0 π → J β π ≠ ⊤ →
                positiveTotal (atDiscount S β) π ≠ ⊤ ∧
                (atDiscount S β).cost π = ((β ^ S.lead 1 * (J β π).toReal + ρ β : ℝ) : EReal) := by
            clear * - S x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hD hO hOpos hlead_int hlead_prob μ hμ hμprob hdemnn hcoord_int hcoord_mean bl hbl Λ hΛ hlead_nn hbl_anti hbl_nonneg hΛ0 hbl_upper hbl_cont hbl_convex m hsucc1 hM1 hm1 hMs w hw Z hZ b hb J hJ hZTF hZmeas hCoer hcoer hbcoer hr hνs_prob
            obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ∫ x, x ∂S.ν := ⟨_, rfl⟩
            obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ → ℕ → ℝ, ∀ β k, R0 β k =
                ∑ n ∈ Finset.range (m k), β ^ n * (x0 k (m k - n) - n * lam) := ⟨_, fun _ _ => rfl⟩
            obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ∀ β, ρ β = ∑ k ∈ Finset.Icc 1 S.N,
                (β ^ S.lead k * S.h k * (m k * lam) * (1 - β)⁻¹ - β ^ S.lead 1 * w β k * R0 β k) := ⟨_, fun _ => rfl⟩
            refine ⟨ρ, ∑ k ∈ Finset.Icc 1 S.N, S.h k * (m k * lam), ?_, ?_⟩
            · have hc : Filter.Tendsto (fun β : ℝ => ∑ k ∈ Finset.Icc 1 S.N,
                  (β ^ S.lead k * S.h k * (m k * lam) - (1 - β) * (β ^ S.lead 1 * w β k * R0 β k)))
                  (nhds 1) (nhds (∑ k ∈ Finset.Icc 1 S.N, S.h k * (m k * lam))) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 w hw hcoer hr hνs_prob lam hlam R0 hR0
                refine tendsto_finsetSum _ fun k _ => ?_
                have hca : ContinuousAt (fun β : ℝ => β ^ S.lead k * S.h k * (m k * lam) - (1 - β) * (β ^ S.lead 1 * w β k * R0 β k)) 1 := by
                  simp only [hw, hR0]
                  have : ContinuousAt (fun β : ℝ => (β ^ S.M (S.succ k))⁻¹) 1 :=
                    ContinuousAt.inv₀ (by fun_prop) (by simp)
                  fun_prop
                have := hca.tendsto
                simpa using this
              refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
              filter_upwards [self_mem_nhdsWithin] with β hβ
              have hβ' : (1 - β) ≠ 0 := by
                have : β < 1 := hβ
                linarith
              rw [hρ, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              field_simp
            · intro β hβ0 hβ1 ε hC π hπ hJf
              have hβ1' : 1 - β ≠ 0 := by linarith
              have hε : 0 < ε := ((hCoer β ε).1 hC).1
              obtain ⟨hπm, hπf⟩ := hπ
              rw [← hμ] at hπf
              have hZm := hZmeas π hπm
              have hbm : ∀ τ, Measurable (fun ω => b β (Z π ω τ)) := by
                intro τ
                simp only [hb]
                exact (Finset.measurable_sum _ fun k _ => (hZm τ k).const_mul _).add
                  ((hbl_cont.measurable.comp (hZm τ 1)).const_mul _)
              have hbz : ∀ᵐ ω ∂μ, ∀ τ, ε * ∑ k ∈ Finset.Icc 1 S.N, |Z π ω τ k| ≤ b β (Z π ω τ) := by
                filter_upwards [hπf] with ω hf τ
                exact hbcoer β ε hC _ (hZTF π ω hf τ)
              have hbnn : ∀ᵐ ω ∂μ, ∀ τ, 0 ≤ b β (Z π ω τ) := by
                filter_upwards [hbz] with ω h τ
                refine le_trans ?_ (h τ)
                exact mul_nonneg hε.le (Finset.sum_nonneg fun k _ => abs_nonneg _)
              have hJsum : J β π = ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (β ^ n * b β (Z π ω (n+1))) ∂μ := by
                rw [hJ, lintegral_tsum]
                intro n
                exact (((hbm (n+1)).const_mul _).ennreal_ofReal).aemeasurable
              have hterm : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (β ^ n * b β (Z π ω (n+1))) ∂μ ≠ ⊤ := by
                intro n
                rw [hJsum] at hJf
                exact ENNReal.ne_top_of_tsum_ne_top hJf n
              have hBnn : ∀ n : ℕ, 0 ≤ᵐ[μ] (fun ω => β ^ n * b β (Z π ω (n+1))) := by
                intro n
                filter_upwards [hbnn] with ω h
                exact mul_nonneg (by positivity) (h _)
              have hBint : ∀ n : ℕ, Integrable (fun ω => β ^ n * b β (Z π ω (n+1))) μ := by
                intro n
                refine ⟨((hbm (n+1)).const_mul _).aestronglyMeasurable, ?_⟩
                rw [hasFiniteIntegral_iff_ofReal (hBnn n)]
                exact lt_top_iff_ne_top.2 (hterm n)
              have hBe : ∀ n : ℕ, ∫ ω, β ^ n * b β (Z π ω (n+1)) ∂μ = (∫⁻ ω, ENNReal.ofReal (β ^ n * b β (Z π ω (n+1))) ∂μ).toReal := by
                intro n
                exact integral_eq_lintegral_of_nonneg_ae (hBnn n) (hBint n).aestronglyMeasurable
              have hJreal : (J β π).toReal = ∑' n : ℕ, ∫ ω, β ^ n * b β (Z π ω (n+1)) ∂μ := by
                rw [hJsum, ENNReal.tsum_toReal_eq hterm]
                simp only [hBe]
              have hBsum : Summable (fun n : ℕ => ∫ ω, β ^ n * b β (Z π ω (n+1)) ∂μ) := by
                simp only [hBe]
                refine ENNReal.summable_toReal ?_
                rw [← hJsum]; exact hJf
              have hbint : ∀ n : ℕ, Integrable (fun ω => b β (Z π ω (n+1))) μ := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hlam β hβ0 hβ1 hC hJf hβ1' hε hπm hπf hbz hbnn hJsum hBint hJreal hBsum
                intro n
                have := (hBint n).const_mul ((β^n)⁻¹)
                refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
                have : β ^ n ≠ 0 := by positivity
                simp only
                field_simp
              have hZint : ∀ n : ℕ, ∀ k ∈ Finset.Icc 1 S.N, Integrable (fun ω => Z π ω (n+1) k) μ := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 Z hcoer hr hνs_prob hlam hβ0 hβ1 ε hC π hJf hβ1' hε hπm hπf hZm hbz hbnn hJsum hJreal hBsum hbint
                intro n k hk
                refine Integrable.mono' ((hbint n).const_mul ε⁻¹) (hZm _ _).aestronglyMeasurable ?_
                filter_upwards [hbz] with ω h
                have h1 := h (n+1)
                have h2 : |Z π ω (n+1) k| ≤ ∑ k ∈ Finset.Icc 1 S.N, |Z π ω (n+1) k| :=
                  Finset.single_le_sum (f := fun k => |Z π ω (n+1) k|) (fun _ _ => abs_nonneg _) hk
                rw [Real.norm_eq_abs, ← mul_le_mul_iff_right₀ hε, mul_inv_cancel_left₀ hε.ne']
                exact (mul_le_mul_of_nonneg_left h2 hε.le).trans h1
              -- absolute sums
              have hZabs : ∀ k ∈ Finset.Icc 1 S.N, Summable (fun n : ℕ => β ^ n * ∫ ω, |Z π ω (n+1) k| ∂μ) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 Z b hcoer hr hνs_prob hlam β hβ0 hβ1 ε hC π hJf hβ1' hε hπm hπf hbz hbnn hJsum hBint hJreal hBsum hZint
                intro k hk
                refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)) (fun n => ?_) (hBsum.mul_left ε⁻¹)
                rw [← integral_const_mul, ← integral_const_mul]
                refine integral_mono_ae ((hZint n k hk).abs.const_mul _) ((hBint n).const_mul _) ?_
                filter_upwards [hbz] with ω h
                have h1 := h (n+1)
                have h2 : |Z π ω (n+1) k| ≤ ∑ k ∈ Finset.Icc 1 S.N, |Z π ω (n+1) k| :=
                  Finset.single_le_sum (f := fun k => |Z π ω (n+1) k|) (fun _ _ => abs_nonneg _) hk
                have h3 : |Z π ω (n+1) k| ≤ ε⁻¹ * b β (Z π ω (n+1)) := by
                  rw [← mul_le_mul_iff_right₀ hε, mul_inv_cancel_left₀ hε.ne']
                  exact (mul_le_mul_of_nonneg_left h2 hε.le).trans h1
                have h4 : (0:ℝ) ≤ β ^ n := by positivity
                calc β ^ n * |Z π ω (n+1) k| ≤ β ^ n * (ε⁻¹ * b β (Z π ω (n+1))) := mul_le_mul_of_nonneg_left h3 h4
                  _ = _ := by ring
              have h1mem : (1:ℕ) ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨le_rfl, hN1⟩
              have hblint : ∀ n : ℕ, Integrable (fun ω => bl (Z π ω (n+1) 1)) μ := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn Λ hΛ hlead_nn hbl_anti hbl_nonneg hΛ0 hbl_upper hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hlam hβ0 hβ1 hC hJf hβ1' hε hπm hπf hZm hbz hbnn hJsum hJreal hBsum hZint h1mem
                intro n
                refine Integrable.mono' ((hZint n 1 h1mem).abs.add (integrable_const Λ)) (hbl_cont.measurable.comp (hZm _ _)).aestronglyMeasurable ?_
                refine Filter.Eventually.of_forall fun ω => ?_
                rw [Real.norm_eq_abs, abs_of_nonneg (hbl_nonneg _)]
                exact hbl_upper _
              have hblsum : Summable (fun n : ℕ => β ^ n * ∫ ω, bl (Z π ω (n+1) 1) ∂μ) := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn Λ hΛ hlead_nn hbl_anti hbl_nonneg hΛ0 hbl_upper hbl_cont hbl_convex hsucc1 hM1 hm1 Z hcoer hr hνs_prob hlam hβ0 hβ1 hC π hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum hZint hZabs h1mem hblint
                refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (integral_nonneg fun _ => hbl_nonneg _)) (fun n => ?_) ((hZabs 1 h1mem).add ((summable_geometric_of_lt_one hβ0.le hβ1).mul_right Λ))
                rw [← mul_add]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have : ∫ ω, (|Z π ω (n+1) 1| + Λ) ∂μ = ∫ ω, |Z π ω (n+1) 1| ∂μ + Λ := by
                  rw [integral_add (hZint n 1 h1mem).abs (integrable_const Λ)]; simp
                rw [← this]
                exact integral_mono (hblint n) ((hZint n 1 h1mem).abs.add (integrable_const Λ)) fun ω => hbl_upper _
              have hZsum : ∀ k ∈ Finset.Icc 1 S.N, Summable (fun n : ℕ => β ^ n * ∫ ω, Z π ω (n+1) k ∂μ) := by
                intro k hk
                refine Summable.of_norm_bounded (hZabs k hk) fun n => ?_
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ β^n)]
                exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
              have hbexp : ∀ n : ℕ, ∫ ω, β ^ n * b β (Z π ω (n+1)) ∂μ =
                  ∑ k ∈ Finset.Icc 1 S.N, w β k * (β ^ n * ∫ ω, Z π ω (n+1) k ∂μ) + (S.p + S.H1) * (β ^ n * ∫ ω, bl (Z π ω (n+1) 1) ∂μ) := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hb hcoer hr hνs_prob hlam hβ0 hβ1 hC hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum hZint h1mem hblint hblsum
                intro n
                simp only [hb]
                rw [integral_const_mul, integral_add (integrable_finsetSum _ fun k hk => (hZint n k hk).const_mul _) ((hblint n).const_mul _),
                  integral_finsetSum _ fun k hk => (hZint n k hk).const_mul _, integral_const_mul, mul_add, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun k _ => ?_
                  rw [integral_const_mul]; ring
                · ring
              -- decisions in aligned coordinates
              obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → (ℕ → ℝ) → ℝ, ∀ k n ω, E k n ω = ∑ r ∈ Finset.Ico (n+1) (n+1+m k), ω (r-1) := ⟨_, fun _ _ _ => rfl⟩
              have hEint : ∀ k n, Integrable (E k n) μ := by
                intro k n
                have : E k n = fun ω => ∑ r ∈ Finset.Ico (n+1) (n+1+m k), ω (r-1) := funext fun ω => hE k n ω
                rw [this]
                exact integrable_finsetSum _ fun r _ => hcoord_int _
              have hEmean : ∀ k n, ∫ ω, E k n ω ∂μ = m k * lam := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hcoord_int hcoord_mean hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hlam hβ0 hβ1 hC hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum hE
                intro k n
                simp only [hE]
                rw [integral_finsetSum _ fun r _ => hcoord_int _]
                simp only [hcoord_mean, ← hlam]
                simp
              have hEabs : ∀ k n, ∫ ω, |E k n ω| ∂μ = m k * lam := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hlam hβ0 hβ1 hC hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum hE hEmean
                intro k n
                rw [← hEmean k n]
                refine integral_congr_ae ?_
                filter_upwards [hdemnn] with ω h
                rw [abs_of_nonneg]
                rw [hE]
                exact Finset.sum_nonneg fun r _ => h _
              have hdec : ∀ ω k n, decision π ω k (n+1) = Z π ω ((n + m k) + 1) k + E k n ω := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hD hOpos hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hZ hcoer hr hνs_prob hlam hβ0 hβ1 hC π hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum hE
                intro ω k n
                have h1 := hOpos π ω k (n+1) (by omega)
                rw [hZ, hE]
                have e : (((n + m k) + 1 : ℕ) : ℤ) - m k = ((n+1 : ℕ) : ℤ) := by push_cast; ring
                rw [e, h1, hD, hD, show n + m k + 1 = n + 1 + m k by ring,
                  ← Finset.sum_Ico_consecutive (fun r => ω (r-1)) (show 1 ≤ n+1 by omega) (show n+1 ≤ n+1+m k by omega)]
                ring
              have hbe : ∀ k ∈ Finset.Icc 1 S.N, β ^ S.lead k * S.h k = β ^ S.lead 1 * w β k * β ^ m k := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hMs hw hcoer hr hνs_prob hlam β hβ0 hβ1 hC hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum
                intro k hk
                have h1 := hMs k hk
                rw [hw]
                have h2 : β ^ S.M (S.succ k) ≠ 0 := by positivity
                have h3 : β ^ S.M (S.succ k) * β ^ S.lead k = β ^ m k * β ^ S.lead 1 := by
                  rw [← pow_add, ← pow_add, h1]
                field_simp
                linear_combination S.h k * h3
              obtain ⟨c, hc⟩ : ∃ c : ℕ → (ℕ → ℝ) → ℝ, ∀ n ω, c n ω = β ^ n * (atDiscount S β).periodCost π ω (n+1) := ⟨_, fun _ _ => rfl⟩
              have hcform : ∀ n ω, c n ω = ∑ k ∈ Finset.Icc 1 S.N, (β ^ S.lead k * S.h k) * (β ^ n * (Z π ω ((n + m k) + 1) k + E k n ω))
                  + β ^ S.lead 1 * (S.p + S.H1) * (β ^ n * bl (Z π ω (n+1) 1)) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hbl hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 Z hcoer hr hνs_prob hlam β hβ0 hβ1 hC π hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum hE hdec hc
                intro n ω
                have e : (atDiscount S β).periodCost π ω (n+1) =
                    (∑ k ∈ Finset.Icc 1 S.N, β ^ S.lead k * S.h k * decision π ω k (n+1)) +
                      β ^ S.lead 1 * (S.p + S.H1) * ∫ x, max (x - decision π ω 1 (n+1)) 0 ∂S.leadDemandLaw := rfl
                rw [hc, e, ← hbl]
                have e1 : decision π ω 1 (n+1) = Z π ω (n+1) 1 := by
                  rw [hdec, hE, hm1]; simp
                rw [e1, mul_add, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun k _ => ?_
                  rw [hdec]; ring
                · ring
              have hcint : ∀ n, Integrable (c n) μ := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hcoer hr hνs_prob hlam hβ0 hβ1 hC hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum hZint h1mem hblint hblsum hEint c hcform
                intro n
                have : c n = fun ω => _ := funext (hcform n)
                rw [this]
                refine (integrable_finsetSum _ fun k hk => ?_).add (((hblint n).const_mul _).const_mul _)
                exact ((((hZint (n + m k) k hk).add (hEint k n))).const_mul _).const_mul _
              have hshift : ∀ k ∈ Finset.Icc 1 S.N, ∀ u : ℕ → ℝ, Summable (fun n => β ^ n * u n) → Summable (fun n => β ^ n * u (n + m k)) := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hcoer hr hνs_prob hlam β hβ0 hβ1 hC hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum
                intro k _ u hu
                have h1 := ((summable_nat_add_iff (m k)).2 hu).mul_left ((β ^ m k)⁻¹)
                refine h1.congr fun n => ?_
                have : β ^ m k ≠ 0 := by positivity
                rw [pow_add]; field_simp
              have hgeo : ∀ a : ℝ, Summable (fun n : ℕ => β ^ n * a) := fun a =>
                (summable_geometric_of_lt_one hβ0.le hβ1).mul_right a
              have hcabs : Summable (fun n => ∫ ω, |c n ω| ∂μ) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn bl hΛ hlead_nn hbl_anti hbl_nonneg hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hcoer hr hνs_prob lam hlam β hβ0 hβ1 hC π hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum hZint hZabs h1mem hblint hblsum E hEint hEabs hcform hcint hshift hgeo
                have hs : Summable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 S.N, |β ^ S.lead k * S.h k| *
                    (β ^ n * ∫ ω, |Z π ω ((n + m k) + 1) k| ∂μ + β ^ n * (m k * lam))
                    + β ^ S.lead 1 * (S.p + S.H1) * (β ^ n * ∫ ω, bl (Z π ω (n+1) 1) ∂μ)) := by
                  refine (summable_sum fun k hk => ?_).add (hblsum.mul_left _)
                  exact ((hshift k hk (fun n => ∫ ω, |Z π ω (n + 1) k| ∂μ) (hZabs k hk)).add (hgeo _)).mul_left _
                refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hs
                have hI : Integrable (fun ω => ∑ k ∈ Finset.Icc 1 S.N, |β ^ S.lead k * S.h k| * (β ^ n * |Z π ω ((n + m k) + 1) k| + β ^ n * |E k n ω|)
                    + β ^ S.lead 1 * (S.p + S.H1) * (β ^ n * bl (Z π ω (n+1) 1))) μ := by
                  refine (integrable_finsetSum _ fun k hk => ?_).add (((hblint n).const_mul _).const_mul _)
                  exact (((hZint (n + m k) k hk).abs.const_mul _).add ((hEint k n).abs.const_mul _)).const_mul _
                have heq : ∫ ω, (∑ k ∈ Finset.Icc 1 S.N, |β ^ S.lead k * S.h k| * (β ^ n * |Z π ω ((n + m k) + 1) k| + β ^ n * |E k n ω|)
                    + β ^ S.lead 1 * (S.p + S.H1) * (β ^ n * bl (Z π ω (n+1) 1))) ∂μ =
                    ∑ k ∈ Finset.Icc 1 S.N, |β ^ S.lead k * S.h k| *
                    (β ^ n * ∫ ω, |Z π ω ((n + m k) + 1) k| ∂μ + β ^ n * (m k * lam))
                    + β ^ S.lead 1 * (S.p + S.H1) * (β ^ n * ∫ ω, bl (Z π ω (n+1) 1) ∂μ) := by
                  clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hcoer hr hνs_prob hlam β hβ0 hβ1 hC π hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum hZint h1mem hblint hblsum E hEint hEabs hs n hI
                  have hik : ∀ k ∈ Finset.Icc 1 S.N, Integrable (fun ω => |β ^ S.lead k * S.h k| * (β ^ n * |Z π ω ((n + m k) + 1) k| + β ^ n * |E k n ω|)) μ :=
                    fun k hk => (((hZint (n + m k) k hk).abs.const_mul _).add ((hEint k n).abs.const_mul _)).const_mul _
                  rw [integral_add (integrable_finsetSum _ hik) (((hblint n).const_mul _).const_mul _),
                    integral_finsetSum _ hik]
                  congr 1
                  · refine Finset.sum_congr rfl fun k hk => ?_
                    rw [integral_const_mul, integral_add ((hZint (n + m k) k hk).abs.const_mul _) ((hEint k n).abs.const_mul _), integral_const_mul, integral_const_mul, hEabs]
                  · rw [integral_const_mul, integral_const_mul]
                rw [← heq]
                refine integral_mono (hcint n).abs hI fun ω => ?_
                simp only
                rw [hcform]
                have hbn : (0:ℝ) ≤ β ^ n := by positivity
                refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)) ?_)
                · rw [abs_mul (β ^ S.lead k * S.h k), abs_mul (β ^ n), abs_of_nonneg hbn, ← mul_add]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) hbn) (abs_nonneg _)
                · rw [abs_of_nonneg]
                  exact mul_nonneg (mul_nonneg (by positivity) hpH.le) (mul_nonneg hbn (hbl_nonneg _))
              -- positive and negative parts
              have hpart : ∀ v : ℕ → (ℕ → ℝ) → ℝ, (∀ n, Integrable (v n) μ) → (∀ n ω, |v n ω| ≤ |c n ω|) →
                  Summable (fun n => ∫ ω, max (v n ω) 0 ∂μ) ∧ ∫⁻ ω, ∑' n, ENNReal.ofReal (v n ω) ∂μ = ENNReal.ofReal (∑' n, ∫ ω, max (v n ω) 0 ∂μ) := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hlam hβ0 hβ1 hC hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum hcint hcabs
                intro v hv hvc
                have hs : Summable (fun n => ∫ ω, max (v n ω) 0 ∂μ) := by
                  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => le_max_right _ _) (fun n => ?_) hcabs
                  refine integral_mono (hv n).pos_part (hcint n).abs fun ω => ?_
                  exact max_le ((le_abs_self _).trans (hvc n ω)) (abs_nonneg _)
                refine ⟨hs, ?_⟩
                have hvnn : ∀ n, 0 ≤ ∫ ω, max (v n ω) 0 ∂μ := fun n => integral_nonneg fun _ => le_max_right _ _
                rw [lintegral_tsum fun n => (hv n).aemeasurable.ennreal_ofReal,
                  ENNReal.ofReal_tsum_of_nonneg hvnn hs]
                refine tsum_congr fun n => ?_
                have hvp : Integrable (fun ω => max (v n ω) 0) μ := (hv n).pos_part
                rw [ofReal_integral_eq_lintegral_ofReal hvp (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
                refine lintegral_congr fun ω => ?_
                rcases le_total 0 (v n ω) with h | h
                · rw [max_eq_left h]
                · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
              obtain ⟨hps, hpe⟩ := hpart c hcint (fun _ _ => le_rfl)
              obtain ⟨hns, hne⟩ := hpart (fun n ω => - c n ω) (fun n => (hcint n).neg) (fun n ω => by rw [abs_neg])
              have hpt : positiveTotal (atDiscount S β) π = ∫⁻ ω, ∑' n, ENNReal.ofReal (c n ω) ∂μ := by
                rw [hμ]; simp only [hc]; rfl
              have hcost : (atDiscount S β).cost π = ((∫⁻ ω, ∑' n, ENNReal.ofReal (c n ω) ∂μ : ENNReal) : EReal) - ((∫⁻ ω, ∑' n, ENNReal.ofReal (- c n ω) ∂μ : ENNReal) : EReal) := by
                rw [hμ]; simp only [hc]; rfl
              refine ⟨by rw [hpt, hpe]; exact ENNReal.ofReal_ne_top, ?_⟩
              rw [hcost, hpe, hne]
              have hP0 : 0 ≤ ∑' n, ∫ ω, max (c n ω) 0 ∂μ := tsum_nonneg fun n => integral_nonneg fun _ => le_max_right _ _
              have hN0 : 0 ≤ ∑' n, ∫ ω, max (- c n ω) 0 ∂μ := tsum_nonneg fun n => integral_nonneg fun _ => le_max_right _ _
              rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hP0, max_eq_left hN0, ← EReal.coe_sub]
              congr 1
              rw [← hps.tsum_sub hns]
              have hcE : ∀ n, ∫ ω, max (c n ω) 0 ∂μ - ∫ ω, max (- c n ω) 0 ∂μ = ∫ ω, c n ω ∂μ := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hlam hβ0 hβ1 hC hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum c hcint hcabs hps hpe hns hne hpt hcost hP0 hN0
                intro n
                have hp1 : Integrable (fun ω => max (c n ω) 0) μ := (hcint n).pos_part
                have hp2 : Integrable (fun ω => max (- c n ω) 0) μ := (hcint n).neg.pos_part
                rw [← integral_sub hp1 hp2]
                refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
                simp only
                rcases le_total 0 (c n ω) with h | h
                · rw [max_eq_left h, max_eq_right (by linarith)]; ring
                · rw [max_eq_right h, max_eq_left (by linarith)]; ring
              rw [tsum_congr hcE]
              have hcE2 : ∀ n, ∫ ω, c n ω ∂μ = ∑ k ∈ Finset.Icc 1 S.N, (β ^ S.lead k * S.h k) * (β ^ n * ∫ ω, Z π ω ((n + m k) + 1) k ∂μ + β ^ n * (m k * lam))
                  + β ^ S.lead 1 * (S.p + S.H1) * (β ^ n * ∫ ω, bl (Z π ω (n+1) 1) ∂μ) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hcoer hr hνs_prob hlam β hβ0 hβ1 hC π hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum hZint h1mem hblint hblsum E hEint hEmean hcform hcabs hps hpe hns hne hpt hcost hP0 hN0
                intro n
                simp only [hcform]
                have hik : ∀ k ∈ Finset.Icc 1 S.N, Integrable (fun ω => (β ^ S.lead k * S.h k) * (β ^ n * (Z π ω ((n + m k) + 1) k + E k n ω))) μ :=
                  fun k hk => (((hZint (n + m k) k hk).add (hEint k n)).const_mul _).const_mul _
                rw [integral_add (integrable_finsetSum _ hik) (((hblint n).const_mul _).const_mul _),
                  integral_finsetSum _ hik]
                congr 1
                · refine Finset.sum_congr rfl fun k hk => ?_
                  rw [integral_const_mul, integral_const_mul, integral_add (hZint (n + m k) k hk) (hEint k n), hEmean, mul_add (β ^ n)]
                · rw [integral_const_mul, integral_const_mul]
              rw [tsum_congr hcE2]
              have hsk : ∀ k ∈ Finset.Icc 1 S.N, Summable (fun n : ℕ => (β ^ S.lead k * S.h k) * (β ^ n * ∫ ω, Z π ω ((n + m k) + 1) k ∂μ + β ^ n * (m k * lam))) := by
                intro k hk
                exact ((hshift k hk (fun n => ∫ ω, Z π ω (n + 1) k ∂μ) (hZsum k hk)).add (hgeo _)).mul_left _
              rw [(summable_sum hsk).tsum_add (hblsum.mul_left _), Summable.tsum_finsetSum hsk, tsum_mul_left]
              rw [hJreal, tsum_congr hbexp, (summable_sum fun k hk => (hZsum k hk).mul_left _).tsum_add (hblsum.mul_left _),
                Summable.tsum_finsetSum fun k hk => (hZsum k hk).mul_left _, tsum_mul_left, hρ]
              have hinit : ∀ k ∈ Finset.Icc 1 S.N, ∑ n ∈ Finset.range (m k), β ^ n * ∫ ω, Z π ω (n+1) k ∂μ = R0 β k := by
                clear * - x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hD hO hlead_int hlead_prob hμ hμprob hdemnn hcoord_int hcoord_mean hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hZ hcoer hr hνs_prob hlam hR0 hβ0 hβ1 hC π hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum hcabs hps hpe hns hne hpt hcost hP0 hN0
                intro k _
                rw [hR0]
                refine Finset.sum_congr rfl fun n hn => ?_
                have hn' := Finset.mem_range.1 hn
                have e : ∀ ω, Z π ω (n+1) k = x0 k (m k - n) - D ω (n+1) := by
                  intro ω
                  rw [hZ, hO, if_neg (by push_cast; omega)]
                  congr 2
                  push_cast; omega
                simp only [e, hD]
                rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun r _ => hcoord_int _),
                  integral_finsetSum _ fun r _ => hcoord_int _]
                simp only [hcoord_mean, ← hlam]
                simp
              have hk : ∀ k ∈ Finset.Icc 1 S.N, ∑' n : ℕ, (β ^ S.lead k * S.h k) * (β ^ n * ∫ ω, Z π ω ((n + m k) + 1) k ∂μ + β ^ n * (m k * lam)) =
                  β ^ S.lead 1 * ∑' n : ℕ, w β k * (β ^ n * ∫ ω, Z π ω (n+1) k ∂μ) +
                  (β ^ S.lead k * S.h k * (m k * lam) * (1 - β)⁻¹ - β ^ S.lead 1 * w β k * R0 β k) := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z hcoer hr hνs_prob hlam β hβ0 hβ1 hC π hJf hβ1' hε hπm hπf hbz hbnn hJsum hJreal hBsum h1mem hblsum hZsum hbe hshift hgeo hcabs hps hpe hns hne hpt hcost hP0 hN0 hinit
                intro k hk
                rw [tsum_mul_left, (hshift k hk (fun n => ∫ ω, Z π ω (n + 1) k ∂μ) (hZsum k hk)).tsum_add (hgeo _), tsum_mul_right,
                  tsum_geometric_of_lt_one hβ0.le hβ1, tsum_mul_left]
                have h1 := (hZsum k hk).sum_add_tsum_nat_add (m k)
                rw [hinit k hk] at h1
                have h2 : ∑' n : ℕ, β ^ (n + m k) * ∫ ω, Z π ω (n + m k + 1) k ∂μ = β ^ m k * ∑' n : ℕ, β ^ n * ∫ ω, Z π ω (n + m k + 1) k ∂μ := by
                  rw [← tsum_mul_left]
                  refine tsum_congr fun n => ?_
                  rw [pow_add]; ring
                rw [h2] at h1
                rw [← h1]
                have h3 := hbe k hk
                rw [mul_add]
                nth_rewrite 1 [h3]
                ring
              rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
          have hB : ∀ β, 0 < β → β < 1 → ∀ ε, Coer β ε → ∀ π, S.Feasible x0 π →
              positiveTotal (atDiscount S β) π ≠ ⊤ → J β π ≠ ⊤ := by
            clear * - S x0 hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hD O hO hOpos hfeasO hlead_int hlead_prob μ hμ hμprob hdemnn hcoord_int hcoord_mean bl hbl hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hmrec hMs hmmono w hw TF hTF Z hZ b hb hJ hZTF hCoer hcoer hbcoer hr hνs_prob hA
            intro β hβ0 hβ1 ε hco π hπ hpos
            have hbc := hbcoer β ε hco
            have hcoe := (hCoer β ε).1 hco
            obtain ⟨hε, hco2⟩ := hcoe
            obtain ⟨hπm, hπf⟩ := hπ
            rw [← hμ] at hπf
            have hNmem : S.N ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨hN1, le_rfl⟩
            have h1mem : 1 ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨le_rfl, hN1⟩
            obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = ∑ k ∈ Finset.Icc 1 S.N, |w β k| := ⟨_, rfl⟩
            have hA0 : 0 ≤ A := by rw [hAd]; positivity
            obtain ⟨c0, hc0d⟩ : ∃ c0 : ℝ, c0 = ∑ k ∈ Finset.Icc 1 S.N, ∑ j ∈ Finset.range (m S.N + 2), |x0 k j| := ⟨_, rfl⟩
            have hc00 : 0 ≤ c0 := by rw [hc0d]; positivity
            have hc0 : ∀ k ∈ Finset.Icc 1 S.N, ∀ j < m S.N + 2, |x0 k j| ≤ c0 := by
              intro k hk j hj
              rw [hc0d]
              refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ j ∈ Finset.range (m S.N + 2), |x0 k j|) (fun k _ => by positivity) hk)
              exact Finset.single_le_sum (f := fun j => |x0 k j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 hj)
            have hmN : ∀ k ∈ Finset.Icc 1 S.N, m k ≤ m S.N := fun k hk =>
              hmmono k hk S.N hNmem (Finset.mem_Icc.1 hk).2
            -- pathwise bound
            have hpath : ∀ ω, S.PathFeasible x0 π ω → (∀ n, 0 ≤ ω n) → ∀ T, m S.N ≤ T →
                ∑ n ∈ Finset.range T, β ^ n * b β (Z π ω (n+1)) ≤
                  (β ^ S.lead 1)⁻¹ * ∑ n ∈ Finset.range T, β ^ n * (atDiscount S β).periodCost π ω (n+1) +
                  ∑ n ∈ Finset.range (T + m S.N), β ^ n * (2 * A * (c0 + D ω (n + 1 + m S.N))) := by
              clear * - S x0 hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hD O hO hOpos hfeasO hlead_int hlead_prob hμ hμprob hdemnn bl hbl hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hmrec hMs w hw TF hTF Z hZ b hb hZTF hcoer hr hνs_prob hA β hβ0 hβ1 ε hco π hpos hε hco2 hπm hπf hNmem h1mem A hAd hA0 c0 hc0d hc00 hc0 hmN
              intro ω hf hω T hT
              have htf := hZTF π ω hf
              have hf' := (hfeasO π ω).1 hf
              have hDnn : ∀ t, 0 ≤ D ω t := by
                intro t; rw [hD]; exact Finset.sum_nonneg fun r _ => hω _
              have hDmono : ∀ s t, s ≤ t → D ω s ≤ D ω t := by
                intro s t hst
                rw [hD, hD]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hst) (fun r _ _ => hω _)
              have hOge : ∀ k ∈ Finset.Icc 1 S.N, ∀ n : ℕ, -c0 ≤ O π ω k n := by
                clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hc0 hf hT hf'
                intro k hk n
                induction n with
                | zero =>
                  rw [hO, if_neg (by simp)]
                  have := hc0 k hk 1 (by omega)
                  have h2 := abs_le.1 this
                  simpa using h2.1
                | succ n ih =>
                  have := hf'.1 k hk n
                  push_cast
                  linarith
              obtain ⟨inc, hinc⟩ : ∃ inc : ℕ → ℕ → Prop, ∀ n k, inc n k ↔ (m k ≤ n ∧ n < T + m k) := ⟨_, fun _ _ => Iff.rfl⟩
              -- case n < T
              have hcase1 : ∀ n, n < T → b β (Z π ω (n+1)) ≤
                  ∑ k ∈ Finset.Icc 1 S.N, (if inc n k then w β k * Z π ω (n+1) k else 0)
                    + (S.p + S.H1) * bl (Z π ω (n+1) 1) + A * (c0 + D ω (n+1)) := by
                clear * - S x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 w Z hZ hb hcoer hr hνs_prob hA β hβ0 hβ1 hco π hpos hε hπm hπf hNmem h1mem A hAd hA0 c0 hc0d hc00 hc0 hmN ω hf hT hf' hDnn inc hinc
                intro n hn
                rw [hb]
                have : ∑ k ∈ Finset.Icc 1 S.N, w β k * Z π ω (n+1) k ≤
                    ∑ k ∈ Finset.Icc 1 S.N, (if inc n k then w β k * Z π ω (n+1) k else 0) + A * (c0 + D ω (n+1)) := by
                  clear * - x0 hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hO hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 w Z hZ hcoer hr hνs_prob hA β hβ0 hβ1 hco π hpos hε hπm hπf hNmem h1mem hAd hA0 c0 hc0d hc00 hc0 hmN ω hf hT hf' hDnn inc hinc n hn
                  rw [hAd, Finset.sum_mul, ← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun k hk => ?_
                  by_cases hi : inc n k
                  · rw [if_pos hi]
                    have := mul_nonneg (abs_nonneg (w β k)) (add_nonneg hc00 (hDnn (n+1)))
                    linarith
                  · rw [if_neg hi, zero_add]
                    have hlt : n < m k := by
                      rw [hinc] at hi; by_contra hc; exact hi ⟨by omega, by omega⟩
                    have hz : |Z π ω (n+1) k| ≤ c0 + D ω (n+1) := by
                      rw [hZ, hO, if_neg (by omega)]
                      have := hc0 k hk (1 - (((n+1:ℕ):ℤ) - m k)).toNat (by have := hmN k hk; omega)
                      calc _ ≤ |x0 k (1 - (((n+1:ℕ):ℤ) - m k)).toNat| + |D ω (n+1)| := abs_sub _ _
                        _ ≤ _ := by rw [abs_of_nonneg (hDnn (n+1))]; linarith
                    calc w β k * Z π ω (n+1) k ≤ |w β k * Z π ω (n+1) k| := le_abs_self _
                      _ = |w β k| * |Z π ω (n+1) k| := abs_mul _ _
                      _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
                linarith
              have hcase2 : ∀ n, T ≤ n → 0 ≤
                  ∑ k ∈ Finset.Icc 1 S.N, (if inc n k then w β k * Z π ω (n+1) k else 0) + A * (c0 + D ω (n+1)) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hmrec w TF hTF Z hZ hcoer hr hνs_prob hA β hβ0 hβ1 ε hco π hpos hε hco2 hπm hπf hNmem h1mem A hAd hA0 c0 hc0d hc00 hmN ω hf hT htf hf' hDnn hOge inc hinc
                intro n hn
                obtain ⟨M, hM⟩ : ∃ M, M = c0 + D ω (n+1) := ⟨_, rfl⟩
                have hZM : ∀ k ∈ Finset.Icc 1 S.N, 0 ≤ Z π ω (n+1) k + M := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hZ hcoer hr hνs_prob hA hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hmN hf hT hf' hOge n hn hM
                  intro k hk
                  have h1 := hOge k hk (n + 1 - m k)
                  have h2 := hmN k hk
                  rw [show ((n + 1 - m k : ℕ) : ℤ) = ((n+1:ℕ):ℤ) - m k by omega] at h1
                  rw [hZ, hM]; linarith
                obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, ∀ k, z k = if inc n k ∧ k ∈ Finset.Icc 1 S.N then Z π ω (n+1) k + M else 0 := ⟨_, fun _ => rfl⟩
                have hzTF : TF z := by
                  clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hsucc hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hmrec hTF hcoer hr hνs_prob hA hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hmN hf hT htf hf' inc hinc n hn hM hZM hz
                  rw [hTF]
                  intro k hk
                  have hk2 := Finset.mem_Icc.1 hk
                  have hk1 : k ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨by omega, hk2.2⟩
                  have hs := hsucc k hk
                  have hsm : S.succ k ∈ Finset.Icc 1 S.N := Finset.mem_Icc.2 ⟨hs.1, by omega⟩
                  by_cases hi : inc n (S.succ k)
                  · have hik : inc n k := by
                      rw [hinc] at hi ⊢
                      have := hmrec k hk
                      have := hmN k hk1
                      omega
                    rw [hz, hz, if_pos ⟨hi, hsm⟩, if_pos ⟨hik, hk1⟩]
                    have := (hTF _).1 (htf (n+1)) k hk
                    linarith
                  · rw [hz (S.succ k), if_neg (fun h => hi h.1), hz]
                    split_ifs with h
                    · exact hZM k hk1
                    · exact le_rfl
                have hz1 : z 1 = 0 := by
                  rw [hz, if_neg]
                  rintro ⟨h, _⟩
                  rw [hinc, hm1] at h
                  omega
                have h1 := hco2 z hzTF
                rw [hz1] at h1
                have h2 : 0 ≤ ε * ∑ k ∈ Finset.Icc 1 S.N, |z k| := by positivity
                have h3 : ∑ k ∈ Finset.Icc 1 S.N, w β k * z k ≤
                    ∑ k ∈ Finset.Icc 1 S.N, (if inc n k then w β k * Z π ω (n+1) k else 0) + A * M := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w hcoer hr hνs_prob hA β hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hf hT hf' hDnn inc n hn M hM hz hzTF hz1 h1 h2
                  rw [hAd, Finset.sum_mul, ← Finset.sum_add_distrib]
                  have hM0 : 0 ≤ M := by rw [hM]; exact add_nonneg hc00 (hDnn _)
                  refine Finset.sum_le_sum fun k hk => ?_
                  rw [hz]
                  by_cases hi : inc n k
                  · rw [if_pos ⟨hi, hk⟩, if_pos hi]
                    have := mul_le_mul_of_nonneg_right (le_abs_self (w β k)) hM0
                    linarith
                  · rw [if_neg (fun h => hi h.1), if_neg hi]
                    have := mul_nonneg (abs_nonneg (w β k)) hM0
                    linarith
                rw [← hM]
                have h4 : (S.p + S.H1) * max (-0:ℝ) 0 = 0 := by simp
                linarith
              -- reindex
              have hre : ∀ k ∈ Finset.Icc 1 S.N, ∀ g : ℕ → ℝ,
                  ∑ n ∈ Finset.range (T + m S.N), (if inc n k then g n else 0) = ∑ n ∈ Finset.range T, g (n + m k) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hcoer hr hνs_prob hA hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hmN hf T hT hf' inc hinc
                intro k hk g
                rw [← Finset.sum_filter]
                have e : (Finset.range (T + m S.N)).filter (fun n => inc n k) = Finset.Ico (m k) (T + m k) := by
                  ext n
                  have := hmN k hk
                  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hinc]
                  omega
                rw [e, Finset.sum_Ico_eq_sum_range]
                simp only [Nat.add_sub_cancel]
                exact Finset.sum_congr rfl fun n _ => by rw [add_comm]
              -- period cost rewriting
              have hcost : ∀ n, (β ^ S.lead 1)⁻¹ * (β ^ n * (atDiscount S β).periodCost π ω (n+1)) =
                  ∑ k ∈ Finset.Icc 1 S.N, (β ^ (n + m k) * (w β k * Z π ω (n + m k + 1) k)
                    + β ^ (n + m k) * (w β k * (D ω (n + m k + 1) - D ω (n+1))))
                  + β ^ n * ((S.p + S.H1) * bl (Z π ω (n+1) 1)) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hOpos hlead_int hlead_prob hμ hμprob hdemnn bl hbl hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hMs w hw Z hZ hcoer hr hνs_prob hA β hβ0 hβ1 hco π hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 ω hf hT hf'
                intro n
                have e1 : (atDiscount S β).periodCost π ω (n+1) =
                    ∑ k ∈ Finset.Icc 1 S.N, β ^ S.lead k * S.h k * decision π ω k (n+1) +
                    β ^ S.lead 1 * (S.p + S.H1) * bl (decision π ω 1 (n+1)) := by
                  rw [hbl]; rfl
                have hne : β ^ S.lead 1 ≠ 0 := by positivity
                rw [e1, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
                refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_) ?_
                · have e2 : Z π ω (n + m k + 1) k = decision π ω k (n+1) + D ω (n+1) - D ω (n + m k + 1) := by
                    rw [hZ, show (((n + m k + 1 : ℕ):ℤ) - m k) = ((n+1:ℕ):ℤ) by push_cast; ring, hOpos _ _ _ _ (by omega)]
                  have e3 : β ^ S.lead k * S.h k = β ^ S.lead 1 * β ^ m k * w β k := by
                    clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hMs hw hcoer hr hνs_prob hA β hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hf hT hf' e1 hne k hk e2
                    rw [hw, ← pow_add]
                    have := hMs k hk
                    rw [show S.lead 1 + m k = S.M (S.succ k) + S.lead k by omega, pow_add]
                    have : β ^ S.M (S.succ k) ≠ 0 := by positivity
                    field_simp
                  rw [e2, e3, pow_add]
                  field_simp
                  ring
                · have e2 : Z π ω (n + 1) 1 = decision π ω 1 (n+1) := by
                    rw [hZ, hm1, show (((n + 1 : ℕ):ℤ) - (0:ℕ)) = ((n+1:ℕ):ℤ) by push_cast; ring, hOpos _ _ _ _ (by omega)]
                    ring
                  rw [e2]
                  field_simp
              have hsumcost : (β ^ S.lead 1)⁻¹ * ∑ n ∈ Finset.range T, β ^ n * (atDiscount S β).periodCost π ω (n+1) =
                  ∑ n ∈ Finset.range (T + m S.N), β ^ n * ∑ k ∈ Finset.Icc 1 S.N, (if inc n k then w β k * Z π ω (n+1) k else 0)
                  + ∑ n ∈ Finset.range T, β ^ n * ((S.p + S.H1) * bl (Z π ω (n+1) 1))
                  + ∑ n ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 S.N, β ^ (n + m k) * (w β k * (D ω (n + m k + 1) - D ω (n+1))) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 w Z hcoer hr hνs_prob hA β hβ0 hβ1 hco π hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 ω hf T hT hf' inc hre hcost
                rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => hcost n, Finset.sum_add_distrib]
                simp_rw [Finset.sum_add_distrib]
                have e : ∑ n ∈ Finset.range (T + m S.N), β ^ n * ∑ k ∈ Finset.Icc 1 S.N, (if inc n k then w β k * Z π ω (n+1) k else 0)
                    = ∑ n ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 S.N, β ^ (n + m k) * (w β k * Z π ω (n + m k + 1) k) := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w Z hcoer hr hνs_prob hA β hβ0 hβ1 hco π hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 ω hf T hT hf' hre
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range T)]
                  refine Finset.sum_congr rfl fun k hk => ?_
                  rw [← hre k hk (fun n => β ^ n * (w β k * Z π ω (n+1) k))]
                  refine Finset.sum_congr rfl fun n _ => ?_
                  split_ifs <;> simp
                rw [e]; ring
              have hDterm : -(∑ n ∈ Finset.range T, β ^ n * (A * (c0 + D ω (n + 1 + m S.N)))) ≤
                  ∑ n ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 S.N, β ^ (n + m k) * (w β k * (D ω (n + m k + 1) - D ω (n+1))) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 w hcoer hr hνs_prob hA β hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem A hAd hA0 c0 hc0d hc00 hmN ω hf hT hf' hDnn hDmono hsumcost
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_le_sum fun n _ => ?_
                have : |∑ k ∈ Finset.Icc 1 S.N, β ^ (n + m k) * (w β k * (D ω (n + m k + 1) - D ω (n+1)))| ≤ β ^ n * (A * (c0 + D ω (n + 1 + m S.N))) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  rw [hAd, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_le_sum fun k hk => ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ (n + m k))]
                  have h1 : β ^ (n + m k) ≤ β ^ n := pow_le_pow_of_le_one hβ0.le hβ1.le (by omega)
                  have h2 : |D ω (n + m k + 1) - D ω (n+1)| ≤ c0 + D ω (n + 1 + m S.N) := by
                    rw [abs_of_nonneg (by have := hDmono (n+1) (n + m k + 1) (by omega); linarith)]
                    have := hDmono (n + m k + 1) (n + 1 + m S.N) (by have := hmN k hk; omega)
                    have := hDnn (n+1)
                    linarith
                  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (w β k))
                  exact mul_le_mul h1 h3 (by positivity) (by positivity)
                exact (abs_le.1 this).1
              -- combine
              have hmain : ∑ n ∈ Finset.range T, β ^ n * b β (Z π ω (n+1)) ≤
                  ∑ n ∈ Finset.range (T + m S.N), β ^ n * ∑ k ∈ Finset.Icc 1 S.N, (if inc n k then w β k * Z π ω (n+1) k else 0)
                  + ∑ n ∈ Finset.range T, β ^ n * ((S.p + S.H1) * bl (Z π ω (n+1) 1))
                  + ∑ n ∈ Finset.range (T + m S.N), β ^ n * (A * (c0 + D ω (n + 1 + m S.N))) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hlead_int hlead_prob hμ hμprob hdemnn bl hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 w Z b hcoer hr hνs_prob hA β hβ0 hβ1 hco π hpos hε hπm hπf hNmem h1mem A hAd hA0 c0 hc0d hc00 ω hf T hT hf' hDmono inc hcase1 hcase2 hsumcost hDterm
                have hDb : ∀ n, A * (c0 + D ω (n+1)) ≤ A * (c0 + D ω (n + 1 + m S.N)) := fun n =>
                  mul_le_mul_of_nonneg_left (by have := hDmono (n+1) (n + 1 + m S.N) (by omega); linarith) hA0
                rw [add_right_comm, ← Finset.sum_add_distrib, Finset.sum_range_add (n := T) (m := m S.N)]
                have hp1 : ∑ n ∈ Finset.range T, β ^ n * b β (Z π ω (n+1)) ≤
                    ∑ n ∈ Finset.range T, (β ^ n * ∑ k ∈ Finset.Icc 1 S.N, (if inc n k then w β k * Z π ω (n+1) k else 0) + β ^ n * (A * (c0 + D ω (n + 1 + m S.N))))
                     + ∑ n ∈ Finset.range T, β ^ n * ((S.p + S.H1) * bl (Z π ω (n+1) 1)) := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA β hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hf hT hf' hcase1 hsumcost hDterm hDb
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun n hn => ?_
                  have h1 := hcase1 n (Finset.mem_range.1 hn)
                  have h2 := hDb n
                  have h3 : 0 ≤ β ^ n := by positivity
                  rw [← mul_add, ← mul_add]
                  exact mul_le_mul_of_nonneg_left (by linarith) h3
                have hp2 : 0 ≤ ∑ x ∈ Finset.range (m S.N), (β ^ (T + x) * ∑ k ∈ Finset.Icc 1 S.N, (if inc (T + x) k then w β k * Z π ω (T + x + 1) k else 0) + β ^ (T + x) * (A * (c0 + D ω (T + x + 1 + m S.N)))) := by
                  clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA β hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hf T hT hf' hcase2 hsumcost hDterm hDb hp1
                  refine Finset.sum_nonneg fun x _ => ?_
                  have h1 := hcase2 (T + x) (by omega)
                  have h2 := hDb (T + x)
                  have h3 : 0 ≤ β ^ (T + x) := by positivity
                  rw [← mul_add]
                  exact mul_nonneg h3 (by linarith)
                linarith
              have hmono2 : ∑ n ∈ Finset.range T, β ^ n * (A * (c0 + D ω (n + 1 + m S.N))) ≤
                  ∑ n ∈ Finset.range (T + m S.N), β ^ n * (A * (c0 + D ω (n + 1 + m S.N))) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun n _ _ => ?_
                have := hDnn (n + 1 + m S.N)
                positivity
              have h2A : ∑ n ∈ Finset.range (T + m S.N), β ^ n * (2 * A * (c0 + D ω (n + 1 + m S.N))) =
                  2 * ∑ n ∈ Finset.range (T + m S.N), β ^ n * (A * (c0 + D ω (n + 1 + m S.N))) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun n _ => by ring
              rw [hsumcost, h2A]
              linarith
            -- remainder
            have hDm : ∀ t, Measurable (fun ω => D ω t) := by
              intro t
              simp only [hD]
              fun_prop
            have hDint : ∀ t, Integrable (fun ω => D ω t) μ := by
              intro t
              simp only [hD]
              exact integrable_finsetSum _ fun r _ => hcoord_int _
            have hDmean : ∀ t, ∫ ω, D ω t ∂μ = ((t - 1 : ℕ) : ℝ) * ∫ x, x ∂S.ν := by
              intro t
              simp only [hD]
              rw [integral_finsetSum _ fun r _ => hcoord_int _]
              simp [hcoord_mean]
            have hRfin : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (β ^ n * (2 * A * (c0 + D ω (n + 1 + m S.N)))) ∂μ ≠ ⊤ := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hD hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hcoer hr hνs_prob hA β hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem A hAd hA0 c0 hc0d hc00 hDm hDint hDmean
              rw [lintegral_tsum fun n => by
                have := hDm (n + 1 + m S.N)
                exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
              have hterm : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (β ^ n * (2 * A * (c0 + D ω (n + 1 + m S.N)))) ∂μ =
                  ENNReal.ofReal (β ^ n * (2 * A * (c0 + ((n + m S.N : ℕ) : ℝ) * ∫ x, x ∂S.ν))) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne D hD hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hcoer hr hνs_prob hA β hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem A hAd hA0 c0 hc0d hc00 hDint hDmean
                intro n
                have hint : Integrable (fun ω => β ^ n * (2 * A * (c0 + D ω (n + 1 + m S.N)))) μ :=
                  (((integrable_const c0).add (hDint _)).const_mul _).const_mul _
                rw [← ofReal_integral_eq_lintegral_ofReal hint]
                · congr 1
                  rw [integral_const_mul, integral_const_mul, integral_add (integrable_const c0) (hDint _), hDmean]
                  simp only [integral_const, probReal_univ, one_smul]
                  rw [show n + 1 + m S.N - 1 = n + m S.N by omega]
                · filter_upwards [hdemnn] with ω hω
                  have : 0 ≤ D ω (n + 1 + m S.N) := by rw [hD]; exact Finset.sum_nonneg fun r _ => hω _
                  simp only [Pi.zero_apply]
                  positivity
              simp_rw [hterm]
              refine Summable.tsum_ofReal_ne_top ?_
              have s1 : Summable (fun n : ℕ => β ^ n) := summable_geometric_of_lt_one hβ0.le hβ1
              have s2 : Summable (fun n : ℕ => (n:ℝ) ^ 1 * β ^ n) :=
                summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_pos hβ0]; exact hβ1)
              have := (s1.mul_left (2 * A * (c0 + m S.N * ∫ x, x ∂S.ν))).add (s2.mul_left (2 * A * ∫ x, x ∂S.ν))
              refine this.congr fun n => ?_
              push_cast
              ring
            -- final
            have hofsum : ∀ (g : ℕ → ℝ) (T : ℕ), ENNReal.ofReal (∑ n ∈ Finset.range T, g n) ≤ ∑ n ∈ Finset.range T, ENNReal.ofReal (g n) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hRfin
              intro g T
              induction T with
              | zero => simp
              | succ T ih =>
                rw [Finset.sum_range_succ, Finset.sum_range_succ]
                exact ENNReal.ofReal_add_le.trans (add_le_add ih le_rfl)
            have hptw : ∀ᵐ ω ∂μ, ∑' n : ℕ, ENNReal.ofReal (β ^ n * b β (Z π ω (n+1))) ≤
                ENNReal.ofReal ((β ^ S.lead 1)⁻¹) * ∑' n : ℕ, ENNReal.ofReal (β ^ n * (atDiscount S β).periodCost π ω (n+1)) +
                ∑' n : ℕ, ENNReal.ofReal (β ^ n * (2 * A * (c0 + D ω (n + 1 + m S.N)))) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z b hZTF hcoer hr hνs_prob hA β hβ0 hβ1 ε hco π hpos hbc hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hpath hRfin hofsum
              filter_upwards [hπf, hdemnn] with ω hf hω
              refine ENNReal.tsum_le_of_sum_range_le fun T0 => ?_
              have hbnn : ∀ n, 0 ≤ β ^ n * b β (Z π ω (n+1)) := by
                intro n
                have h1 := hbc _ (hZTF π ω hf (n+1))
                have h2 : 0 ≤ ε * ∑ k ∈ Finset.Icc 1 S.N, |Z π ω (n+1) k| := by positivity
                exact mul_nonneg (by positivity) (h2.trans h1)
              obtain ⟨T, hT⟩ : ∃ T, T = T0 + m S.N := ⟨_, rfl⟩
              calc ∑ n ∈ Finset.range T0, ENNReal.ofReal (β ^ n * b β (Z π ω (n+1)))
                  ≤ ∑ n ∈ Finset.range T, ENNReal.ofReal (β ^ n * b β (Z π ω (n+1))) :=
                    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
                _ = ENNReal.ofReal (∑ n ∈ Finset.range T, β ^ n * b β (Z π ω (n+1))) :=
                    (ENNReal.ofReal_sum_of_nonneg fun n _ => hbnn n).symm
                _ ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal (hpath ω hf hω T (by omega))
                _ ≤ _ := ENNReal.ofReal_add_le
                _ ≤ _ := by
                    clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA hβ0 hβ1 hco hpos hε hπm hπf hNmem h1mem hAd hA0 hc0d hc00 hRfin hofsum hf hT
                    refine add_le_add ?_ ?_
                    · rw [ENNReal.ofReal_mul (by positivity)]
                      refine mul_le_mul_right ?_ _
                      exact (hofsum _ _).trans (ENNReal.sum_le_tsum _)
                    · exact (hofsum _ _).trans (ENNReal.sum_le_tsum _)
            rw [hJ]
            refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hptw)
            rw [lintegral_add_right _ (Measurable.ennreal_tsum fun n => by
                have := hDm (n + 1 + m S.N)
                exact Measurable.ennreal_ofReal (by fun_prop)),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_, hRfin⟩
            rw [hμ]
            exact hpos
          have hE1' : S.α < 1 → ∃ π : Policy, S.Feasible x0 π ∧ Fl π ∧ J S.α π ≠ ⊤ ∧ ∀ σ, S.Feasible x0 σ → J S.α π ≤ J S.α σ := by
            intro hα
            obtain ⟨π, hπ, hJπ, hmin⟩ := hE1 hα
            obtain ⟨ε, hε⟩ := hcoer
            obtain ⟨π', hπ', hfl, hcost⟩ := hfloor π hπ
            have hle : J S.α π' ≤ J S.α π := by
              rw [hJ, hJ]
              refine lintegral_mono_ae ?_
              filter_upwards [hcost] with ω hω
              refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul_of_nonneg_left (hω S.α ε hε (k+1)) (pow_nonneg hα0.le k)
            exact ⟨π', hπ', hfl, ne_top_of_le_ne_top hJπ hle, fun σ hσ => hle.trans (hmin σ hσ)⟩
          have hstatic' : S.α = 1 → ∃ (π : Policy) (g : ℝ), S.Feasible x0 π ∧ Fl π ∧ 0 ≤ g ∧
              (∀ τ, ∫⁻ ω, ENNReal.ofReal (b 1 (Z π ω τ)) ∂μ ≠ ⊤) ∧
              Filter.Tendsto (fun τ : ℕ => ∫⁻ ω, ENNReal.ofReal (b 1 (Z π ω τ)) ∂μ) Filter.atTop (nhds (ENNReal.ofReal g)) ∧
              ∀ σ, S.Feasible x0 σ → ∀ τ : ℕ, m S.N < τ → ENNReal.ofReal g ≤ ∫⁻ ω, ENNReal.ofReal (b 1 (Z σ ω τ)) ∂μ := by
            intro hα
            obtain ⟨π, g, hπ, hg0, hfin, hlim, hlow⟩ := hstatic hα
            obtain ⟨ε, hε⟩ := hcoer
            rw [hα] at hε
            obtain ⟨π', hπ', hfl, hcost⟩ := hfloor π hπ
            have hle : ∀ τ, ∫⁻ ω, ENNReal.ofReal (b 1 (Z π' ω τ)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (b 1 (Z π ω τ)) ∂μ := by
              intro τ
              refine lintegral_mono_ae ?_
              filter_upwards [hcost] with ω hω
              exact ENNReal.ofReal_le_ofReal (hω 1 ε hε τ)
            refine ⟨π', g, hπ', hfl, hg0, fun τ => ne_top_of_le_ne_top (hfin τ) (hle τ), ?_, hlow⟩
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ (Filter.Eventually.of_forall hle)
            filter_upwards [Filter.eventually_gt_atTop (m S.N)] with τ hτ
            exact hlow π' hπ' τ hτ
          have hbmeas : ∀ β π, MeasurablePolicy π → ∀ τ, Measurable (fun ω => b β (Z π ω τ)) := by
            intro β π hπ τ
            simp only [hb]
            refine Measurable.add (Finset.measurable_sum _ fun k _ => (hZmeas π hπ τ k).const_mul _) ?_
            exact (hbl_cont.measurable.comp (hZmeas π hπ τ 1)).const_mul _
          have habel : ∀ (a : ℕ → ℝ) (g : ℝ), Filter.Tendsto a Filter.atTop (nhds g) →
              (∀ β, 0 < β → β < 1 → Summable (fun n => β ^ n * a n)) ∧
              Filter.Tendsto (fun β => (1 - β) * ∑' n, β ^ n * a n) (nhdsWithin 1 (Set.Iio 1)) (nhds g) := by
            clear * - i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA
            intro a g ha
            have hbd : ∃ C, ∀ n, |a n| ≤ C := by
              obtain ⟨C, hC⟩ := ha.abs.bddAbove_range
              exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
            obtain ⟨C, hC⟩ := hbd
            have hsummable : ∀ β : ℝ, 0 < β → β < 1 → Summable (fun n => β ^ n * a n) := by
              intro β h0 h1
              refine Summable.of_norm_bounded (g := fun n => β ^ n * C) ((summable_geometric_of_lt_one h0.le h1).mul_right C) fun n => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hC n) (by positivity)
            refine ⟨hsummable, ?_⟩
            obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ n, f n = if n = 0 then a 0 else a n - a (n-1) := ⟨_, fun _ => rfl⟩
            have hf0 : f 0 = a 0 := by rw [hf]; simp
            have hfs : ∀ n, f (n+1) = a (n+1) - a n := by intro n; rw [hf]; simp
            have hps : ∀ n, ∑ i ∈ Finset.range (n+1), f i = a n := by
              intro n
              induction n with
              | zero => simp [hf0]
              | succ n ih => rw [Finset.sum_range_succ, ih, hfs]; ring
            have hlim : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, f i) Filter.atTop (nhds g) := by
              rw [← Filter.tendsto_add_atTop_iff_nat 1]
              simpa only [hps] using ha
            have h1 := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hlim
            refine h1.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with β hβ
            have hs := hsummable β hβ.1 hβ.2
            have hs1 : Summable (fun n => β ^ (n+1) * a (n+1)) := (summable_nat_add_iff 1).2 hs
            have hs2 : Summable (fun n => β ^ (n+1) * a n) := by
              refine (hs.mul_left β).congr fun n => ?_
              ring
            have e1 : ∀ n, f (n+1) * β ^ (n+1) = β ^ (n+1) * a (n+1) - β ^ (n+1) * a n := by
              intro n; rw [hfs]; ring
            have hs3 : Summable (fun n => f (n+1) * β ^ (n+1)) := by
              simp only [e1]; exact hs1.sub hs2
            have hs4 : Summable (fun n => f n * β ^ n) := (summable_nat_add_iff 1).1 hs3
            rw [hs4.tsum_eq_zero_add]
            simp only [e1]
            rw [hs1.tsum_sub hs2]
            have e2 := hs.tsum_eq_zero_add
            have e3 : ∑' n, β ^ (n+1) * a n = β * ∑' n, β ^ n * a n := by
              rw [← tsum_mul_left]
              exact tsum_congr fun n => by ring
            rw [e3, hf0]
            simp only [pow_zero, one_mul, mul_one] at e2 ⊢
            linarith
          -- comparing costs
          have hcostdom : ∀ β, 0 < β → ∀ π π' : Policy,
              (∀ᵐ ω ∂μ, ∀ t ≥ 1, (atDiscount S β).periodCost π' ω t ≤ (atDiscount S β).periodCost π ω t) →
              positiveTotal (atDiscount S β) π' ≤ positiveTotal (atDiscount S β) π ∧
              (atDiscount S β).cost π' ≤ (atDiscount S β).cost π := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA
            intro β hβ π π' h
            have hp : positiveTotal (atDiscount S β) π' ≤ positiveTotal (atDiscount S β) π := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA hβ h
              unfold positiveTotal
              refine lintegral_mono_ae ?_
              change ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => S.ν)), _
              rw [← hμ]
              filter_upwards [h] with ω hω
              refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul_of_nonneg_left (hω (k+1) (by omega)) (pow_nonneg hβ.le k)
            have hn : negativeTotal (atDiscount S β) π ≤ negativeTotal (atDiscount S β) π' := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA hβ h hp
              unfold negativeTotal
              refine lintegral_mono_ae ?_
              change ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => S.ν)), _
              rw [← hμ]
              filter_upwards [h] with ω hω
              refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (neg_le_neg ?_)
              exact mul_le_mul_of_nonneg_left (hω (k+1) (by omega)) (pow_nonneg hβ.le k)
            refine ⟨hp, ?_⟩
            change ((positiveTotal (atDiscount S β) π' : ENNReal) : EReal) - ((negativeTotal (atDiscount S β) π' : ENNReal) : EReal)
              ≤ ((positiveTotal (atDiscount S β) π : ENNReal) : EReal) - ((negativeTotal (atDiscount S β) π : ENNReal) : EReal)
            exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hp) (EReal.coe_ennreal_le_coe_ennreal_iff.2 hn)
          have hcosttop : ∀ β, ∀ σ : Policy, DefinedDiscounted (atDiscount S β) σ → positiveTotal (atDiscount S β) σ = ⊤ →
              (atDiscount S β).cost σ = ⊤ := by
            clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hcoer hr hνs_prob hA
            intro β σ hdef htop
            have hneg : negativeTotal (atDiscount S β) σ ≠ ⊤ := by
              rcases hdef with h | h
              · exact absurd htop h
              · exact h
            change ((positiveTotal (atDiscount S β) σ : ENNReal) : EReal) - ((negativeTotal (atDiscount S β) σ : ENNReal) : EReal) = ⊤
            rw [htop]
            lift negativeTotal (atDiscount S β) σ to NNReal using hneg with r
            rw [EReal.coe_ennreal_top]
            exact EReal.top_sub_coe (r : ℝ)
          rw [← hμ] at hdom
          rw [← hμ]
          obtain ⟨ε, hε⟩ := hcoer
          by_cases hα : S.α < 1
          · obtain ⟨π, hπ, hflo, hJπ, hmin⟩ := hE1' hα
            obtain ⟨π', hπ', hcap, hper⟩ := hfinal π hπ hflo
            have hatα : atDiscount S S.α = S := rfl
            obtain ⟨ρ, ρ1, hρ, hA'⟩ := hA
            obtain ⟨hposπ, hcostπ⟩ := hA' S.α hα0 hα ε hε π hπ hJπ
            obtain ⟨hple, hcle⟩ := hcostdom S.α hα0 π π' (hper.mono fun ω h t ht => h S.α hα0.le t ht)
            have hpos' : positiveTotal (atDiscount S S.α) π' ≠ ⊤ := ne_top_of_le_ne_top hposπ hple
            refine ⟨π', ⟨hπ', S.cost π', ?_, ?_⟩, hcap⟩
            · unfold HasCriterion
              rw [if_neg hα.ne]
              exact ⟨Or.inl hpos', rfl⟩
            · intro σ hσ d hd
              unfold HasCriterion at hd
              rw [if_neg hα.ne] at hd
              obtain ⟨hdef, rfl⟩ := hd
              by_cases hpσ : positiveTotal (atDiscount S S.α) σ = ⊤
              · have := hcosttop S.α σ hdef hpσ
                rw [hatα] at this
                rw [this]; exact le_top
              · have hJσ := hB S.α hα0 hα ε hε σ hσ hpσ
                obtain ⟨_, hcostσ⟩ := hA' S.α hα0 hα ε hε σ hσ hJσ
                rw [hatα] at hcle hcostπ hcostσ
                refine hcle.trans ?_
                rw [hcostπ, hcostσ, EReal.coe_le_coe_iff]
                have := ENNReal.toReal_mono hJσ (hmin σ hσ)
                have h2 : 0 ≤ S.α ^ S.lead 1 := by positivity
                have := mul_le_mul_of_nonneg_left this h2
                linarith
          · have hα1' : S.α = 1 := le_antisymm hα1 (not_lt.1 hα)
            obtain ⟨π, g, hπ, hflo, hg0, hfin, hlim, hlow⟩ := hstatic' hα1'
            obtain ⟨π', hπ', hcap, hper⟩ := hfinal π hπ hflo
            obtain ⟨ρ, ρ1, hρ, hA'⟩ := hA
            rw [hα1'] at hε
            have hε' := (hCoer 1 ε).1 hε
            have hεpos := hε'.1
            -- closeness of weights
            obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ → ℝ, ∀ β, Δ β = (∑ k ∈ Finset.Icc 1 S.N, |w β k - w 1 k|) / ε := ⟨_, fun _ => rfl⟩
            have hΔ0 : ∀ β, 0 ≤ Δ β := fun β => by
              rw [hΔ]; exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hεpos.le
            have hΔlim : Filter.Tendsto Δ (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w hw hr hνs_prob ε hε hα hα1' hπ hg0 hlim hπ' hcap hper hρ hε' hεpos Δ hΔ
              have : ContinuousAt Δ 1 := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w hw hr hνs_prob ε hε hα hα1' hπ hg0 hlim hπ' hcap hper hρ hε' hεpos Δ hΔ
                have e : Δ = fun β => (∑ k ∈ Finset.Icc 1 S.N, |w β k - w 1 k|) / ε := funext hΔ
                rw [e]
                simp only [hw]
                refine ContinuousAt.div_const ?_ _
                refine tendsto_finsetSum _ fun k _ => ?_
                refine ContinuousAt.abs (ContinuousAt.sub ?_ continuousAt_const)
                refine ContinuousAt.mul continuousAt_const (ContinuousAt.inv₀ (continuousAt_id.pow _) (by simp))
              have h0 : Δ 1 = 0 := by rw [hΔ]; simp
              have h2 := this.tendsto
              rw [h0] at h2
              exact h2.mono_left nhdsWithin_le_nhds
            have hdiff : ∀ β z, TF z → |b β z - b 1 z| ≤ Δ β * b 1 z ∧ ∑ k ∈ Finset.Icc 1 S.N, (w 1 k - w β k) * z k ≤ Δ β * (ε * ∑ k ∈ Finset.Icc 1 S.N, |z k|) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w b hb hbcoer hr hνs_prob ε hε hα hα1' hπ hg0 hlim hπ' hcap hper hρ hε' hεpos Δ hΔ hΔ0 hΔlim
              intro β z hz
              have h1 := hbcoer 1 ε hε z hz
              have key : |∑ k ∈ Finset.Icc 1 S.N, (w β k - w 1 k) * z k| ≤ Δ β * (ε * ∑ k ∈ Finset.Icc 1 S.N, |z k|) := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w hr hνs_prob ε hε hα hα1' hπ hg0 hlim hπ' hcap hper hρ hε' hεpos Δ hΔ hΔlim β z hz h1
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                have e : Δ β * (ε * ∑ k ∈ Finset.Icc 1 S.N, |z k|) = ∑ k ∈ Finset.Icc 1 S.N, (∑ j ∈ Finset.Icc 1 S.N, |w β j - w 1 j|) * |z k| := by
                  rw [hΔ, ← Finset.mul_sum]; field_simp
                rw [e]
                refine Finset.sum_le_sum fun k hk => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => |w β j - w 1 j|) (fun j _ => abs_nonneg _) hk) (abs_nonneg _)
              have e2 : b β z - b 1 z = ∑ k ∈ Finset.Icc 1 S.N, (w β k - w 1 k) * z k := by
                rw [hb, hb, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
              constructor
              · rw [e2]
                exact key.trans (mul_le_mul_of_nonneg_left h1 (hΔ0 β))
              · have e3 : ∑ k ∈ Finset.Icc 1 S.N, (w 1 k - w β k) * z k = -∑ k ∈ Finset.Icc 1 S.N, (w β k - w 1 k) * z k := by
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun k _ => by ring
                rw [e3]
                exact (neg_le_abs _).trans key
            have hb1nn : ∀ z, TF z → 0 ≤ b 1 z := fun z hz =>
              (mul_nonneg hεpos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hbcoer 1 ε hε z hz)
            have hcoerβ : ∀ β, Δ β < 1/2 → Coer β (ε/2) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 w hCoer hr hνs_prob ε hε hα hα1' hπ hg0 hlim hπ' hcap hper hρ hε' hεpos Δ hΔlim hdiff
              intro β hβ
              rw [hCoer]
              refine ⟨by linarith, fun z hz => ?_⟩
              have h1 := hε'.2 z hz
              have h2 := (hdiff β z hz).2
              have h3 : ∑ k ∈ Finset.Icc 1 S.N, (w 1 k - w β k) * z k = ∑ k ∈ Finset.Icc 1 S.N, w 1 k * z k - ∑ k ∈ Finset.Icc 1 S.N, w β k * z k := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
              have h4 : 0 ≤ ε * ∑ k ∈ Finset.Icc 1 S.N, |z k| := mul_nonneg hεpos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              have h5 : Δ β * (ε * ∑ k ∈ Finset.Icc 1 S.N, |z k|) ≤ 1/2 * (ε * ∑ k ∈ Finset.Icc 1 S.N, |z k|) := mul_le_mul_of_nonneg_right hβ.le h4
              have e : ε / 2 * ∑ k ∈ Finset.Icc 1 S.N, |z k| = 1/2 * (ε * ∑ k ∈ Finset.Icc 1 S.N, |z k|) := by ring
              rw [e]
              linarith
            have hJsum : ∀ β, ∀ σ, S.Feasible x0 σ → J β σ = ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (β ^ n * b β (Z σ ω (n+1))) ∂μ := by
              intro β σ hσ
              rw [hJ, lintegral_tsum]
              intro n
              exact ((hbmeas β σ hσ.1 (n+1)).const_mul _).ennreal_ofReal.aemeasurable
            -- lower bound
            have hJlow : ∀ β, 0 < β → β < 1 → Δ β < 1/2 → ∀ σ, S.Feasible x0 σ →
                ENNReal.ofReal ((1 - Δ β) * β ^ (m S.N) * g / (1 - β)) ≤ J β σ := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob μ hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z b hZTF hr hνs_prob hbmeas hε hα hα1' g hπ hg0 hlim hlow hπ' hcap hper hρ hε' hεpos Δ hΔlim hdiff hJsum
              intro β h0 h1 hΔβ σ hσ
              rw [hJsum β σ hσ]
              have hterm : ∀ n, ENNReal.ofReal (β ^ n * ((1 - Δ β) * β ^ (m S.N) * g)) ≤ ∫⁻ ω, ENNReal.ofReal (β ^ (n + m S.N) * b β (Z σ ω (n + m S.N +1))) ∂μ := by
                clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 Z b hZTF hr hνs_prob hbmeas hε hα hα1' g hπ hg0 hlim hlow hπ' hcap hper hρ hε' hεpos Δ hΔlim hdiff β h0 h1 hΔβ σ hσ
                intro n
                have hc : 0 ≤ β ^ (n + m S.N) * (1 - Δ β) := mul_nonneg (by positivity) (by linarith)
                have e1 : β ^ n * ((1 - Δ β) * β ^ (m S.N) * g) = (β ^ (n + m S.N) * (1 - Δ β)) * g := by rw [pow_add]; ring
                rw [e1, ENNReal.ofReal_mul hc]
                refine (mul_le_mul_right (hlow σ hσ (n + m S.N + 1) (by omega)) _).trans ?_
                rw [← lintegral_const_mul _ (hbmeas 1 σ hσ.1 _).ennreal_ofReal]
                refine lintegral_mono_ae ?_
                have hf := hσ.2
                rw [← hμ] at hf
                filter_upwards [hf] with ω hω
                have hz := hZTF σ ω hω (n + m S.N + 1)
                rw [← ENNReal.ofReal_mul hc]
                refine ENNReal.ofReal_le_ofReal ?_
                have h3 := (abs_le.1 (hdiff β _ hz).1).1
                have h4 : (1 - Δ β) * b 1 (Z σ ω (n + m S.N + 1)) ≤ b β (Z σ ω (n + m S.N + 1)) := by linarith
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left h4 (by positivity)
              have hgeo : ENNReal.ofReal ((1 - Δ β) * β ^ (m S.N) * g / (1 - β)) = ∑' n : ℕ, ENNReal.ofReal (β ^ n * ((1 - Δ β) * β ^ (m S.N) * g)) := by
                have hnn : 0 ≤ (1 - Δ β) * β ^ (m S.N) * g := mul_nonneg (mul_nonneg (by linarith) (by positivity)) hg0
                rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) hnn) ((summable_geometric_of_lt_one h0.le h1).mul_right _)]
                rw [tsum_mul_right, tsum_geometric_of_lt_one h0.le h1]
                congr 1; field_simp
              rw [hgeo]
              refine (ENNReal.tsum_le_tsum hterm).trans ?_
              exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective (m S.N)) (fun n => ∫⁻ ω, ENNReal.ofReal (β ^ n * b β (Z σ ω (n+1))) ∂μ)
            -- upper bound
            obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ n, a n = (∫⁻ ω, ENNReal.ofReal (b 1 (Z π ω (n+1))) ∂μ).toReal := ⟨_, fun _ => rfl⟩
            have halim : Filter.Tendsto a Filter.atTop (nhds g) := by
              have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim
              rw [ENNReal.toReal_ofReal hg0] at h1
              have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
              exact h2.congr fun n => (ha n).symm
            obtain ⟨hasum, hatend⟩ := habel a g halim
            have hJup : ∀ β, 0 < β → β < 1 → Δ β < 1/2 →
                J β π ≤ ENNReal.ofReal ((1 + Δ β) * ∑' n, β ^ n * a n) := by
              clear * - hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 Z b hZTF hr hνs_prob hbmeas hε hα hα1' π hπ hg0 hfin hlim hπ' hcap hper hρ hε' hεpos Δ hΔ0 hΔlim hdiff hJsum a ha halim hasum hatend
              intro β h0 h1 hΔβ
              rw [hJsum β π hπ]
              have hΔn := hΔ0 β
              rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg]
              · refine ENNReal.tsum_le_tsum fun n => ?_
                have hc : 0 ≤ β ^ n * (1 + Δ β) := mul_nonneg (by positivity) (by linarith)
                have e1 : (1 + Δ β) * (β ^ n * a n) = β ^ n * (1 + Δ β) * a n := by ring
                rw [e1, ENNReal.ofReal_mul hc, ha, ENNReal.ofReal_toReal (hfin _), ← lintegral_const_mul _ (hbmeas 1 π hπ.1 _).ennreal_ofReal]
                refine lintegral_mono_ae ?_
                have hf := hπ.2
                rw [← hμ] at hf
                filter_upwards [hf] with ω hω
                have hz := hZTF π ω hω (n + 1)
                rw [← ENNReal.ofReal_mul hc]
                refine ENNReal.ofReal_le_ofReal ?_
                have h3 := (abs_le.1 (hdiff β _ hz).1).2
                have h4 : b β (Z π ω (n + 1)) ≤ (1 + Δ β) * b 1 (Z π ω (n + 1)) := by linarith
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left h4 (by positivity)
              · intro n
                refine mul_nonneg (by linarith) (mul_nonneg (by positivity) ?_)
                rw [ha]; exact ENNReal.toReal_nonneg
              · exact (hasum β h0 h1).mul_left _
            -- limits
            obtain ⟨Fx, hFx⟩ : ∃ Fx : ℝ → ℝ, ∀ β, Fx β = (1 - β) / β * (ρ β + fixedConstant S β) := ⟨_, fun _ => rfl⟩
            have hFxlim : ∃ L, Filter.Tendsto Fx (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
              clear * - S i hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hε hα hα1' hπ hg0 hlim hπ' hcap hper ρ1 hρ hε' hεpos hΔlim halim hatend hFx
              obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, ∀ β, P β = -(∑ i ∈ Finset.Icc 1 S.N, S.h i * (∫ x : ℝ, x ∂S.ν) * (S.lead i + 1) * β ^ S.lead i) := ⟨_, fun _ => rfl⟩
              have hPc : Continuous P := by
                have e : P = fun β => -(∑ i ∈ Finset.Icc 1 S.N, S.h i * (∫ x : ℝ, x ∂S.ν) * (S.lead i + 1) * β ^ S.lead i) := funext hP
                rw [e]; fun_prop
              have hPl : Filter.Tendsto P (nhdsWithin 1 (Set.Iio 1)) (nhds (P 1)) := (hPc.tendsto 1).mono_left nhdsWithin_le_nhds
              have hinv : Filter.Tendsto (fun β : ℝ => β⁻¹) (nhdsWithin 1 (Set.Iio 1)) (nhds 1⁻¹) :=
                ((continuousAt_inv₀ (one_ne_zero)).tendsto).mono_left nhdsWithin_le_nhds
              refine ⟨1⁻¹ * (ρ1 + P 1), (hinv.mul (hρ.add hPl)).congr' ?_⟩
              filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with β hβ
              have h1 : 1 - β ≠ 0 := (sub_pos.2 hβ.2).ne'
              have h0 : β ≠ 0 := hβ.1.ne'
              have hfc : fixedConstant S β = P β / (1 - β) := by rw [hP]; rfl
              rw [hFx, hfc]
              field_simp
            obtain ⟨L, hL⟩ := hFxlim
            have hpow1 : ∀ n : ℕ, Filter.Tendsto (fun β : ℝ => β ^ n) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
              intro n
              have h1 := ((continuous_pow n).tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
              simpa using h1
            have hinv : Filter.Tendsto (fun β : ℝ => β⁻¹) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
              have h1 := ((continuousAt_inv₀ (one_ne_zero (α := ℝ))).tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
              simpa using h1
            have hloL : Filter.Tendsto (fun β => (1 - β) / β * (β ^ S.lead 1 * ((1 - Δ β) * β ^ (m S.N) * g / (1 - β))) + Fx β) (nhdsWithin 1 (Set.Iio 1)) (nhds (g + L)) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex m hsucc1 hM1 hm1 hr hνs_prob hε hα hα1' g hπ hg0 hlim hπ' hcap hper hρ hε' hεpos Δ hΔlim halim hatend hL hpow1 hinv
              have h1 : Filter.Tendsto (fun β => β⁻¹ * (β ^ S.lead 1 * ((1 - Δ β) * β ^ (m S.N) * g))) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 * (1 * ((1 - 0) * 1 * g)))) :=
                hinv.mul ((hpow1 _).mul (((hΔlim.const_sub 1).mul (hpow1 _)).mul_const g))
              have e : (1:ℝ) * (1 * ((1 - 0) * 1 * g)) = g := by ring
              rw [e] at h1
              refine (h1.congr' ?_).add hL
              filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with β hβ
              have h1 : 1 - β ≠ 0 := (sub_pos.2 hβ.2).ne'
              have h0 : β ≠ 0 := hβ.1.ne'
              field_simp
            have hupL : Filter.Tendsto (fun β => (1 - β) / β * (β ^ S.lead 1 * ((1 + Δ β) * ∑' n, β ^ n * a n)) + Fx β) (nhdsWithin 1 (Set.Iio 1)) (nhds (g + L)) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hε hα hα1' g hπ hg0 hlim hπ' hcap hper hρ hε' hεpos Δ hΔlim a halim hatend hL hpow1 hinv hloL
              have h1 : Filter.Tendsto (fun β => β⁻¹ * (β ^ S.lead 1 * ((1 + Δ β) * ((1 - β) * ∑' n, β ^ n * a n)))) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 * (1 * ((1 + 0) * g)))) :=
                hinv.mul ((hpow1 _).mul ((hΔlim.const_add 1).mul hatend))
              have e : (1:ℝ) * (1 * ((1 + 0) * g)) = g := by ring
              rw [e] at h1
              refine (h1.congr fun β => ?_).add hL
              ring
            have hev : ∀ᶠ β in nhdsWithin (1:ℝ) (Set.Iio 1), 0 < β ∧ β < 1 ∧ Δ β < 1/2 := by
              filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num), hΔlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with β hβ h2
              exact ⟨hβ.1, hβ.2, h2⟩
            -- generic lower bound for normalized cost
            have hgen : ∀ σ, S.Feasible x0 σ → ∀ β, 0 < β → β < 1 → Δ β < 1/2 → DefinedDiscounted (atDiscount S β) σ →
                (((1 - β) / β * (β ^ S.lead 1 * ((1 - Δ β) * β ^ (m S.N) * g / (1 - β))) + Fx β : ℝ) : EReal) ≤ normalizedCost S σ β := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 hr hνs_prob hB hcosttop hε hα hα1' hπ hg0 hlim hπ' hcap hper hρ hA' hε' hεpos hΔlim hcoerβ hJlow halim hatend hFx hL hinv hloL hupL hev
              intro σ hσ β h0 h1 h2 hdef
              have hcpos : 0 < (1 - β) / β := div_pos (by linarith) h0
              unfold normalizedCost
              by_cases hp : positiveTotal (atDiscount S β) σ = ⊤
              · rw [hcosttop β σ hdef hp, EReal.top_add_coe, EReal.coe_mul_top_of_pos hcpos]
                exact le_top
              · have hJσ := hB β h0 h1 _ (hcoerβ β h2) σ hσ hp
                obtain ⟨_, hc⟩ := hA' β h0 h1 _ (hcoerβ β h2) σ hσ hJσ
                rw [hc, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff, hFx]
                have h3 := (ENNReal.ofReal_le_iff_le_toReal hJσ).1 (hJlow β h0 h1 h2 σ hσ)
                have h4 : 0 ≤ β ^ S.lead 1 := by positivity
                have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h4) hcpos.le
                linarith
            have hpos' : ∀ β, 0 < β → β < 1 → Δ β < 1/2 → positiveTotal (atDiscount S β) π' ≠ ⊤ ∧
                normalizedCost S π' β ≤ (((1 - β) / β * (β ^ S.lead 1 * ((1 + Δ β) * ∑' n, β ^ n * a n)) + Fx β : ℝ) : EReal) := by
              clear * - S hi hhi hPhys hα0 hα1 hN1 hs1 hνneg hνac hνint hνmean hGA2 hall1 hpH hpredne hlead_int hlead_prob hμ hμprob hdemnn hΛ hlead_nn hbl_anti hΛ0 hbl_cont hbl_convex hsucc1 hM1 hm1 J hr hνs_prob hB hcostdom hε hα hα1' π hπ hg0 hlim π' hπ' hcap hper ρ hρ hA' hε' hεpos Δ hΔ0 hΔlim hcoerβ a ha halim hatend hJup hFx hL hinv hloL hupL hev
              intro β h0 h1 h2
              have hJπ : J β π ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hJup β h0 h1 h2)
              obtain ⟨hpπ, hcπ⟩ := hA' β h0 h1 _ (hcoerβ β h2) π hπ hJπ
              obtain ⟨hple, hcle⟩ := hcostdom β h0 π π' (hper.mono fun ω h t ht => h β h0.le t ht)
              have hp' := ne_top_of_le_ne_top hpπ hple
              refine ⟨hp', ?_⟩
              have hJπ' := hB β h0 h1 _ (hcoerβ β h2) π' hπ' hp'
              obtain ⟨_, hcπ'⟩ := hA' β h0 h1 _ (hcoerβ β h2) π' hπ' hJπ'
              unfold normalizedCost
              rw [hcπ, hcπ', EReal.coe_le_coe_iff] at hcle
              rw [hcπ', ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff, hFx]
              have hcpos : 0 < (1 - β) / β := div_pos (by linarith) h0
              have hsn : 0 ≤ (1 + Δ β) * ∑' n, β ^ n * a n := by
                refine mul_nonneg (by linarith [hΔ0 β]) (tsum_nonneg fun n => mul_nonneg (by positivity) ?_)
                rw [ha]; exact ENNReal.toReal_nonneg
              have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hJup β h0 h1 h2)
              rw [ENNReal.toReal_ofReal hsn] at h3
              have h4 : 0 ≤ β ^ S.lead 1 := by positivity
              have h5 := mul_le_mul_of_nonneg_left h3 h4
              have h6 := mul_le_mul_of_nonneg_left (hcle.trans (add_le_add_left h5 (ρ β))) hcpos.le
              linarith
            have hloE : Filter.Tendsto (fun β => (((1 - β) / β * (β ^ S.lead 1 * ((1 - Δ β) * β ^ (m S.N) * g / (1 - β))) + Fx β : ℝ) : EReal)) (nhdsWithin 1 (Set.Iio 1)) (nhds ((g + L : ℝ) : EReal)) :=
              (continuous_coe_real_ereal.tendsto _).comp hloL
            have hupE : Filter.Tendsto (fun β => (((1 - β) / β * (β ^ S.lead 1 * ((1 + Δ β) * ∑' n, β ^ n * a n)) + Fx β : ℝ) : EReal)) (nhdsWithin 1 (Set.Iio 1)) (nhds ((g + L : ℝ) : EReal)) :=
              (continuous_coe_real_ereal.tendsto _).comp hupL
            refine ⟨π', ⟨hπ', ((g + L : ℝ) : EReal), ?_, ?_⟩, hcap⟩
            · unfold HasCriterion
              rw [if_pos hα1']
              refine ⟨?_, ?_⟩
              · filter_upwards [hev] with β hβ
                exact Or.inl (hpos' β hβ.1 hβ.2.1 hβ.2.2).1
              · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hloE hupE ?_ ?_
                · filter_upwards [hev] with β hβ
                  exact hgen π' hπ' β hβ.1 hβ.2.1 hβ.2.2 (Or.inl (hpos' β hβ.1 hβ.2.1 hβ.2.2).1)
                · filter_upwards [hev] with β hβ
                  exact (hpos' β hβ.1 hβ.2.1 hβ.2.2).2
            · intro σ hσ d hd
              unfold HasCriterion at hd
              rw [if_pos hα1'] at hd
              obtain ⟨hdef, hdl⟩ := hd
              refine le_of_tendsto_of_tendsto hloE hdl ?_
              filter_upwards [hev, hdef] with β hβ hdβ
              exact hgen σ hσ β hβ.1 hβ.2.1 hβ.2.2 hdβ
