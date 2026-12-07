-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:37:16.541496+00:00
-- url     : https://prove2.me/submissions/578564ec-f326-478e-b0c0-8ad57af5fd45

import Definitions.hex_1e.hex_84.Def_OnlineMatchFrameworks_Supplement_SimpleGreedy
import Definitions.hex_3f.hex_d2.Def_OnlineMatchFrameworks_Offline
import Definitions.hex_16.hex_cf.Def_OnlineMatchFrameworks_PatienceModels

open OnlineMatchFrameworks
open OnlineMatchFrameworks.Supplement

/-- **Theorem 9.** arXiv:1907.03963v6, Theorem 9, p.31: "There exists a family of unweighted graphs under
stochastic rewards and adversarial arrivals for which SimpleGreedy achieves a competitive ratio of at
most 1/2 even when all edges have uniform probability p = O(1/n)."

**Formalization Note.** For every `ε > 0` there is a constant `C` such that arbitrarily large
instances (`a = |U| ≥ N`) exist with unit weights, unit patience, one probability `p ≤ C/|U|` on every
edge (non-edges have probability `0`), an arrival order and a SimpleGreedy choice rule with
`ALG ≤ (1/2 + ε) OPT`. The `n` of "O(1/n)" is read as the number of offline vertices (`|U| = k + n` in
the construction on p.31). -/
theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∃ (a b : ℕ) (G : OnlineMatchFrameworks.Instance (Fin a) (Fin b)) (p : ℝ)
        (choose : Finset (Fin a) → Fin b → Option (Fin a)) (order : List (Fin b)),
        N ≤ a ∧ 0 < a ∧ 0 < p ∧ p ≤ C / (a : ℝ) ∧
        (∀ u v, G.p u v = 0 ∨ G.p u v = p) ∧
        (∀ u, G.w u = 1) ∧
        (∀ v l, G.surv v l =
          OnlineMatchFrameworks.tailSurvival (OnlineMatchFrameworks.deterministicTail fun _ => 1) v l) ∧
        IsSimpleGreedyRule G choose ∧
        order.Nodup ∧ (∀ v, v ∈ order) ∧
        0 < G.OPT ∧
        G.ALG (greedyBox choose) order ≤ (1 / 2 + ε) * G.OPT := by
          classical
          intro ε hε
          obtain ⟨k, hk2, hkε⟩ : ∃ k : ℕ, 2 ≤ k ∧ 1 ≤ ε * k := by
            refine ⟨⌈1/ε⌉₊ + 2, by omega, ?_⟩
            have h1 := Nat.le_ceil (1/ε)
            have h2 : ε * (1/ε) = 1 := by field_simp
            push_cast
            nlinarith
          have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk2
          refine ⟨2 * ((k:ℝ) * k - k), by nlinarith, ?_⟩
          intro N
          obtain ⟨n, hn⟩ : ∃ n : ℕ, n = k * k := ⟨_, rfl⟩
          obtain ⟨m, hm⟩ : ∃ m : ℕ, m = N + n + 1 := ⟨_, rfl⟩
          obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * m := ⟨_, rfl⟩
          have hn4 : 4 ≤ n := by rw [hn]; nlinarith
          have hnpos : 0 < n := by omega
          have hnm : n ≤ m := by omega
          have hmpos : 0 < m := by omega
          have hKpos : 0 < K := by omega
          obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (k:ℝ) * k - k := ⟨_, rfl⟩
          have hlampos : 2 ≤ lam := by nlinarith
          obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = lam / m := ⟨_, rfl⟩
          have hmR : (0:ℝ) < m := by exact_mod_cast hmpos
          have hp0 : 0 < p := by rw [hpdef]; exact div_pos (by linarith) hmR
          have hmp : (m:ℝ) * p = lam := by rw [hpdef]; field_simp
          have hnR : (n:ℝ) = k * k := by rw [hn]; push_cast; ring
          have hmR' : (m:ℝ) = N + n + 1 := by rw [hm]; push_cast; ring
          have hp1 : p ≤ 1 := by
            rw [hpdef, div_le_one hmR, hmR', hnR, hlam]
            have : (0:ℝ) ≤ N := Nat.cast_nonneg N
            nlinarith
          obtain ⟨adj, hadj⟩ : ∃ adj : Fin (n+m) → Fin (m + n*K) → Prop, ∀ u v, adj u v ↔
              ((v.val < m ∧ (u.val < n ∨ u.val = n + v.val)) ∨ (m ≤ v.val ∧ u.val = (v.val - m) % n)) :=
            ⟨_, fun _ _ => Iff.rfl⟩
          obtain ⟨G, hGp, hGw, hGs⟩ : ∃ G : OnlineMatchFrameworks.Instance (Fin (n+m)) (Fin (m+n*K)),
              (∀ u v, G.p u v = if adj u v then p else 0) ∧ (∀ u, G.w u = 1) ∧
              (∀ v l, G.surv v l = OnlineMatchFrameworks.tailSurvival
                (OnlineMatchFrameworks.deterministicTail fun _ => 1) v l) := by
            refine ⟨
              { p := fun u v => if adj u v then p else 0
                w := fun _ => 1
                surv := fun v l => OnlineMatchFrameworks.tailSurvival
                  (OnlineMatchFrameworks.deterministicTail fun _ => 1) v l
                p_nonneg := ?_
                p_le_one := ?_
                w_nonneg := ?_
                surv_nonneg := ?_
                surv_le_one := ?_
                surv_mono := ?_ }, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
            · intro u v; split_ifs <;> linarith
            · intro u v; split_ifs <;> linarith
            · intro u; norm_num
            · intro v l; simp only [OnlineMatchFrameworks.tailSurvival, OnlineMatchFrameworks.deterministicTail]
              split_ifs <;> norm_num
            · intro v l; simp only [OnlineMatchFrameworks.tailSurvival, OnlineMatchFrameworks.deterministicTail]
              split_ifs <;> norm_num
            · intro v l l' h
              simp only [OnlineMatchFrameworks.tailSurvival, OnlineMatchFrameworks.deterministicTail]
              have := h.length_le
              split_ifs <;> (try norm_num) <;> omega
          obtain ⟨chG, hchG1, hchG2, hchG3⟩ : ∃ ch : Finset (Fin (n+m)) → Fin (m+n*K) → Option (Fin (n+m)),
              (∀ A v u, ch A v = some u → u ∈ A ∧ adj u v) ∧ (∀ A v, ch A v = none → ∀ u ∈ A, ¬ adj u v) ∧
              (∀ A v u, ch A v = some u → (∃ x ∈ A, x.val < n ∧ adj x v) → u.val < n) := by
            refine ⟨fun A v => if h : (A.filter (fun u => u.val < n ∧ adj u v)).Nonempty then some h.choose
              else if h2 : (A.filter (fun u => adj u v)).Nonempty then some h2.choose else none, ?_, ?_, ?_⟩
            · intro A v u h
              dsimp only at h
              by_cases h1 : (A.filter (fun u => u.val < n ∧ adj u v)).Nonempty
              · rw [dif_pos h1] at h
                obtain rfl := Option.some.inj h
                have := h1.choose_spec
                rw [Finset.mem_filter] at this
                exact ⟨this.1, this.2.2⟩
              · rw [dif_neg h1] at h
                by_cases h2 : (A.filter (fun u => adj u v)).Nonempty
                · rw [dif_pos h2] at h
                  obtain rfl := Option.some.inj h
                  have := h2.choose_spec
                  rw [Finset.mem_filter] at this
                  exact this
                · rw [dif_neg h2] at h; simp at h
            · intro A v h u hu hadjuv
              dsimp only at h
              by_cases h1 : (A.filter (fun u => u.val < n ∧ adj u v)).Nonempty
              · rw [dif_pos h1] at h; simp at h
              · rw [dif_neg h1] at h
                by_cases h2 : (A.filter (fun u => adj u v)).Nonempty
                · rw [dif_pos h2] at h; simp at h
                · exact h2 ⟨u, Finset.mem_filter.2 ⟨hu, hadjuv⟩⟩
            · rintro A v u h ⟨x, hxA, hxn, hxadj⟩
              dsimp only at h
              have h1 : (A.filter (fun u => u.val < n ∧ adj u v)).Nonempty :=
                ⟨x, Finset.mem_filter.2 ⟨hxA, hxn, hxadj⟩⟩
              rw [dif_pos h1] at h
              obtain rfl := Option.some.inj h
              exact (Finset.mem_filter.1 h1.choose_spec).2.1
          obtain ⟨des, hdes1, hdes2⟩ : ∃ des : Fin (m+n*K) → Fin (n+m),
              (∀ v, v.val < m → (des v).val = n + v.val) ∧ (∀ v, m ≤ v.val → (des v).val = (v.val - m) % n) :=
            ⟨fun v => if h : v.val < m then ⟨n + v.val, by omega⟩ else
              ⟨(v.val - m) % n, by have := Nat.mod_lt (v.val - m) hnpos; omega⟩,
              fun v hv => by simp [hv], fun v hv => by simp [show ¬ v.val < m by omega]⟩
          have hdesadj : ∀ v, adj (des v) v := by
            intro v; rw [hadj]
            by_cases hv : v.val < m
            · exact Or.inl ⟨hv, Or.inr (hdes1 v hv)⟩
            · exact Or.inr ⟨by omega, hdes2 v (by omega)⟩
          obtain ⟨chO, hchO⟩ : ∃ ch : Finset (Fin (n+m)) → Fin (m+n*K) → Option (Fin (n+m)),
              ∀ A v, ch A v = if des v ∈ A then some (des v) else none := ⟨_, fun _ _ => rfl⟩
          -- recursion lemmas
          have hstep1 : ∀ v u (f : Finset (Fin (n+m)) → ℝ) A,
              G.step v [u] f A = G.p u v * (1 + f (A.erase u)) + (1 - G.p u v) * f A := by
            intro v u f A
            simp [OnlineMatchFrameworks.Instance.step, OnlineMatchFrameworks.Instance.matchProb,
              OnlineMatchFrameworks.Instance.reach, hGs, hGw, OnlineMatchFrameworks.tailSurvival,
              OnlineMatchFrameworks.deterministicTail]
          have hstep0 : ∀ v (f : Finset (Fin (n+m)) → ℝ) A, G.step v [] f A = f A := by
            intro v f A
            simp [OnlineMatchFrameworks.Instance.step]
          have halg : ∀ (ch : Finset (Fin (n+m)) → Fin (m+n*K) → Option (Fin (n+m))) v vs A,
              G.algFrom (greedyBox ch) (v :: vs) A = G.step v (ch A v).toList (G.algFrom (greedyBox ch) vs) A := by
            intro ch v vs A
            rw [OnlineMatchFrameworks.Instance.algFrom]
            simp only [greedyBox, PMF.pure_apply]
            rw [Finset.sum_eq_single ⟨(ch A v).toList, by cases ch A v <;> simp⟩]
            · simp
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ _) h
          have halgS : ∀ (ch : Finset (Fin (n+m)) → Fin (m+n*K) → Option (Fin (n+m))) v vs A u,
              ch A v = some u → G.algFrom (greedyBox ch) (v :: vs) A =
                G.p u v * (1 + G.algFrom (greedyBox ch) vs (A.erase u)) +
                  (1 - G.p u v) * G.algFrom (greedyBox ch) vs A := by
            intro ch v vs A u h
            rw [halg, h]; exact hstep1 _ _ _ _
          have halgN : ∀ (ch : Finset (Fin (n+m)) → Fin (m+n*K) → Option (Fin (n+m))) v vs A,
              ch A v = none → G.algFrom (greedyBox ch) (v :: vs) A = G.algFrom (greedyBox ch) vs A := by
            intro ch v vs A h
            rw [halg, h]; exact hstep0 _ _ _
          have halg0 : ∀ (ch : Finset (Fin (n+m)) → Fin (m+n*K) → Option (Fin (n+m))) A,
              G.algFrom (greedyBox ch) [] A = 0 := by
            intro ch A; rw [OnlineMatchFrameworks.Instance.algFrom]
          -- strategies
          obtain ⟨build, hb0, hb1⟩ : ∃ build : (Finset (Fin (n+m)) → Fin (m+n*K) → Option (Fin (n+m))) →
              List (Fin (m+n*K)) → Finset (Fin (n+m)) → OnlineMatchFrameworks.Strategy (Fin (n+m)) (Fin (m+n*K)),
              (∀ ch A, build ch [] A = .done) ∧
              (∀ ch v vs A, build ch (v :: vs) A =
                .visit v (ch A v).toList (fun u => build ch vs (A.erase u)) (build ch vs A)) :=
            ⟨fun ch vs => vs.foldr (fun v k A => OnlineMatchFrameworks.Strategy.visit v (ch A v).toList
              (fun u => k (A.erase u)) (k A)) (fun _ => OnlineMatchFrameworks.Strategy.done),
              fun _ _ => rfl, fun _ _ _ _ => rfl⟩
          have hv0 : ∀ v g (h : OnlineMatchFrameworks.Strategy (Fin (n+m)) (Fin (m+n*K))),
              G.value (.visit v [] g h) = G.value h := by
            intro v g h; simp [OnlineMatchFrameworks.Instance.value]
          have hv1 : ∀ v u g (h : OnlineMatchFrameworks.Strategy (Fin (n+m)) (Fin (m+n*K))),
              G.value (.visit v [u] g h) = G.p u v * (1 + G.value (g u)) + (1 - G.p u v) * G.value h := by
            intro v u g h
            simp [OnlineMatchFrameworks.Instance.value, OnlineMatchFrameworks.Instance.matchProb,
              OnlineMatchFrameworks.Instance.reach, hGs, hGw, OnlineMatchFrameworks.tailSurvival,
              OnlineMatchFrameworks.deterministicTail]
          have hval : ∀ ch vs A, G.value (build ch vs A) = G.algFrom (greedyBox ch) vs A := by
            intro ch vs
            induction vs with
            | nil => intro A; rw [hb0, halg0]; simp [OnlineMatchFrameworks.Instance.value]
            | cons v vs ih =>
              intro A
              rw [hb1]
              cases h : ch A v with
              | none => rw [halgN ch v vs A h]; simp only [Option.toList_none]; rw [hv0, ih]
              | some u => rw [halgS ch v vs A u h]; simp only [Option.toList_some]; rw [hv1, ih, ih]
          have hvalid : ∀ ch : Finset (Fin (n+m)) → Fin (m+n*K) → Option (Fin (n+m)),
              (∀ A v u, ch A v = some u → u ∈ A) → ∀ vs : List (Fin (m+n*K)), vs.Nodup → ∀ A R,
                (∀ v ∈ vs, v ∈ R) → (build ch vs A).ValidFrom A R := by
            intro ch hch vs
            induction vs with
            | nil => intro _ A R _; rw [hb0]; simp [OnlineMatchFrameworks.Strategy.ValidFrom]
            | cons v vs ih =>
              intro hnd A R hR
              rw [List.nodup_cons] at hnd
              rw [hb1]
              simp only [OnlineMatchFrameworks.Strategy.ValidFrom]
              have hR' : ∀ w ∈ vs, w ∈ R.erase v := by
                intro w hw
                exact Finset.mem_erase.2 ⟨fun h => hnd.1 (h ▸ hw), hR w (List.mem_cons_of_mem _ hw)⟩
              refine ⟨hR v List.mem_cons_self, ?_, ?_, ?_, ih hnd.2 A _ hR'⟩
              · cases ch A v <;> simp
              · intro u hu
                exact hch A v u (Option.mem_toList.1 hu)
              · intro u _; exact ih hnd.2 _ _ hR'
          have hmp0 : ∀ v (l : List (Fin (n+m))) (i : Fin l.length), 0 ≤ G.matchProb v l i := by
            intro v l i
            unfold OnlineMatchFrameworks.Instance.matchProb OnlineMatchFrameworks.Instance.reach
            refine mul_nonneg (mul_nonneg (G.surv_nonneg _ _) (List.prod_nonneg ?_)) (G.p_nonneg _ _)
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            linarith [G.p_le_one y v]
          have hS : ∀ v (l : List (Fin (n+m))), ∑ i : Fin l.length, G.matchProb v l i ≤ 1 := by
            intro v l
            cases l with
            | nil => simp
            | cons u l =>
              have e : ∑ i : Fin (u :: l).length, G.matchProb v (u :: l) i =
                  ∑ i : Fin (l.length + 1), G.matchProb v (u :: l) i := rfl
              rw [e, Fin.sum_univ_succ]
              have : ∀ i : Fin l.length, G.matchProb v (u :: l) i.succ = 0 := by
                intro i
                simp [OnlineMatchFrameworks.Instance.matchProb, OnlineMatchFrameworks.Instance.reach, hGs,
                  OnlineMatchFrameworks.tailSurvival, OnlineMatchFrameworks.deterministicTail]
              simp only [this, Finset.sum_const_zero, add_zero]
              simp [OnlineMatchFrameworks.Instance.matchProb, OnlineMatchFrameworks.Instance.reach, hGs,
                  OnlineMatchFrameworks.tailSurvival, OnlineMatchFrameworks.deterministicTail]
              exact G.p_le_one _ _
          have hbd : ∀ T : OnlineMatchFrameworks.Strategy (Fin (n+m)) (Fin (m+n*K)), ∀ A R,
              T.ValidFrom A R → G.value T ≤ (A.card : ℝ) := by
            intro T
            induction T with
            | done => intro A R _; simp [OnlineMatchFrameworks.Instance.value]
            | visit v l g h ihg ihh =>
              intro A R hT
              simp only [OnlineMatchFrameworks.Strategy.ValidFrom] at hT
              obtain ⟨_, _, hlA, hg, hh⟩ := hT
              rw [OnlineMatchFrameworks.Instance.value]
              have h1 : ∑ i : Fin l.length, G.matchProb v l i * (G.w (l.get i) + G.value (g (l.get i))) ≤
                  ∑ i : Fin l.length, G.matchProb v l i * (A.card : ℝ) := by
                apply Finset.sum_le_sum
                intro i _
                apply mul_le_mul_of_nonneg_left _ (hmp0 v l i)
                have hmem : l.get i ∈ A := hlA _ (List.get_mem l i)
                have := ihg (l.get i) (A.erase (l.get i)) (R.erase v) (hg _ (List.get_mem l i))
                have hc := Finset.card_erase_add_one hmem
                have hc' : ((A.erase (l.get i)).card : ℝ) + 1 = A.card := by exact_mod_cast hc
                rw [hGw]; linarith
              have h2 := ihh A (R.erase v) hh
              have h3 := hS v l
              rw [← Finset.sum_mul] at h1
              nlinarith
          have hOPTge : ∀ vs, vs.Nodup → G.algFrom (greedyBox chO) vs Finset.univ ≤ G.OPT := by
            intro vs hnd
            rw [← hval]
            have hvd := hvalid chO (by
              intro A v u h; rw [hchO] at h
              split_ifs at h with hd <;> first | (obtain rfl := Option.some.inj h; exact hd) | simp at h) vs hnd Finset.univ Finset.univ (fun _ _ => Finset.mem_univ _)
            unfold OnlineMatchFrameworks.Instance.OPT
            refine le_ciSup (f := fun T : {T : OnlineMatchFrameworks.Strategy (Fin (n+m)) (Fin (m+n*K)) //
              T.ValidFrom Finset.univ Finset.univ} => G.value T.1) ?_ ⟨_, hvd⟩
            refine ⟨((Finset.univ : Finset (Fin (n+m))).card : ℝ), ?_⟩
            rintro _ ⟨T, rfl⟩
            exact hbd T.1 _ _ T.2
          have h1p : 0 ≤ 1 - p := by linarith
          -- OPT potential
          have hPsi : ∀ (vs : List (Fin (m+n*K))) (A : Finset (Fin (n+m))),
              ∑ u ∈ A, (1 - (1 - p) ^ (vs.countP (fun v => decide (des v = u)))) ≤
                G.algFrom (greedyBox chO) vs A := by
            intro vs
            induction vs with
            | nil => intro A; rw [halg0]; simp
            | cons v vs ih =>
              intro A
              have hcnt : ∀ u, (v :: vs).countP (fun w => decide (des w = u)) =
                  vs.countP (fun w => decide (des w = u)) + if des v = u then 1 else 0 := by
                intro u; rw [List.countP_cons]; simp
              by_cases hd : des v ∈ A
              · have hc : chO A v = some (des v) := by rw [hchO, if_pos hd]
                rw [halgS chO v vs A (des v) hc, hGp, if_pos (hdesadj v)]
                have ih1 := ih (A.erase (des v))
                have ih2 := ih A
                rw [← Finset.add_sum_erase A _ hd] at ih2 ⊢
                have hrest : ∑ u ∈ A.erase (des v),
                    (1 - (1 - p) ^ ((v :: vs).countP (fun w => decide (des w = u)))) =
                    ∑ u ∈ A.erase (des v), (1 - (1 - p) ^ (vs.countP (fun w => decide (des w = u)))) := by
                  apply Finset.sum_congr rfl
                  intro u hu
                  rw [hcnt, if_neg (Finset.ne_of_mem_erase hu).symm, add_zero]
                rw [hrest, hcnt, if_pos rfl, pow_succ]
                linarith [mul_le_mul_of_nonneg_left ih1 hp0.le, mul_le_mul_of_nonneg_left ih2 h1p]
              · have hc : chO A v = none := by rw [hchO, if_neg hd]
                rw [halgN chO v vs A hc]
                refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (ih A)
                intro u hu
                rw [hcnt, if_neg (by rintro rfl; exact hd hu), add_zero]
          -- ALG potential
          obtain ⟨xc, hxc⟩ : ∃ xc : Finset (Fin (n+m)) → ℕ, ∀ A,
              xc A = (A.filter (fun u : Fin (n+m) => u.val < n)).card := ⟨_, fun _ => rfl⟩
          have hxcX : ∀ A u, u ∈ A → u.val < n → xc (A.erase u) + 1 = xc A := by
            intro A u hu hun; rw [hxc, hxc, Finset.filter_erase]
            exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hu, hun⟩)
          have hxcY : ∀ A u, ¬ u.val < n → xc (A.erase u) = xc A := by
            intro A u hun; rw [hxc, hxc, Finset.filter_erase, Finset.erase_eq_of_notMem]
            intro h; exact hun (Finset.mem_filter.1 h).2
          have hxc0 : ∀ A, xc A = 0 → ∀ u ∈ A, ¬ u.val < n := by
            intro A h u hu hun; rw [hxc, Finset.card_eq_zero] at h
            have : u ∈ A.filter (fun u : Fin (n+m) => u.val < n) := Finset.mem_filter.2 ⟨hu, hun⟩
            rw [h] at this; simp at this
          have hxcpos : ∀ A, 0 < xc A → ∃ x ∈ A, x.val < n := by
            intro A h; rw [hxc, Finset.card_pos] at h
            obtain ⟨x, hx⟩ := h; rw [Finset.mem_filter] at hx; exact ⟨x, hx.1, hx.2⟩
          obtain ⟨c, hc⟩ : ∃ c : ℝ, c = k := ⟨_, rfl⟩
          have hc0 : 0 < c := by rw [hc]; linarith
          obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ → ℝ, ∀ j x,
              Q j x = ((j:ℝ) * p - x + c) ^ 2 + j * p * (1 - p) := ⟨_, fun _ _ => rfl⟩
          obtain ⟨GG, hGG⟩ : ∃ GG : ℕ → ℕ → ℝ, ∀ j x,
              GG j x = if j = 0 then 0 else if x = 0 then (j:ℝ) * p else Q j x / (4 * c) :=
            ⟨_, fun _ _ => rfl⟩
          have hQnn : ∀ j x, 0 ≤ Q j x := by
            intro j x; rw [hQ]
            have : (0:ℝ) ≤ j := Nat.cast_nonneg j
            exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg this hp0.le) h1p)
          have hGGQ : ∀ j x, 1 ≤ j → GG j x ≤ Q j x / (4 * c) := by
            intro j x hj
            rw [hGG, if_neg (by omega)]
            split_ifs with hx
            · rw [le_div_iff₀ (by linarith), hQ, hx]
              have : (0:ℝ) ≤ j := Nat.cast_nonneg j
              push_cast
              linarith [sq_nonneg ((j:ℝ) * p - c), mul_nonneg (mul_nonneg this hp0.le) h1p]
            · exact le_refl _
          have hstepG : ∀ j t, p * GG j t + (1 - p) * GG j (t+1) ≤ GG (j+1) (t+1) := by
            intro j t
            have hR : GG (j+1) (t+1) = Q (j+1) (t+1) / (4*c) := by
              rw [hGG, if_neg (by omega), if_neg (by omega)]
            rw [hR]
            rcases Nat.eq_zero_or_pos j with hj | hj
            · rw [hj, hGG, hGG, if_pos rfl, if_pos rfl]
              have := div_nonneg (hQnn (0+1) (t+1)) (by linarith : (0:ℝ) ≤ 4 * c)
              linarith
            · have h1 := hGGQ j t hj
              have h2 := hGGQ j (t+1) hj
              have hid : p * (Q j t / (4*c)) + (1 - p) * (Q j (t+1) / (4*c)) = Q (j+1) (t+1) / (4*c) := by
                rw [hQ, hQ, hQ]; push_cast; field_simp; ring
              linarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 h1p]
          have hG0 : ∀ j, p + GG j 0 ≤ GG (j+1) 0 := by
            intro j
            have e1 : GG (j+1) 0 = ((j+1 : ℕ) : ℝ) * p := by rw [hGG, if_neg (by omega), if_pos rfl]
            have e2 : GG j 0 = (j : ℝ) * p := by
              rw [hGG]; by_cases hj : j = 0
              · rw [if_pos hj, hj]; simp
              · rw [if_neg hj, if_pos rfl]
            rw [e1, e2]; push_cast; linarith
          have hALG : ∀ vs : List (Fin (m+n*K)), vs.Pairwise (fun v w => w.val < m → v.val < m) → ∀ A,
              G.algFrom (greedyBox chG) vs A ≤
                (xc A : ℝ) + GG (vs.countP (fun v => decide (v.val < m))) (xc A) := by
            intro vs
            induction vs with
            | nil => intro _ A; rw [halg0]; simp [hGG]
            | cons v vs ih =>
              intro hpw A
              rw [List.pairwise_cons] at hpw
              obtain ⟨hpv, hpw⟩ := hpw
              have ih' := ih hpw
              by_cases hv : v.val < m
              · rw [List.countP_cons_of_pos (by simpa using hv)]
                cases hch : chG A v with
                | none =>
                  rw [halgN chG v vs A hch]
                  have hx0 : xc A = 0 := by
                    by_contra hne
                    obtain ⟨x, hxA, hxn⟩ := hxcpos A (Nat.pos_of_ne_zero hne)
                    exact hchG2 A v hch x hxA ((hadj x v).2 (Or.inl ⟨hv, Or.inl hxn⟩))
                  have i2 := ih' A
                  rw [hx0] at i2 ⊢
                  have := hG0 (vs.countP (fun v => decide (v.val < m)))
                  push_cast at i2 ⊢
                  linarith
                | some u =>
                  obtain ⟨huA, huadj⟩ := hchG1 A v u hch
                  rw [halgS chG v vs A u hch, hGp, if_pos huadj]
                  rcases Nat.eq_zero_or_pos (xc A) with hx0 | hxpos
                  · have hun := hxc0 A hx0 u huA
                    have he := hxcY A u hun
                    have i1 := ih' (A.erase u)
                    have i2 := ih' A
                    rw [he, hx0] at i1
                    rw [hx0] at i2
                    rw [hx0]
                    have := hG0 (vs.countP (fun v => decide (v.val < m)))
                    push_cast at i1 i2 ⊢
                    linarith [mul_le_mul_of_nonneg_left i1 hp0.le, mul_le_mul_of_nonneg_left i2 h1p]
                  · have hun : u.val < n := hchG3 A v u hch (by
                      obtain ⟨x, hxA, hxn⟩ := hxcpos A hxpos
                      exact ⟨x, hxA, hxn, (hadj x v).2 (Or.inl ⟨hv, Or.inl hxn⟩)⟩)
                    have he := hxcX A u huA hun
                    obtain ⟨t, ht⟩ : ∃ t, xc (A.erase u) = t := ⟨_, rfl⟩
                    have hxA : xc A = t + 1 := by omega
                    have i1 := ih' (A.erase u)
                    have i2 := ih' A
                    rw [ht] at i1
                    rw [hxA] at i2
                    rw [hxA]
                    have := hstepG (vs.countP (fun v => decide (v.val < m))) t
                    push_cast at i1 i2 ⊢
                    linarith [mul_le_mul_of_nonneg_left i1 hp0.le, mul_le_mul_of_nonneg_left i2 h1p]
              · have hall : ∀ w ∈ vs, ¬ w.val < m := fun w hw hw' => hv (hpv w hw hw')
                have hc0 : vs.countP (fun v => decide (v.val < m)) = 0 := by
                  rw [List.countP_eq_zero]; intro w hw; simpa using hall w hw
                rw [List.countP_cons_of_neg (by simpa using hv), hc0]
                have ih0 : ∀ A, G.algFrom (greedyBox chG) vs A ≤ (xc A : ℝ) := by
                  intro A; have := ih' A; rw [hc0, hGG, if_pos rfl] at this; linarith
                rw [hGG, if_pos rfl, add_zero]
                cases hch : chG A v with
                | none => rw [halgN chG v vs A hch]; exact ih0 A
                | some u =>
                  obtain ⟨huA, huadj⟩ := hchG1 A v u hch
                  rw [halgS chG v vs A u hch, hGp, if_pos huadj]
                  have hun : u.val < n := by
                    rw [hadj] at huadj
                    rcases huadj with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact absurd h1 hv
                    · rw [h2]; exact Nat.mod_lt _ hnpos
                  have he := hxcX A u huA hun
                  have i1 := ih0 (A.erase u)
                  have i2 := ih0 A
                  have he' : ((xc (A.erase u)) : ℝ) + 1 = xc A := by exact_mod_cast he
                  have he'' := congrArg (fun t => p * t) he'
                  linarith [mul_le_mul_of_nonneg_left i1 hp0.le, mul_le_mul_of_nonneg_left i2 h1p]
          -- counting
          have hconv : ∀ P : Fin (m+n*K) → Prop, ∀ _ : DecidablePred P,
              (List.finRange (m+n*K)).countP (fun v => decide (P v)) = (Finset.univ.filter P).card := by
            intro P _
            rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
              List.toFinset_filter, List.toFinset_finRange]
            simp only [decide_eq_true_eq]
          have hcntm : (List.finRange (m+n*K)).countP (fun v => decide (v.val < m)) = m := by
            rw [hconv (fun v => v.val < m) inferInstance]
            have : (Finset.univ.filter (fun v : Fin (m+n*K) => v.val < m)).map Fin.valEmbedding =
                Finset.range m := by
              ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.valEmbedding_apply, Finset.mem_range]
              constructor
              · rintro ⟨a, h1, rfl⟩; exact h1
              · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
            rw [← Finset.card_map, this, Finset.card_range]
          have hxcU : xc Finset.univ = n := by
            rw [hxc]
            have : (Finset.univ.filter (fun u : Fin (n+m) => u.val < n)).map Fin.valEmbedding =
                Finset.range n := by
              ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.valEmbedding_apply, Finset.mem_range]
              constructor
              · rintro ⟨a, h1, rfl⟩; exact h1
              · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
            rw [← Finset.card_map, this, Finset.card_range]
          have hcX : ∀ u : Fin (n+m), u.val < n →
              K ≤ (List.finRange (m+n*K)).countP (fun v => decide (des v = u)) := by
            intro u hu
            rw [hconv (fun v => des v = u) inferInstance]
            have hlt : ∀ r : Fin K, m + (n * r.val + u.val) < m + n * K := by
              intro r
              have h1 : n * r.val + n ≤ n * K := by
                have := r.isLt
                calc n * r.val + n = n * (r.val + 1) := by ring
                  _ ≤ n * K := Nat.mul_le_mul_left _ this
              exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu (n * r.val)) h1) m
            have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin K)))
              (t := Finset.univ.filter (fun v : Fin (m+n*K) => des v = u))
              (fun r => (⟨m + (n * r.val + u.val), hlt r⟩ : Fin (m+n*K))) ?_ ?_
            · simpa using this
            · intro r _
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
              apply Fin.ext
              rw [hdes2 _ (by simp)]
              simp only [Nat.add_sub_cancel_left, Nat.mul_add_mod]
              exact Nat.mod_eq_of_lt hu
            · intro r1 _ r2 _ h
              simp only [Fin.mk.injEq] at h
              apply Fin.ext
              have : n * r1.val = n * r2.val := Nat.add_right_cancel (Nat.add_left_cancel h)
              exact Nat.eq_of_mul_eq_mul_left hnpos this
          have hcY : ∀ u : Fin (n+m), ¬ u.val < n →
              1 ≤ (List.finRange (m+n*K)).countP (fun v => decide (des v = u)) := by
            intro u hu
            rw [hconv (fun v => des v = u) inferInstance]
            apply Finset.card_pos.2
            have hu2 := u.isLt
            refine ⟨⟨u.val - n, by omega⟩, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply Fin.ext
            rw [hdes1 _ (by simp only; omega)]
            simp only; omega
          -- OPT lower bound
          have hq0 : 0 ≤ 1 - p := h1p
          have hq1 : 1 - p ≤ 1 := by linarith
          have hOPT1 := hOPTge _ (List.nodup_finRange _)
          have hOPT2 := hPsi (List.finRange (m+n*K)) Finset.univ
          have hOPT3 : (n:ℝ) * (1 - (1-p)^K) + m * p ≤
              ∑ u ∈ (Finset.univ : Finset (Fin (n+m))),
                (1 - (1 - p) ^ ((List.finRange (m+n*K)).countP (fun v => decide (des v = u)))) := by
            have hle : ∀ u ∈ (Finset.univ : Finset (Fin (n+m))),
                (if u.val < n then 1 - (1-p)^K else p) ≤
                  1 - (1 - p) ^ ((List.finRange (m+n*K)).countP (fun v => decide (des v = u))) := by
              intro u _
              split_ifs with hu
              · have := pow_le_pow_of_le_one hq0 hq1 (hcX u hu); linarith
              · have := pow_le_pow_of_le_one hq0 hq1 (hcY u hu); rw [pow_one] at this; linarith
            refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hle)
            rw [Fin.sum_univ_add]
            simp only [Fin.coe_castAdd, Fin.is_lt, if_true, Fin.coe_natAdd,
              show ∀ j : Fin m, ¬ (n + j.val < n) from fun j => by omega, if_false,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          -- Bernoulli
          have hqK : (1-p)^K * (1 + K*p) ≤ 1 := by
            have h1 := one_add_mul_le_pow (a := p) (by linarith) K
            have h2 : (1-p)^K * (1+p)^K ≤ 1 := by
              rw [← mul_pow]
              exact pow_le_one₀ (by nlinarith only [hp0, hp1]) (by nlinarith only [hp0, hp1])
            calc (1-p)^K * (1 + K*p) ≤ (1-p)^K * (1+p)^K :=
                  mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0 _)
              _ ≤ 1 := h2
          have hKR : (K:ℝ) = 2 * m := by rw [hK]; push_cast; ring
          have hqKnn : 0 ≤ (1-p)^K := pow_nonneg hq0 _
          have hOPTL : 2 * ((k:ℝ) * k) - k - 1 ≤ G.OPT := by
            have e1 : (K:ℝ) * p = 2 * lam := by rw [hKR, mul_assoc, hmp]
            rw [e1] at hqK
            have e2 : (k:ℝ) * k * (1-p)^K ≤ 1 := by
              have : (k:ℝ) * k ≤ 1 + 2 * lam := by rw [hlam]; linarith only [sq_nonneg ((k:ℝ) - 1)]
              linarith only [mul_le_mul_of_nonneg_right this hqKnn, hqK]
            rw [hmp, hnR] at hOPT3
            rw [hlam] at hOPT3
            linarith only [hOPT1, hOPT2, hOPT3, e2]
          -- ALG upper bound
          have hALG1 := hALG (List.finRange (m+n*K))
            ((List.pairwise_lt_finRange _).imp (fun {v w} hvw hw => lt_trans (Fin.lt_def.1 hvw) hw))
            Finset.univ
          rw [hcntm, hxcU] at hALG1
          have hGmn : GG m n ≤ (k:ℝ) / 4 := by
            refine le_trans (hGGQ m n hmpos) ?_
            have hQmn : Q m n ≤ (k:ℝ) * k := by
              rw [hQ, hmp]
              have e : lam - (n:ℝ) + c = 0 := by rw [hlam, hnR, hc]; ring
              rw [e]
              linarith only [mul_nonneg (by linarith only [hlampos] : (0:ℝ) ≤ lam) hp0.le, hlam, hkR]
            rw [div_le_div_iff₀ (by linarith only [hc0]) (by norm_num), hc]
            linarith only [hQmn]
          refine ⟨n + m, m + n * K, G, p, chG, List.finRange (m + n * K), by omega, by omega, hp0, ?_, ?_,
            hGw, hGs, ?_, List.nodup_finRange _, List.mem_finRange,
            by nlinarith only [hOPTL, hkR], ?_⟩
          · rw [← hlam, hpdef]
            push_cast
            rw [div_le_div_iff₀ hmR (by positivity)]
            have : (n:ℝ) ≤ m := by exact_mod_cast hnm
            nlinarith only [this, hlampos, mul_nonneg (by linarith only [hlampos] : (0:ℝ) ≤ lam)
              (by linarith only [this] : (0:ℝ) ≤ m - n)]
          · intro u v; rw [hGp]; split_ifs
            · right; rfl
            · left; rfl
          · intro A v
            refine ⟨fun u h => ?_, fun h u hu => ?_⟩
            · obtain ⟨h1, h2⟩ := hchG1 A v u h
              rw [hGp, if_pos h2]; exact ⟨h1, hp0⟩
            · rw [hGp, if_neg (hchG2 A v h u hu)]
          · show G.algFrom (greedyBox chG) (List.finRange (m + n * K)) Finset.univ ≤ (1 / 2 + ε) * G.OPT
            have hfin : (n:ℝ) + (k:ℝ) / 4 ≤ (1/2 + ε) * (2 * ((k:ℝ) * k) - k - 1) := by
              rw [hnR]
              have hk3 : (0:ℝ) ≤ k * k - k - 1 := by nlinarith only [hkR]
              nlinarith only [mul_nonneg hε.le hk3, mul_le_mul_of_nonneg_right hkε
                (by linarith only [hkR] : (0:ℝ) ≤ k), hkR]
            have hm1 := mul_le_mul_of_nonneg_left hOPTL (by linarith only [hε] : (0:ℝ) ≤ 1/2 + ε)
            have hcast : ((n:ℕ):ℝ) = (n:ℝ) := rfl
            linarith only [hALG1, hGmn, hfin, hm1]
