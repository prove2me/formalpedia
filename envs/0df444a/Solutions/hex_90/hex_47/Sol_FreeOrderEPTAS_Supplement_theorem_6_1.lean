-- Prove2me | solution 1 for FreeOrderEPTAS.Supplement.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:14:49.831968+00:00
-- url     : https://prove2.me/submissions/57d17e5f-d501-4510-94ef-d3b38b8352f2

import Mathlib
import Definitions.hex_47.hex_2e.Def_FreeOrderEPTAS_Supplement_pandoraReduce
import Definitions.hex_49.hex_fa.Def_FreeOrderEPTAS_OPT
import Definitions.hex_16.hex_e7.Def_FreeOrderEPTAS_orc

open FreeOrderEPTAS
open FreeOrderEPTAS.Supplement

/-- Theorem 6.1 (arXiv:2007.13121v3, p.31): given oracle access to an `α`-approximation for
Free-Order Prophets, there is a polynomial-time `α`-approximation for Pandora's Box with Commitment.

For universal constants `C` and `d`: for every `α ≥ 0`, every instance `(X, c)` with `n` boxes and
every oracle `A` that, on the oracle `E[max{Z_i, v}]` of any Free-Order Prophets instance `Z` with `n` variables,
returns (on every outcome) a permutation `σ` with `α · OPT(Z) ≤ V_Z(σ)`, every outcome of the
reduction `pandoraReduce` — which reaches `X` only through its counted oracle, reads `κ`, and calls
`A` exactly once (charged one unit) — is a solution with expected utility at least
`α · OPT(X, c)`, at a counted cost of at most `C · (n + 1)^d`. -/
theorem solution :
    ∃ C d : ℕ, ∀ (α : ℝ), 0 ≤ α → ∀ (n : ℕ) (P : PandoraInstance n)
      (A : (Fin n → ℝ → ℝ) → Prog (Equiv.Perm (Fin n))),
      (∀ (Z : Instance n), ∀ r ∈ ((A (orc Z)).run 0).support, α * OPT Z ≤ V Z r.1) →
      ∀ r ∈ ((pandoraReduce (oracleCall A) (orc P.X) (kappa P) P.c).run 0).support,
        α * pandoraOPT P ≤ pandoraValue P r.1 ∧ r.2.total ≤ C * (n + 1) ^ d := by
          open MeasureTheory in
          (
          have L1 (n : ℕ) (o : Fin n → ℝ → ℝ) (κ : Fin n → WithTop ℝ) (c : Fin n → ℝ)
              (A : (Fin n → ℝ → ℝ) → Prog (Equiv.Perm (Fin n))) :
              ∀ r ∈ ((pandoraReduce (oracleCall A) o κ c).run 0).support,
                ∃ r' ∈ ((A (yOracle o κ c)).run 0).support,
                  r.1 = convertWith κ (fun s => ((List.finRange n).drop (s.val + 1)).foldr
                    (fun j v => yOracle o κ c (r'.1 j) v) 0) r'.1 ∧ r.2.total ≤ 13 * (n + 1) ^ 2 := by
            have hT : ∀ (k : ℕ) (s : Cost), (tick k).run s = PMF.pure ((), { s with ops := s.ops + k }) := by
              intro k s; rfl
            have hO : ∀ {α : Type} (k : ℕ) (a : α) (s : Cost), (opn k a).run s = PMF.pure (a, { s with ops := s.ops + k }) := by
              intro α k a s; rw [opn, StateT.run_bind, hT]; exact PMF.pure_bind _ _
            have hC : ∀ (j : Fin n) (v : ℝ) (s : Cost), (callOrc o j v).run s = PMF.pure (o j v, { s with oracle := s.oracle + 1 }) := by
              intro j v s; rw [callOrc, StateT.run_bind]; exact PMF.pure_bind _ _
            have hB : ∀ {α β : Type} (x : Prog α) (f : α → Prog β) (s : Cost), (x >>= f).run s = (x.run s).bind (fun p => (f p.1).run p.2) := by
              intro α β x f s; rfl
            have hP : ∀ {α : Type} (a : α) (s : Cost), (pure a : Prog α).run s = PMF.pure (a, s) := by
              intro α a s; rfl
            have hY : ∀ j v (s : Cost), ∀ r ∈ ((callY o κ c j v).run s).support,
                r.1 = yOracle o κ c j v ∧ r.2.total ≤ s.total + 6 := by
              intro j v s r hr
              simp only [callY, hB, hO, hT, PMF.pure_bind] at hr
              split_ifs at hr with h1 h2 h3 <;>
                simp only [hB, hO, hC, PMF.pure_bind, PMF.mem_support_pure_iff] at hr <;>
                subst hr <;> simp [yOracle, Cost.total, *] <;> omega
            have hF : ∀ (σ : Equiv.Perm (Fin n)) (l : List (Fin n)) (acc : List ℝ) (s : Cost),
                ∀ r ∈ ((foldP l (fun acc s => do
                    let j ← opn 1 (σ s)
                    let v ← callY o κ c j (acc.headD 0)
                    opn 1 (v :: acc)) acc).run s).support,
                  r.1 = l.foldl (fun acc x => yOracle o κ c (σ x) (acc.headD 0) :: acc) acc ∧
                    r.2.total ≤ s.total + 9 * l.length := by
              intro σ l
              induction l with
              | nil =>
                intro acc s r hr
                simp only [foldP, hP, PMF.mem_support_pure_iff] at hr
                subst hr; simp
              | cons x l ih =>
                intro acc s r hr
                simp only [foldP, hB, hT, hO, PMF.pure_bind, PMF.mem_support_bind_iff] at hr
                obtain ⟨a, ⟨p, hp, ha⟩, hr⟩ := hr
                rw [PMF.mem_support_pure_iff] at ha
                subst ha
                obtain ⟨hp1, hp2⟩ := hY _ _ _ p hp
                obtain ⟨h1, h2⟩ := ih _ _ r hr
                refine ⟨by rw [h1, hp1]; rfl, ?_⟩
                simp only [Cost.total, List.length_cons] at h2 hp2 ⊢
                omega
            have hL : ∀ (g : Fin n → ℝ → ℝ) (L : List (Fin n)) (i : ℕ),
                (L.reverse.foldl (fun acc x => g x (acc.headD 0) :: acc) [0]).getD i 0 = (L.drop i).foldr g 0 := by
              intro g L
              rw [List.foldl_reverse]
              induction L with
              | nil => intro i; rcases i with _ | i <;> simp
              | cons x L ih =>
                intro i
                rcases i with _ | i
                · have := ih 0
                  rw [List.drop_zero] at this
                  simp only [List.drop_zero, List.foldr_cons, List.getD_cons_zero]
                  rw [← this]
                  congr 1
                  cases List.foldr (fun x y => g x (y.headD 0) :: y) [0] L <;> rfl
                · simpa using ih i
            have hOC : ∀ (y : Fin n → ℝ → ℝ) (s : Cost), (oracleCall A y).run s =
                ((A y).run 0).bind (fun r => PMF.pure (r.1, { s with ops := s.ops + 1 })) := by
              intro y s; rfl
            intro r hr
            simp only [pandoraReduce, hB, hOC, thresholdsP, hT, hP, PMF.pure_bind, PMF.bind_bind,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
            obtain ⟨a, ha, b, hb, rfl⟩ := hr
            obtain ⟨hb1, hb2⟩ := hF a.1 _ _ _ b hb
            refine ⟨a, ha, ?_, ?_⟩
            · show convertWith κ _ a.1 = convertWith κ _ a.1
              congr 1
              funext s
              rw [hb1]
              exact hL (fun j v => yOracle o κ c (a.1 j) v) _ _
            · have e1 : Cost.ops 0 = 0 := rfl
              have e2 : Cost.oracle 0 = 0 := rfl
              have e3 : Cost.lpCalls 0 = 0 := rfl
              have e4 : Cost.rndCalls 0 = 0 := rfl
              rw [List.length_reverse, List.length_finRange] at hb2
              simp only [Cost.total, e1, e2, e3, e4] at hb2 ⊢
              nlinarith

          have L2 (n : ℕ) (P : PandoraInstance n) :
              (∀ i (h : kappa P i ≠ ⊤), ∫ x, max (x - (kappa P i).untop h) 0 ∂(P.X.μ i) = P.c i) ∧
              yOracle (orc P.X) (kappa P) P.c = orc (Ylaw P) := by
            have hint : ∀ i (k : ℝ), Integrable (fun x : ℝ => max (x - k) 0) (P.X.μ i) := by
              intro i k
              have h1 : Integrable (fun x : ℝ => x - k) (P.X.μ i) :=
                (P.X.integrable i).sub (integrable_const k)
              exact h1.sup (integrable_const (0:ℝ))
            have hintv : ∀ i (v : ℝ), Integrable (fun x : ℝ => max x v) (P.X.μ i) := by
              intro i v
              exact (P.X.integrable i).sup (integrable_const v)
            have hnn : ∀ i, ∀ᵐ x ∂(P.X.μ i), 0 ≤ x := by
              intro i
              rw [ae_iff]
              simp only [not_le]
              exact P.X.nonneg i
            have h1 : ∀ i (h : kappa P i ≠ ⊤), ∫ x, max (x - (kappa P i).untop h) 0 ∂(P.X.μ i) = P.c i := by
              intro i h
              set μ := P.X.μ i with hμ
              set f : ℝ → ℝ := fun k => ∫ x, max (x - k) 0 ∂μ with hf
              have hc0 : P.c i ≠ 0 := by
                intro hc; apply h; simp [kappa, hc]
              have hcpos : 0 < P.c i := lt_of_le_of_ne (P.c_nonneg i) (Ne.symm hc0)
              have hk : (kappa P i).untop h = sInf {k : ℝ | f k ≤ P.c i} := by
                have : kappa P i = ((sInf {k : ℝ | f k ≤ P.c i} : ℝ) : WithTop ℝ) := by
                  simp only [kappa, hc0, if_false]; rfl
                simp [this]
              rw [hk]
              -- Lipschitz
              have hlip : ∀ k k', |f k - f k'| ≤ |k - k'| := by
                intro k k'
                have : f k - f k' = ∫ x, (max (x - k) 0 - max (x - k') 0) ∂μ := by
                  simp only [hf]; rw [integral_sub (hint i k) (hint i k')]
                rw [this]
                have := norm_integral_le_of_norm_le_const (μ := μ)
                  (f := fun x => max (x - k) 0 - max (x - k') 0) (C := |k - k'|)
                  (Filter.Eventually.of_forall fun x => by
                    simp only [Real.norm_eq_abs]
                    have := abs_max_sub_max_le_abs (x - k) (x - k') 0
                    simpa [abs_sub_comm] using this.trans (le_of_eq (by rw [abs_sub_comm]; congr 1; ring)))
                simpa [Real.norm_eq_abs] using this
              have hcont : Continuous f := by
                have : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun k k' => by
                  simpa [Real.dist_eq] using hlip k k'
                exact this.continuous
              have hlow : ∀ k, (∫ x, x ∂μ) - k ≤ f k := by
                intro k
                have hX : Integrable (fun x : ℝ => x) μ := P.X.integrable i
                have : ∫ x, (x - k) ∂μ ≤ f k :=
                  integral_mono (hX.sub (integrable_const k)) (hint i k)
                    (fun x => le_max_left _ _)
                rw [integral_sub hX (integrable_const k)] at this
                simpa using this
              have hlim : Filter.Tendsto f Filter.atTop (nhds 0) := by
                have := tendsto_integral_filter_of_dominated_convergence (μ := μ)
                  (F := fun k x => max (x - k) 0) (f := fun _ => (0:ℝ)) (l := Filter.atTop)
                  (bound := fun x => |x|)
                  (Filter.Eventually.of_forall fun k => (hint i k).aestronglyMeasurable)
                  (by
                    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with k hk
                    filter_upwards [hnn i] with x hx
                    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), abs_of_nonneg hx]
                    exact max_le (by linarith) hx)
                  (P.X.integrable i).abs
                  (Filter.Eventually.of_forall fun x => by
                    apply tendsto_const_nhds.congr'
                    filter_upwards [Filter.eventually_ge_atTop x] with k hk
                    simp [hk])
                simpa using this
              have hne : {k : ℝ | f k ≤ P.c i}.Nonempty := by
                obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hcpos)).exists
                exact ⟨k, hk.le⟩
              have hbdd : BddBelow {k : ℝ | f k ≤ P.c i} := by
                refine ⟨(∫ x, x ∂μ) - P.c i, fun k hk => ?_⟩
                have := hlow k
                change f k ≤ P.c i at hk
                linarith
              have hclosed : IsClosed {k : ℝ | f k ≤ P.c i} := isClosed_le hcont continuous_const
              have hmem := hclosed.csInf_mem hne hbdd
              set κ := sInf {k : ℝ | f k ≤ P.c i}
              refine le_antisymm hmem ?_
              by_contra hlt'
              have hlt := not_le.mp hlt'
              set δ := (P.c i - f κ) / 2
              have hδ : 0 < δ := by simp only [δ]; linarith
              have h2 : f (κ - δ) ≤ P.c i := by
                have := hlip (κ - δ) κ
                rw [abs_le] at this
                have : |κ - δ - κ| = δ := by rw [show κ - δ - κ = -δ by ring, abs_neg, abs_of_pos hδ]
                simp only [δ] at *
                linarith
              have := csInf_le hbdd h2
              linarith
            refine ⟨h1, ?_⟩
            funext i v
            have hY : orc (Ylaw P) i v = ∫ x, max (yMap (kappa P i) x) v ∂(P.X.μ i) := by
              simp only [orc, Ylaw]
              rw [integral_map (measurable_yMap _).aemeasurable
                ((continuous_id.max continuous_const).aestronglyMeasurable (f := fun x : ℝ => max x v))]
            rw [hY]
            simp only [yOracle, orc]
            by_cases hT : kappa P i = ⊤
            · simp [hT, yMap]
            · rw [dif_neg hT]
              set k := (kappa P i).untop hT with hkdef
              have hyk : ∀ x, yMap (kappa P i) x = max (min x k) 0 := by
                intro x; simp [yMap, hT, hkdef]
              simp_rw [hyk]
              by_cases hneg : k < 0
              · rw [if_pos hneg]
                have : ∀ x, max (max (min x k) 0) v = max 0 v := by
                  intro x
                  rw [max_eq_right ((min_le_right _ _).trans hneg.le)]
                simp_rw [this]
                simp
              · rw [if_neg hneg]
                have hk0 : 0 ≤ k := not_lt.mp hneg
                by_cases hv : v < k
                · rw [if_pos hv]
                  have hae : (fun x => max (max (min x k) 0) v) =ᵐ[P.X.μ i]
                      fun x => max x v - max (x - k) 0 := by
                    filter_upwards [hnn i] with x hx
                    rw [max_eq_left (le_min hx hk0)]
                    rcases le_or_gt x k with hxk | hxk
                    · rw [min_eq_left hxk, max_eq_right (by linarith : x - k ≤ 0)]; ring
                    · rw [min_eq_right hxk.le, max_eq_left hv.le, max_eq_left (by linarith : 0 ≤ x - k),
                        max_eq_left (by linarith : v ≤ x)]; ring
                  rw [integral_congr_ae hae, integral_sub (hintv i v) (hint i k), h1 i hT]
                · rw [if_neg hv]
                  have hvk : k ≤ v := not_lt.mp hv
                  have : ∀ x, max (max (min x k) 0) v = v := by
                    intro x
                    exact max_eq_right (max_le ((min_le_right _ _).trans hvk) (hk0.trans hvk))
                  simp_rw [this]
                  simp

          have L3a (n : ℕ) (μ : Fin n → Measure ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
              (hint : ∀ i, Integrable id (μ i)) (c : Fin n → ℝ) (τ : StoppingRule n) :
              ∫ x, (reward τ 1 x - costPaid c 1 τ x) ∂(Measure.pi μ) ≤
                (List.finRange n).foldr (fun s v => (∫ x, max x v ∂(μ s)) - c s) 0 := by
            have hmeasF : ∀ (m : ℕ) (c : Fin m → ℝ) (τ : StoppingRule m),
                Measurable (fun x => reward τ 1 x - costPaid c 1 τ x) := by
              intro m c τ
              have hgen : ∀ (l : List (Fin m)) (Φ : Option (Fin m) → (Fin m → ℝ) → ℝ),
                  (∀ o, Measurable (Φ o)) →
                  Measurable (fun x => Φ (l.find? (fun t => τ.stop t (observed 1 x t))) x) := by
                intro l Φ hΦ
                induction l with
                | nil => simpa using hΦ none
                | cons a l ih =>
                  have hset : MeasurableSet {x : Fin m → ℝ | τ.stop a (observed 1 x a) = true} := by
                    have : Measurable (fun x : Fin m → ℝ => observed 1 x a) := by
                      unfold observed; fun_prop
                    exact ((τ.measurable_stop a).comp this) (measurableSet_singleton true)
                  have : (fun x => Φ ((a :: l).find? (fun t => τ.stop t (observed 1 x t))) x) =
                      fun x => if τ.stop a (observed 1 x a) = true then Φ (some a) x
                        else Φ (l.find? (fun t => τ.stop t (observed 1 x t))) x := by
                    funext x; rw [List.find?_cons]; cases τ.stop a (observed 1 x a) <;> simp
                  rw [this]; exact Measurable.ite hset (hΦ _) ih
              have := hgen (List.finRange m) (fun o x => match o with
                | some t => x t - ∑ s ∈ Finset.Iic t, c s
                | none => 0 - ∑ s, c s) (by intro o; cases o <;> simp <;> fun_prop)
              convert this using 1
              funext x
              unfold reward costPaid stopTime
              cases (List.finRange m).find? (fun t => τ.stop t (observed 1 x t)) <;> simp
            have hbound : ∀ (m : ℕ) (c : Fin m → ℝ) (τ : StoppingRule m) (x : Fin m → ℝ),
                |reward τ 1 x - costPaid c 1 τ x| ≤ ∑ i, |x i| + ∑ i, |c i| := by
              intro m c τ x
              unfold reward costPaid
              cases stopTime τ 1 x with
              | none =>
                simp only [zero_sub, abs_neg]
                have := Finset.abs_sum_le_sum_abs c Finset.univ
                have : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
                linarith
              | some t =>
                simp only [Equiv.Perm.one_apply]
                have h1 := abs_sub (x t) (∑ s ∈ Finset.Iic t, c s)
                have h2 := Finset.abs_sum_le_sum_abs c (Finset.Iic t)
                have h3 : ∑ s ∈ Finset.Iic t, |c s| ≤ ∑ s, |c s| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => abs_nonneg _)
                have h4 : |x t| ≤ ∑ i, |x i| :=
                  Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ t)
                linarith
            have hI : ∀ (m : ℕ) (μ : Fin m → Measure ℝ), (∀ i, IsProbabilityMeasure (μ i)) →
                (∀ i, Integrable id (μ i)) → ∀ (c : Fin m → ℝ) (τ : StoppingRule m),
                Integrable (fun x => reward τ 1 x - costPaid c 1 τ x) (Measure.pi μ) := by
              intro m μ hμ hint c τ
              have := hμ
              refine Integrable.mono' (g := fun x => ∑ i, |x i| + ∑ i, |c i|) ?_
                (hmeasF m c τ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
              · refine Integrable.add ?_ (integrable_const _)
                refine integrable_finsetSum _ (fun i _ => ?_)
                exact integrable_comp_eval (μ := μ) (i := i) (f := fun y : ℝ => |y|) (hint i).abs
              · rw [Real.norm_eq_abs]; exact hbound m c τ x
            have key : ∀ (m : ℕ) (μ : Fin m → Measure ℝ), (∀ i, IsProbabilityMeasure (μ i)) →
                (∀ i, Integrable id (μ i)) → ∀ (c : Fin m → ℝ) (τ : StoppingRule m),
                ∫ x, (reward τ 1 x - costPaid c 1 τ x) ∂(Measure.pi μ) ≤
                  (List.finRange m).foldr (fun s v => (∫ x, max x v ∂(μ s)) - c s) 0 := by
              intro m
              induction m with
              | zero =>
                intro μ hμ hint c τ
                simp [reward, costPaid, stopTime]
              | succ n ih =>
                intro μ hμ hint c τ
                have := hμ
                obtain ⟨τ', hτ'⟩ : ∃ τ' : ℝ → StoppingRule n, ∀ a t obs,
                    (τ' a).stop t obs = τ.stop t.succ (Fin.cons a obs) := by
                  refine ⟨fun a => ⟨fun t obs => τ.stop t.succ (Fin.cons a obs), fun t =>
                    (τ.measurable_stop t.succ).comp ?_⟩, fun _ _ _ => rfl⟩
                  refine measurable_pi_iff.2 (fun i => ?_)
                  refine Fin.cases ?_ (fun j => ?_) i
                  · simp only [Fin.cons_zero]; exact measurable_const
                  · simp only [Fin.cons_succ]; exact measurable_pi_apply j
                have hIic : ∀ t : Fin n,
                    ∑ s ∈ Finset.Iic t.succ, c s = c 0 + ∑ s ∈ Finset.Iic t, c s.succ := by
                  have h1 : ∀ {k : ℕ} (u : Fin k) (f : Fin k → ℝ),
                      ∑ s ∈ Finset.Iic u, f s = ∑ s, if s ≤ u then f s else 0 := by
                    intro k u f; rw [← Finset.sum_filter]; congr 1; ext; simp
                  intro t
                  rw [h1, h1, Fin.sum_univ_succ]
                  simp [Fin.succ_le_succ_iff]
                have hdec : ∀ a (y : Fin n → ℝ),
                    reward τ 1 (Fin.cons a y : Fin (n+1) → ℝ) - costPaid c 1 τ (Fin.cons a y) =
                      if τ.stop 0 (fun _ => a) = true then a - c 0
                      else (reward (τ' a) 1 y - costPaid (fun j => c j.succ) 1 (τ' a) y) - c 0 := by
                  intro a y
                  have hobs0 : observed 1 (Fin.cons a y : Fin (n+1) → ℝ) 0 = fun _ => a := by
                    funext s
                    obtain ⟨k, hk⟩ := s
                    have : k = 0 := by simp at hk; omega
                    subst this
                    rfl
                  have hobsS : ∀ t : Fin n, observed 1 (Fin.cons a y : Fin (n+1) → ℝ) t.succ =
                      Fin.cons a (observed 1 y t) := by
                    intro t; funext s
                    refine Fin.cases ?_ (fun j => ?_) s
                    · rfl
                    · rfl
                  have hst : stopTime τ 1 (Fin.cons a y : Fin (n+1) → ℝ) =
                      if τ.stop 0 (fun _ => a) = true then some 0
                      else (stopTime (τ' a) 1 y).map Fin.succ := by
                    unfold stopTime
                    rw [List.finRange_succ, List.find?_cons, List.find?_map, hobs0]
                    have : ((fun t => τ.stop t (observed 1 (Fin.cons a y : Fin (n+1) → ℝ) t)) ∘ Fin.succ)
                        = fun t => (τ' a).stop t (observed 1 y t) := by
                      funext t; simp only [Function.comp, hτ', hobsS]
                    rw [this]
                    cases τ.stop 0 (fun _ => a) <;> simp
                  unfold reward costPaid
                  rw [hst]
                  by_cases h0 : τ.stop 0 (fun _ => a) = true
                  · rw [if_pos h0, if_pos h0]
                    have hI0 : Finset.Iic (0 : Fin (n+1)) = {0} := by
                      ext j; simp [Fin.le_zero_iff]
                    simp [hI0]
                  · rw [if_neg h0, if_neg h0]
                    cases stopTime (τ' a) 1 y with
                    | none => simp [Fin.sum_univ_succ]; ring
                    | some t => simp [hIic]; ring
                set U' := (List.finRange n).foldr
                  (fun s v => (∫ x, max x v ∂(μ s.succ)) - c s.succ) 0 with hU'
                have hν : (Measure.pi fun j => μ (Fin.succAbove 0 j)) = Measure.pi fun j => μ j.succ := by
                  simp
                have hmp := measurePreserving_piFinSuccAbove μ 0
                rw [hν] at hmp
                set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0 with he
                have hmps := MeasurePreserving.symm e hmp
                have heq : ∀ a (y : Fin n → ℝ), e.symm (a, y) = Fin.cons a y := by
                  intro a y
                  simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply]
                  rfl
                have hFint : Integrable (fun p => reward τ 1 (e.symm p) - costPaid c 1 τ (e.symm p))
                    ((μ 0).prod (Measure.pi fun j => μ j.succ)) :=
                  hmps.integrable_comp_of_integrable (hI _ μ hμ hint c τ)
                have hpt : ∀ a, ∫ y, (reward τ 1 (e.symm (a, y)) - costPaid c 1 τ (e.symm (a, y)))
                    ∂(Measure.pi fun j => μ j.succ) ≤ max a U' - c 0 := by
                  intro a
                  simp only [heq, hdec]
                  by_cases h0 : τ.stop 0 (fun _ => a) = true
                  · simp only [h0, if_true, integral_const, probReal_univ, one_smul]
                    linarith [le_max_left a U']
                  · simp only [h0, Bool.false_eq_true, if_false]
                    rw [integral_sub (hI n _ (fun j => hμ _) (fun j => hint _) _ _) (integrable_const _),
                      integral_const, probReal_univ, one_smul]
                    have := ih (fun j => μ j.succ) (fun j => hμ _) (fun j => hint _) (fun j => c j.succ) (τ' a)
                    linarith [le_max_right a U']
                have hmaxint' : Integrable (fun a => max a U') (μ 0) :=
                  ((hint 0).sup (integrable_const U'))
                have hmaxint : Integrable (fun a => max a U' - c 0) (μ 0) :=
                  hmaxint'.sub (integrable_const _)
                calc ∫ x, (reward τ 1 x - costPaid c 1 τ x) ∂(Measure.pi μ)
                    = ∫ p, (reward τ 1 (e.symm p) - costPaid c 1 τ (e.symm p))
                        ∂((μ 0).prod (Measure.pi fun j => μ j.succ)) :=
                      (hmps.integral_comp' (fun x => reward τ 1 x - costPaid c 1 τ x)).symm
                  _ = ∫ a, ∫ y, (reward τ 1 (e.symm (a, y)) - costPaid c 1 τ (e.symm (a, y)))
                        ∂(Measure.pi fun j => μ j.succ) ∂(μ 0) := integral_prod _ hFint
                  _ ≤ ∫ a, (max a U' - c 0) ∂(μ 0) :=
                      integral_mono hFint.integral_prod_left hmaxint hpt
                  _ = (∫ a, max a U' ∂(μ 0)) - c 0 := by
                      rw [integral_sub hmaxint' (integrable_const _),
                        integral_const, probReal_univ, one_smul]
                  _ = (List.finRange (n+1)).foldr (fun s v => (∫ x, max x v ∂(μ s)) - c s) 0 := by
                      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
            exact key n μ hμ hint c τ

          have L3b (n : ℕ) (μ : Fin n → Measure ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
              (hint : ∀ i, Integrable id (μ i)) (c : Fin n → ℝ) (b : Fin n → Bool) (th : Fin n → ℝ)
              (τ : StoppingRule n)
              (hτ : ∀ t obs, τ.stop t obs = (b t || decide (th t ≤ obs (Fin.last t.val)))) :
              ∫ x, (reward τ 1 x - costPaid c 1 τ x) ∂(Measure.pi μ) =
                (List.finRange n).foldr
                  (fun s w => (∫ x, (if b s = true ∨ th s ≤ x then x else w) ∂(μ s)) - c s) 0 := by
            have hpt : ∀ (n : ℕ) (c : Fin (n+1) → ℝ) (b : Fin (n+1) → Bool) (th : Fin (n+1) → ℝ)
                (τ : StoppingRule (n+1))
                (hτ : ∀ t obs, τ.stop t obs = (b t || decide (th t ≤ obs (Fin.last t.val))))
                (τ' : StoppingRule n)
                (hτ' : ∀ t obs, τ'.stop t obs = (b t.succ || decide (th t.succ ≤ obs (Fin.last t.val))))
                (a : ℝ) (y : Fin n → ℝ),
                reward τ 1 (Fin.cons a y) - costPaid c 1 τ (Fin.cons a y) =
                  if b 0 = true ∨ th 0 ≤ a then a - c 0
                  else -c 0 + (reward τ' 1 y - costPaid (fun i => c i.succ) 1 τ' y) := by
              intro n c b th τ hτ τ' hτ' a y
              have hst : stopTime τ 1 (Fin.cons a y : Fin (n+1) → ℝ) =
                  if b 0 = true ∨ th 0 ≤ a then some 0 else (stopTime τ' 1 y).map Fin.succ := by
                unfold stopTime
                rw [List.finRange_succ, List.find?_cons, List.find?_map]
                have h0 : τ.stop 0 (observed 1 (Fin.cons a y : Fin (n+1) → ℝ) 0) =
                    decide (b 0 = true ∨ th 0 ≤ a) := by
                  rw [hτ]; simp [observed]
                have hs : ((fun t => τ.stop t (observed 1 (Fin.cons a y : Fin (n+1) → ℝ) t)) ∘ Fin.succ) =
                    fun t => τ'.stop t (observed 1 y t) := by
                  funext t
                  simp only [Function.comp, hτ, hτ', observed]
                  congr 3
                rw [h0, hs]
                by_cases h : b 0 = true ∨ th 0 ≤ a <;> simp [h]
              have hIic : ∀ t : Fin n, ∑ s ∈ Finset.Iic t.succ, c s = c 0 + ∑ s ∈ Finset.Iic t, c s.succ := by
                intro t
                rw [← Finset.filter_ge_eq_Iic, ← Finset.filter_ge_eq_Iic, Finset.sum_filter, Finset.sum_filter,
                  Fin.sum_univ_succ]
                simp [Fin.succ_le_succ_iff]
              unfold reward costPaid
              rw [hst]
              by_cases h : b 0 = true ∨ th 0 ≤ a
              · simp only [h, if_true]
                rw [← Finset.filter_ge_eq_Iic, Finset.sum_filter, Fin.sum_univ_succ]
                simp
              · rw [if_neg h, if_neg h]
                cases hs : stopTime τ' 1 y with
                | none => simp [Fin.sum_univ_succ]; ring
                | some t => simp [hIic]; ring
            have key : ∀ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, IsProbabilityMeasure (μ i)) →
                (∀ i, Integrable id (μ i)) → ∀ (c : Fin n → ℝ) (b : Fin n → Bool) (th : Fin n → ℝ)
                (τ : StoppingRule n),
                (∀ t obs, τ.stop t obs = (b t || decide (th t ≤ obs (Fin.last t.val)))) →
                Integrable (fun x => reward τ 1 x - costPaid c 1 τ x) (Measure.pi μ) ∧
                ∫ x, (reward τ 1 x - costPaid c 1 τ x) ∂(Measure.pi μ) =
                  (List.finRange n).foldr
                    (fun s w => (∫ x, (if b s = true ∨ th s ≤ x then x else w) ∂(μ s)) - c s) 0 := by
              intro n
              induction n with
              | zero =>
                intro μ hμ hint c b th τ hτ
                have h0 : (fun x => reward τ 1 x - costPaid c 1 τ x) = fun _ => (0:ℝ) := by
                  funext x
                  simp [reward, costPaid, stopTime]
                rw [h0]
                exact ⟨integrable_zero _ _ _, by simp⟩
              | succ n ih =>
                intro μ hμ hint c b th τ hτ
                let τ' : StoppingRule n :=
                  ⟨fun t obs => b t.succ || decide (th t.succ ≤ obs (Fin.last t.val)), by
                    intro t
                    apply measurable_to_bool
                    cases b t.succ
                    · simp only [Bool.false_or]
                      have : ((fun obs : Fin (t.val+1) → ℝ => decide (th t.succ ≤ obs (Fin.last t.val))) ⁻¹'
                          {true}) = {obs | th t.succ ≤ obs (Fin.last t.val)} := by
                        ext; simp
                      rw [this]; exact measurableSet_le measurable_const (measurable_pi_apply _)
                    · simp⟩
                obtain ⟨hI', hE'⟩ := ih (fun j => μ j.succ) (fun j => hμ j.succ) (fun j => hint j.succ)
                  (fun j => c j.succ) (fun j => b j.succ) (fun j => th j.succ) τ' (fun _ _ => rfl)
                set W' := (List.finRange n).foldr
                    (fun s w => (∫ x, (if (fun j => b j.succ) s = true ∨ (fun j => th j.succ) s ≤ x
                      then x else w) ∂((fun j => μ j.succ) s)) - (fun j => c j.succ) s) 0 with hW'
                set g' := fun y => reward τ' 1 y - costPaid (fun i => c i.succ) 1 τ' y with hg'
                set ν := Measure.pi (fun j : Fin n => μ j.succ) with hν
                have hmp := measurePreserving_piFinSuccAbove μ 0
                have hνeq : (Measure.pi fun j => μ (Fin.succAbove 0 j)) = ν := by
                  simp [hν]
                rw [hνeq] at hmp
                set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0 with he
                let S : Set ℝ := {a | b 0 = true ∨ th 0 ≤ a}
                have hS : MeasurableSet S := by
                  by_cases hb : b 0 = true
                  · have : S = Set.univ := by ext; simp [S, hb]
                    rw [this]; exact MeasurableSet.univ
                  · have : S = Set.Ici (th 0) := by ext; simp [S, hb]
                    rw [this]; exact measurableSet_Ici
                let F : ℝ × (Fin n → ℝ) → ℝ := fun p => if b 0 = true ∨ th 0 ≤ p.1 then p.1 - c 0 else -c 0 + g' p.2
                have hfun : (fun x => reward τ 1 x - costPaid c 1 τ x) ∘ e.symm = F := by
                  funext p
                  simp only [Function.comp, he, MeasurableEquiv.piFinSuccAbove_symm_apply]
                  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero']
                  exact hpt n c b th τ hτ τ' (fun _ _ => rfl) p.1 p.2
                have hF : Integrable F ((μ 0).prod ν) := by
                  let h1 : ℝ → ℝ := fun a => if b 0 = true ∨ th 0 ≤ a then a - c 0 else -c 0
                  let k : ℝ → ℝ := fun a => if b 0 = true ∨ th 0 ≤ a then 0 else 1
                  have hFeq : F = fun p => h1 p.1 + k p.1 * g' p.2 := by
                    funext p
                    simp only [F, h1, k]
                    split_ifs <;> ring
                  have hh1m : Measurable h1 := Measurable.ite hS (measurable_id.sub_const _) measurable_const
                  have hkm : Measurable k := Measurable.ite hS measurable_const measurable_const
                  have hh1 : Integrable h1 (μ 0) := by
                    refine Integrable.mono' (((hint 0).abs).add (integrable_const |c 0|))
                      hh1m.aestronglyMeasurable (ae_of_all _ fun a => ?_)
                    simp only [h1, Real.norm_eq_abs, Pi.add_apply, id]
                    split_ifs
                    · exact abs_sub _ _
                    · rw [abs_neg]; linarith [abs_nonneg a]
                  have hk : Integrable k (μ 0) := by
                    refine Integrable.mono' (integrable_const (1:ℝ)) hkm.aestronglyMeasurable
                      (ae_of_all _ fun a => ?_)
                    simp only [k, Real.norm_eq_abs]
                    split_ifs <;> simp
                  rw [hFeq]
                  exact (hh1.comp_fst ν).add (hk.mul_prod hI')
                have hInt : Integrable (fun x => reward τ 1 x - costPaid c 1 τ x) (Measure.pi μ) := by
                  rw [← (hmp.integrable_comp_emb e.measurableEmbedding)] at hF
                  rw [← hfun] at hF
                  simpa [Function.comp_def] using hF
                refine ⟨hInt, ?_⟩
                have hI1 : ∫ x, (reward τ 1 x - costPaid c 1 τ x) ∂(Measure.pi μ) = ∫ p, F p ∂((μ 0).prod ν) := by
                  rw [← hmp.integral_comp' (f := e), ← hfun]
                  simp
                rw [hI1, integral_prod F hF]
                have hinner : ∀ a, ∫ y, F (a, y) ∂ν = (if b 0 = true ∨ th 0 ≤ a then a else W') - c 0 := by
                  intro a
                  by_cases h : b 0 = true ∨ th 0 ≤ a
                  · simp [F, h]
                  · simp only [F, h, if_false]
                    rw [integral_add (integrable_const _) hI', integral_const, ← hg', hE']
                    simp; ring
                simp_rw [hinner]
                have hA : Integrable (fun a => if b 0 = true ∨ th 0 ≤ a then a else W') (μ 0) := by
                  refine Integrable.mono' (((hint 0).abs).add (integrable_const |W'|))
                    (Measurable.ite hS measurable_id measurable_const).aestronglyMeasurable
                    (ae_of_all _ fun a => ?_)
                  simp only [Real.norm_eq_abs, Pi.add_apply, id]
                  split_ifs <;> linarith [abs_nonneg a, abs_nonneg W']
                rw [integral_sub hA (integrable_const _), integral_const]
                rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
                simp [hW']
            exact (key n μ hμ hint c b th τ hτ).2

          have L4 (n : ℕ) (μ : Fin n → Measure ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
              (σ : Equiv.Perm (Fin n)) :
              (∀ F : (Fin n → ℝ) → ℝ, ∫ x, F (fun t => x (σ t)) ∂(Measure.pi μ) =
                ∫ y, F y ∂(Measure.pi (fun t => μ (σ t)))) ∧
              (∀ (τ : StoppingRule n) (x : Fin n → ℝ), reward τ σ x = reward τ 1 (fun t => x (σ t))) ∧
              (∀ (c : Fin n → ℝ) (τ : StoppingRule n) (x : Fin n → ℝ),
                costPaid c σ τ x = costPaid (fun t => c (σ t)) 1 τ (fun t => x (σ t))) := by
            have hst : ∀ (τ : StoppingRule n) (x : Fin n → ℝ),
                stopTime τ σ x = stopTime τ 1 (fun t => x (σ t)) := fun τ x => rfl
            refine ⟨?_, ?_, ?_⟩
            · intro F
              have hmp := (measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ) μ σ).symm
              have key := hmp.integral_comp' F
              have he : ∀ x : Fin n → ℝ,
                  (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ).symm x = fun t => x (σ t) := by
                intro x; rfl
              simp only [he] at key
              exact key
            · intro τ x
              unfold reward
              rw [← hst]
              cases stopTime τ σ x <;> rfl
            · intro c τ x
              unfold costPaid
              rw [← hst]
              cases stopTime τ σ x with
              | some t => rfl
              | none => exact (Equiv.sum_comp σ c).symm

          have L5 (n : ℕ) (κ : Fin n → WithTop ℝ) (σ : Equiv.Perm (Fin n)) (F : Fin n → ℝ → ℝ)
              (H : Fin n → Bool → ℝ → ℝ → ℝ)
              (h1 : ∀ s : Fin n, ((((List.finRange n).drop (s.val + 1)).foldr F 0 : ℝ) : WithTop ℝ) ≤ κ (σ s) →
                H (σ s) false (((List.finRange n).drop (s.val + 1)).foldr F 0)
                  (((List.finRange n).drop (s.val + 1)).foldr F 0) =
                  F s (((List.finRange n).drop (s.val + 1)).foldr F 0))
              (h2 : ∀ s : Fin n, ¬ ((((List.finRange n).drop (s.val + 1)).foldr F 0 : ℝ) : WithTop ℝ) ≤ κ (σ s) →
                F s (((List.finRange n).drop (s.val + 1)).foldr F 0) =
                  ((List.finRange n).drop (s.val + 1)).foldr F 0)
              (h3 : ∀ (s : Fin n) (w : ℝ), ((((List.finRange n).drop (s.val + 1)).foldr F 0 : ℝ) : WithTop ℝ) ≤ κ (σ s) →
                ((List.finRange n).drop (s.val + 1)).foldr F 0 = 0 →
                H (σ s) true (((List.finRange n).drop (s.val + 1)).foldr F 0) w =
                  F s (((List.finRange n).drop (s.val + 1)).foldr F 0)) :
              let t : Fin n → ℝ := fun s => ((List.finRange n).drop (s.val + 1)).foldr F 0
              let kept : Fin n → Prop := fun s => ((t s : ℝ) : WithTop ℝ) ≤ κ (σ s)
              let k : ℕ := (Finset.univ.filter kept).card
              let π : Equiv.Perm (Fin n) := Tuple.sort (fun s => if kept s then s.val else n + s.val)
              (k = 0 → (List.finRange n).foldr F 0 = 0) ∧
              (k ≠ 0 → (List.finRange n).foldr (fun u w => H (σ (π u)) (decide (u.val + 1 = k)) (t (π u)) w) 0
                = (List.finRange n).foldr F 0) := by
            intro t kept k π
            classical
            set R : ℕ → ℝ := fun s => ((List.finRange n).drop s).foldr F 0 with hRdef
            have hRstep : ∀ s : Fin n, R s.val = F s (R (s.val + 1)) := by
              intro s
              simp only [hRdef]
              rw [List.drop_eq_getElem_cons (by simp)]
              simp
            have hRn : R n = 0 := by
              simp only [hRdef]
              rw [List.drop_eq_nil_of_le (by simp)]
              rfl
            have ht : ∀ s : Fin n, t s = R (s.val + 1) := fun s => rfl
            -- gap lemma
            have gap : ∀ d a : ℕ, a + d ≤ n → (∀ s : Fin n, a ≤ s.val → s.val < a + d → ¬ kept s) →
                R a = R (a + d) := by
              intro d
              induction d with
              | zero => intro a _ _; simp
              | succ d ih =>
                intro a had hno
                have ha : a < n := by omega
                have h0 := hno ⟨a, ha⟩ le_rfl (by simp)
                have e1 : R a = R (a + 1) := by
                  rw [hRstep ⟨a, ha⟩]
                  exact h2 ⟨a, ha⟩ h0
                rw [e1, ih (a + 1) (by omega) (fun s h1' h2' => hno s (by omega) (by omega))]
                congr 1; omega
            have gap' : ∀ a b : ℕ, a ≤ b → b ≤ n → (∀ s : Fin n, a ≤ s.val → s.val < b → ¬ kept s) →
                R a = R b := by
              intro a b hab hbn hno
              have := gap (b - a) a (by omega) (fun s h1' h2' => hno s h1' (by omega))
              rw [this]; congr 1; omega
            -- sorting
            set f : Fin n → ℕ := fun s => if kept s then s.val else n + s.val with hfdef
            have hπ : π = Tuple.sort f := rfl
            have hfinj : Function.Injective f := by
              intro a b hab
              simp only [hfdef] at hab
              apply Fin.ext
              split_ifs at hab <;> omega
            have hmono : Monotone (f ∘ π) := by rw [hπ]; exact Tuple.monotone_sort f
            have hsmono : StrictMono (f ∘ π) :=
              hmono.strictMono_of_injective (hfinj.comp π.injective)
            have hfk : ∀ s, kept s → f s = s.val := by intro s hs; simp [hfdef, hs]
            have hfnk : ∀ s, ¬ kept s → f s = n + s.val := by intro s hs; simp [hfdef, hs]
            have hdown : ∀ u v : Fin n, v ≤ u → kept (π u) → kept (π v) := by
              intro u v hvu hu
              by_contra hv
              have := hmono hvu
              simp only [Function.comp] at this
              rw [hfk _ hu, hfnk _ hv] at this
              have := (π u).isLt
              omega
            have hcard : (Finset.univ.filter (fun u => kept (π u))).card = k := by
              apply Finset.card_equiv π
              intro i; simp
            have hkeptiff : ∀ u : Fin n, kept (π u) ↔ u.val < k := by
              intro u
              constructor
              · intro hu
                have hsub : Finset.Iic u ⊆ Finset.univ.filter (fun u => kept (π u)) := by
                  intro v hv
                  simp only [Finset.mem_Iic] at hv
                  simp [hdown u v hv hu]
                have := Finset.card_le_card hsub
                rw [hcard, Fin.card_Iic] at this
                omega
              · intro hu
                by_contra hnu
                have hsub : Finset.univ.filter (fun u => kept (π u)) ⊆ Finset.Iio u := by
                  intro v hv
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                  simp only [Finset.mem_Iio]
                  by_contra hvu
                  exact hnu (hdown v u (not_lt.mp hvu) hv)
                have := Finset.card_le_card hsub
                rw [hcard, Fin.card_Iio] at this
                omega
            have hlt : ∀ u v : Fin n, u.val < k → v.val < k → u < v → (π u).val < (π v).val := by
              intro u v hu hv huv
              have := hsmono huv
              simp only [Function.comp] at this
              rwa [hfk _ ((hkeptiff u).2 hu), hfk _ ((hkeptiff v).2 hv)] at this
            have hle : ∀ u v : Fin n, u.val < k → v.val < k → u ≤ v → (π u).val ≤ (π v).val := by
              intro u v hu hv huv
              rcases eq_or_lt_of_le huv with h | h
              · rw [h]
              · exact (hlt u v hu hv h).le
            have hkeptpre : ∀ s : Fin n, kept s → (π.symm s).val < k := by
              intro s hs
              rw [← hkeptiff]; simpa using hs
            have hkn : k ≤ n := by
              have := Finset.card_le_univ (Finset.univ.filter kept)
              simpa using this
            refine ⟨?_, ?_⟩
            · intro hk
              have : R 0 = R n := gap' 0 n (by omega) le_rfl (by
                intro s _ _ hs
                have := hkeptpre s hs
                omega)
              show R 0 = 0
              rw [this, hRn]
            · intro hk
              set G : Fin n → ℝ → ℝ := fun u w => H (σ (π u)) (decide (u.val + 1 = k)) (t (π u)) w with hG
              set W : ℕ → ℝ := fun u => ((List.finRange n).drop u).foldr G 0 with hWdef
              have hWstep : ∀ u : Fin n, W u.val = G u (W (u.val + 1)) := by
                intro u
                simp only [hWdef]
                rw [List.drop_eq_getElem_cons (by simp)]
                simp
              have main : ∀ d : ℕ, ∀ u : Fin n, u.val + 1 + d = k → W u.val = R (π u).val := by
                intro d
                induction d with
                | zero =>
                  intro u hu
                  rw [hWstep u]
                  simp only [hG]
                  have hdk : decide (u.val + 1 = k) = true := by simp; omega
                  rw [hdk]
                  have hku : kept (π u) := (hkeptiff u).2 (by omega)
                  have htz : t (π u) = 0 := by
                    rw [ht, gap' _ n (by have := (π u).isLt; omega) le_rfl, hRn]
                    intro s h1' _ hs
                    have hv := hkeptpre s hs
                    have := hle (π.symm s) u hv (by omega) (by
                      show (π.symm s).val ≤ u.val
                      omega)
                    simp at this
                    omega
                  rw [h3 (π u) _ hku htz, hRstep (π u)]
                | succ d ih =>
                  intro u hu
                  have hu1 : u.val + 1 < n := by omega
                  set u' : Fin n := ⟨u.val + 1, hu1⟩ with hu'
                  have ih' := ih u' (by simp [hu']; omega)
                  rw [hWstep u]
                  simp only [hG]
                  have hdk : decide (u.val + 1 = k) = false := by simp; omega
                  rw [hdk]
                  have hku : kept (π u) := (hkeptiff u).2 (by omega)
                  have hπlt : (π u).val < (π u').val := hlt u u' (by omega) (by simp [hu']; omega)
                    (by rw [Fin.lt_def]; simp [hu'])
                  have htw : t (π u) = R (π u').val := by
                    rw [ht]
                    apply gap' _ _ (by omega) (π u').isLt.le
                    intro s h1' h2' hs
                    have hv := hkeptpre s hs
                    by_cases hc : (π.symm s).val ≤ u.val
                    · have := hle (π.symm s) u hv (by omega) hc
                      simp at this; omega
                    · have := hle u' (π.symm s) (by simp [hu']; omega) hv
                        (by rw [Fin.le_def]; simp [hu']; omega)
                      simp at this; omega
                  have hWu' : W (u.val + 1) = t (π u) := by rw [htw]; exact ih'
                  rw [hWu', h1 (π u) hku, hRstep (π u)]
              have hk0 : 0 < k := Nat.pos_of_ne_zero hk
              have h0 := main (k - 1) ⟨0, by omega⟩ (by simp; omega)
              have hR0 : R 0 = R (π ⟨0, by omega⟩).val := by
                apply gap' _ _ (Nat.zero_le _) (π _).isLt.le
                intro s _ h2' hs
                have hv := hkeptpre s hs
                have := hle ⟨0, by omega⟩ (π.symm s) (by simp; omega) hv (by rw [Fin.le_def]; simp)
                simp at this; omega
              show W 0 = R 0
              rw [hR0]; exact h0

          -- generic list facts
          have foldr_mono : ∀ {ι : Type} (l : List ι) (f g : ι → ℝ → ℝ),
              (∀ s a b, a ≤ b → f s a ≤ g s b) → l.foldr f 0 ≤ l.foldr g 0 := by
            intro ι l f g h
            induction l with
            | nil => exact le_rfl
            | cons a l ih => exact h a _ _ ih
          have foldr_nonneg : ∀ {ι : Type} (l : List ι) (f : ι → ℝ → ℝ),
              (∀ s a, a ≤ f s a) → 0 ≤ l.foldr f 0 := by
            intro ι l f h
            induction l with
            | nil => exact le_rfl
            | cons a l ih => exact ih.trans (h a _)
          refine ⟨13, 2, ?_⟩
          intro α hα n P A hA r hr
          obtain ⟨r', hr', hr1, hcost⟩ := L1 n (orc P.X) (kappa P) P.c A r hr
          refine ⟨?_, hcost⟩
          obtain ⟨hk, hY⟩ := L2 n P
          rw [hY] at hr' hr1
          set Y := Ylaw P with hYdef
          set σ := r'.1 with hσ
          have hAσ := hA Y r' hr'
          haveI : Nonempty (StoppingRule n) := ⟨⟨fun _ _ => false, fun _ => measurable_const⟩⟩
          -- integrability of max
          have intmax : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], Integrable id ν → ∀ v : ℝ,
              Integrable (fun x => max x v) ν := by
            intro ν _ h v
            exact h.sup (integrable_const v)
          have orc_ge : ∀ i v, v ≤ orc Y i v := by
            intro i v
            unfold orc
            calc v = ∫ _x, v ∂(Y.μ i) := by simp
              _ ≤ _ := integral_mono (integrable_const v) (intmax _ (Y.integrable i) v)
                  (fun x => le_max_right _ _)
          have orc_mono : ∀ i a b, a ≤ b → orc Y i a ≤ orc Y i b := by
            intro i a b hab
            exact integral_mono (intmax _ (Y.integrable i) a) (intmax _ (Y.integrable i) b)
              (fun x => max_le_max le_rfl hab)
          have costZero : ∀ (ρ : Equiv.Perm (Fin n)) (τ : StoppingRule n) (x : Fin n → ℝ),
              costPaid (fun _ => (0:ℝ)) ρ τ x = 0 := by
            intro ρ τ x
            unfold costPaid
            split <;> simp
          -- V ≤ R
          have Vbound : ∀ (ρ : Equiv.Perm (Fin n)) (τ : StoppingRule n),
              ∫ x, reward τ ρ x ∂(Measure.pi Y.μ) ≤ R Y ρ 0 := by
            intro ρ τ
            obtain ⟨h4a, h4b, _⟩ := L4 n Y.μ Y.prob ρ
            have e1 : ∫ x, reward τ ρ x ∂(Measure.pi Y.μ) =
                ∫ y, (reward τ 1 y - costPaid (fun _ => (0:ℝ)) 1 τ y) ∂(Measure.pi (fun t => Y.μ (ρ t))) := by
              simp_rw [h4b τ, costZero, sub_zero]
              exact h4a (fun y => reward τ 1 y)
            rw [e1]
            refine (L3a n (fun t => Y.μ (ρ t)) (fun t => Y.prob (ρ t)) (fun t => Y.integrable (ρ t))
              (fun _ => 0) τ).trans (le_of_eq ?_)
            simp only [sub_zero]
            rfl
          have V_le : ∀ ρ, V Y ρ ≤ R Y ρ 0 := fun ρ => ciSup_le (Vbound ρ)
          have toId : ∀ (μ : Fin n → Measure ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
              (ρ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (τ : StoppingRule n),
              ∫ x, (reward τ ρ x - costPaid c ρ τ x) ∂(Measure.pi μ) =
                ∫ y, (reward τ 1 y - costPaid (fun t => c (ρ t)) 1 τ y) ∂(Measure.pi (fun t => μ (ρ t))) := by
            intro μ hμ ρ c τ
            obtain ⟨a, b, c'⟩ := L4 n μ hμ ρ
            simp_rw [b τ, c' c τ]
            exact a (fun y => reward τ 1 y - costPaid (fun t => c (ρ t)) 1 τ y)
          have suffix : ∀ (Fa Fb : Fin n → ℝ → ℝ),
              (∀ s : Fin n, Fa s (((List.finRange n).drop (s.val + 1)).foldr Fb 0) =
                Fb s (((List.finRange n).drop (s.val + 1)).foldr Fb 0)) →
              (List.finRange n).foldr Fa 0 = (List.finRange n).foldr Fb 0 := by
            intro Fa Fb h
            suffices H : ∀ j m, m + j = n → ((List.finRange n).drop m).foldr Fa 0 =
                ((List.finRange n).drop m).foldr Fb 0 by
              simpa using H n 0 (by omega)
            intro j
            induction j with
            | zero =>
              intro m hm
              rw [List.drop_eq_nil_of_le (by simp; omega)]
              rfl
            | succ j ih =>
              intro m hm
              rw [List.drop_eq_getElem_cons (by simp; omega)]
              simp only [List.foldr_cons]
              rw [ih (m + 1) (by omega)]
              have := h ⟨m, by omega⟩
              simpa [List.getElem_finRange] using this
          have hmeas : ∀ (m : ℕ) (a : ℝ), Measurable (fun obs : Fin (m+1) → ℝ => decide (a ≤ obs (Fin.last m))) := by
            intro m a
            refine measurable_to_bool ?_
            have : (fun obs : Fin (m+1) → ℝ => decide (a ≤ obs (Fin.last m))) ⁻¹' {true} =
                {obs | a ≤ obs (Fin.last m)} := by ext; simp
            rw [this]; exact measurableSet_le measurable_const (measurable_pi_apply _)
          have R_le : ∀ ρ, R Y ρ 0 ≤ V Y ρ := by
            intro ρ
            let τth : StoppingRule n :=
              ⟨fun t obs => decide (R Y ρ (t.val + 1) ≤ obs (Fin.last t.val)), fun t => hmeas _ _⟩
            have hval : ∫ x, reward τth ρ x ∂(Measure.pi Y.μ) = R Y ρ 0 := by
              have e1 : ∫ x, reward τth ρ x ∂(Measure.pi Y.μ) =
                  ∫ x, (reward τth ρ x - costPaid (fun _ => (0:ℝ)) ρ τth x) ∂(Measure.pi Y.μ) := by
                simp_rw [costZero, sub_zero]
              rw [e1, toId Y.μ Y.prob ρ _ τth]
              rw [L3b n (fun t => Y.μ (ρ t)) (fun t => Y.prob (ρ t)) (fun t => Y.integrable (ρ t))
                (fun _ => 0) (fun _ => false) (fun t => R Y ρ (t.val + 1)) τth (fun t obs => by simp [τth])]
              show _ = ((List.finRange n).drop 0).foldr (fun s v => orc Y (ρ s) v) 0
              rw [List.drop_zero]
              apply suffix
              intro s
              simp only [sub_zero]
              unfold orc
              apply integral_congr_ae
              refine Filter.Eventually.of_forall (fun x => ?_)
              dsimp only
              simp only [Bool.false_eq_true, false_or]
              split_ifs with h
              · exact (max_eq_left h).symm
              · exact (max_eq_right (le_of_lt (not_le.mp h))).symm
            rw [← hval]
            exact le_ciSup ⟨R Y ρ 0, by rintro _ ⟨τ, rfl⟩; exact Vbound ρ τ⟩ τth
          have hRnn : ∀ ρ m, 0 ≤ R Y ρ m := fun ρ m =>
            foldr_nonneg _ _ (fun s a => orc_ge _ a)
          have OPT_ge : ∀ ρ, R Y ρ 0 ≤ OPT Y := fun ρ =>
            (R_le ρ).trans (Finset.le_sup' (V Y) (Finset.mem_univ ρ))
          have hcTop : ∀ i, kappa P i = ⊤ → P.c i = 0 := by
            intro i h; by_contra hc; simp [kappa, hc] at h
          have hYO : ∀ i v, orc Y i v = yOracle (orc P.X) (kappa P) P.c i v := by
            intro i v; rw [hY]
          have intX : ∀ i v, Integrable (fun x => max x v) (P.X.μ i) := fun i v =>
            intmax _ (P.X.integrable i) v
          have intXK : ∀ i (K : ℝ), Integrable (fun x => max (x - K) 0) (P.X.μ i) := fun i K =>
            ((P.X.integrable i).sub (integrable_const K)).sup (integrable_const (0:ℝ))
          have hgen : ∀ i (K a : ℝ), (∫ x, max x a ∂(P.X.μ i)) - ∫ x, max (x - K) 0 ∂(P.X.μ i) ≤ max K a := by
            intro i K a
            rw [← integral_sub (intX i a) (intXK i K)]
            calc _ ≤ ∫ _x, max K a ∂(P.X.μ i) := by
                  refine integral_mono ((intX i a).sub (intXK i K)) (integrable_const _) (fun x => ?_)
                  have : max x a ≤ max K a + max (x - K) 0 :=
                    max_le (by linarith [le_max_left K a, le_max_left (x - K) 0])
                      (by linarith [le_max_right K a, le_max_right (x - K) 0])
                  dsimp only; linarith
              _ = max K a := by simp
          have hKcoe : ∀ i (h : kappa P i ≠ ⊤), kappa P i = (((kappa P i).untop h : ℝ) : WithTop ℝ) :=
            fun i h => (WithTop.coe_untop _ h).symm
          have hpt : ∀ i a, (∫ x, max x a ∂(P.X.μ i)) - P.c i ≤ orc Y i a := by
            intro i a
            rw [hYO]; unfold yOracle
            split_ifs with h1 h2 h3
            · rw [hcTop i h1, sub_zero]; exact le_rfl
            · rw [← hk i h1]; exact (hgen i _ a).trans (max_le_max h2.le le_rfl)
            · exact le_rfl
            · rw [← hk i h1]; exact (hgen i _ a).trans (le_of_eq (max_eq_right (not_lt.mp h3)))
          have hOPT : pandoraOPT P ≤ OPT Y := by
            unfold pandoraOPT
            refine ciSup_le ?_
            rintro (_ | ⟨ρ, τ⟩)
            · simp only [pandoraValue, pandoraUtility, integral_zero]
              exact (hRnn 1 0).trans (OPT_ge 1)
            · show ∫ x, (reward τ ρ x - costPaid P.c ρ τ x) ∂(Measure.pi P.X.μ) ≤ OPT Y
              rw [toId P.X.μ P.X.prob ρ P.c τ]
              refine (L3a n _ (fun t => P.X.prob (ρ t)) (fun t => P.X.integrable (ρ t)) _ τ).trans ?_
              refine le_trans ?_ (OPT_ge ρ)
              exact foldr_mono _ _ _ (fun s a b hab => (hpt (ρ s) a).trans (orc_mono _ _ _ hab))
          have hstep1 : ∀ i (th : ℝ), 0 ≤ th → (th : WithTop ℝ) ≤ kappa P i →
              (∫ x, (if false = true ∨ th ≤ x then x else th) ∂(P.X.μ i)) - P.c i = orc Y i th := by
            intro i th h0 hle
            have e : ∫ x, (if false = true ∨ th ≤ x then x else th) ∂(P.X.μ i) = ∫ x, max x th ∂(P.X.μ i) := by
              apply integral_congr_ae
              refine Filter.Eventually.of_forall (fun x => ?_)
              dsimp only
              simp only [Bool.false_eq_true, false_or]
              split_ifs with h
              · exact (max_eq_left h).symm
              · exact (max_eq_right (le_of_lt (not_le.mp h))).symm
            rw [e, hYO]; unfold yOracle
            split_ifs with h1 h2 h3
            · rw [hcTop i h1, sub_zero]; rfl
            · rw [hKcoe i h1] at hle
              have := WithTop.coe_le_coe.mp hle
              linarith
            · rfl
            · rw [hKcoe i h1] at hle
              have h4 := WithTop.coe_le_coe.mp hle
              have h5 : th = (kappa P i).untop h1 := le_antisymm h4 (not_lt.mp h3)
              rw [← hk i h1, ← h5]
              have e2 : ∫ x, max x th ∂(P.X.μ i) = ∫ x, (th + max (x - th) 0) ∂(P.X.μ i) := by
                apply integral_congr_ae
                refine Filter.Eventually.of_forall (fun x => ?_)
                dsimp only
                rcases le_total x th with h | h
                · rw [max_eq_right h, max_eq_right (by linarith)]; ring
                · rw [max_eq_left h, max_eq_left (by linarith)]; ring
              rw [e2, integral_add (integrable_const th) (intXK i th)]
              simp
          have hstep2 : ∀ i (th : ℝ), 0 ≤ th → ¬ (th : WithTop ℝ) ≤ kappa P i → orc Y i th = th := by
            intro i th h0 hle
            rw [hYO]; unfold yOracle
            split_ifs with h1 h2 h3
            · rw [h1] at hle; exact absurd le_top hle
            · exact max_eq_right h0
            · exfalso; apply hle; rw [hKcoe i h1]; exact WithTop.coe_le_coe.mpr h3.le
            · rfl
          have hae : ∀ i, ∀ᵐ x ∂(P.X.μ i), 0 ≤ x := by
            intro i
            rw [ae_iff]
            have := P.X.nonneg i
            simpa [not_le, Set.Iio] using this
          have hconv : R Y σ 0 ≤ pandoraValue P r.1 := by
            have key := L5 n (kappa P) σ (fun s v => orc Y (σ s) v)
              (fun i b th w => (∫ x, (if b = true ∨ th ≤ x then x else w) ∂(P.X.μ i)) - P.c i)
              (fun s hs => hstep1 (σ s) _ (hRnn σ (s.val + 1)) hs)
              (fun s hs => hstep2 (σ s) _ (hRnn σ (s.val + 1)) hs)
              (fun s w hs h0 => by
                have e := hstep1 (σ s) _ (hRnn σ (s.val + 1)) hs
                have h0' : R Y σ (s.val + 1) = 0 := h0
                refine Eq.trans ?_ e
                congr 1
                apply integral_congr_ae
                filter_upwards [hae (σ s)] with x hx
                simp only [Bool.false_eq_true, false_or, true_or, if_true]
                rw [if_pos (by rw [h0']; exact hx)])
            have gen : ∀ (k : ℕ) (th : Fin n → ℝ) (π : Equiv.Perm (Fin n))
                (hm : ∀ u : Fin n, Measurable fun obs : Fin (u.val+1) → ℝ =>
                  decide (u.val + 1 = k ∨ th u ≤ obs (Fin.last u.val))),
                pandoraValue P (some (π.trans σ,
                  ⟨fun u obs => decide (u.val + 1 = k ∨ th u ≤ obs (Fin.last u.val)), hm⟩)) =
                (List.finRange n).foldr (fun u w => (∫ x, (if decide (u.val + 1 = k) = true ∨ th u ≤ x
                  then x else w) ∂(P.X.μ (σ (π u)))) - P.c (σ (π u))) 0 := by
              intro k th π hm
              show ∫ x, (reward _ _ x - costPaid P.c _ _ x) ∂(Measure.pi P.X.μ) = _
              rw [toId P.X.μ P.X.prob _ P.c _]
              exact L3b n _ (fun t => P.X.prob _) (fun t => P.X.integrable _) _
                (fun u => decide (u.val + 1 = k)) th _ (fun t obs => by simp [Bool.decide_or])
            show ((List.finRange n).drop 0).foldr (fun s v => orc Y (σ s) v) 0 ≤ _
            rw [List.drop_zero, hr1]
            unfold convertWith
            dsimp only at key ⊢
            split_ifs with hk0
            · simp only [pandoraValue, pandoraUtility, integral_zero]
              exact le_of_eq (key.1 hk0)
            · rw [← key.2 hk0]
              exact le_of_eq (gen _ _ _ _).symm
          calc α * pandoraOPT P ≤ α * OPT Y := mul_le_mul_of_nonneg_left hOPT hα
            _ ≤ V Y σ := hAσ
            _ ≤ R Y σ 0 := V_le σ
            _ ≤ pandoraValue P r.1 := hconv
          )
