-- Prove2me | solution 1 for FreeOrderEPTAS.Supplement.claim_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:13:45.768323+00:00
-- url     : https://prove2.me/submissions/821e1d05-62d0-4589-9bbc-c4e678e28e57

import Mathlib
import Definitions.hex_1d.hex_d2.Def_FreeOrderEPTAS_Supplement_pandoraOPT
import Definitions.hex_59.hex_e7.Def_FreeOrderEPTAS_Supplement_Ylaw
import Definitions.hex_49.hex_fa.Def_FreeOrderEPTAS_OPT

open FreeOrderEPTAS
open FreeOrderEPTAS.Supplement

/-- Claim 6.2 (arXiv:2007.13121v3, p.31): `V_Y(σ*) ≥ OPT(X, c)`. The optimum of Free-Order Prophets
on `Y_i = min{X_i, κ_i}` is at least the optimum of Pandora's Box with Commitment on `(X, c)`. -/
theorem solution {n : ℕ} (P : PandoraInstance n) : pandoraOPT P ≤ OPT (Ylaw P) := by
  set_option maxHeartbeats 4000000 in
  open MeasureTheory ProbabilityTheory Filter Topology in (
    have indep : ∀ (m : Fin n → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (m i)) (i : Fin n)
        (F : (Fin n → ℝ) → ℝ) (h : ℝ → ℝ), Measurable F → Measurable h →
        (∀ x, F (Function.update x i 0) = F x) →
        ∫ x, F x * h (x i) ∂(Measure.pi m) = (∫ x, F x ∂(Measure.pi m)) * ∫ y, h y ∂(m i) := by
      intro m hm i F h hF hh hupd
      have hind : iIndepFun (fun j (ω : Fin n → ℝ) => ω j) (Measure.pi m) :=
        iIndepFun_pi (X := fun _ => id) (fun j => aemeasurable_id)
      have h2 := hind.indepFun_finset ({i}ᶜ : Finset (Fin n)) {i} (by simp) (fun j => measurable_pi_apply j)
      let ext : (({i}ᶜ : Finset (Fin n)) → ℝ) → (Fin n → ℝ) :=
        fun z j => if hj : j ∈ ({i}ᶜ : Finset (Fin n)) then z ⟨j, hj⟩ else 0
      have hext : Measurable ext := by
        apply measurable_pi_lambda
        intro j
        by_cases hj : j ∈ ({i}ᶜ : Finset (Fin n))
        · simp only [ext, hj, dite_true]; exact measurable_pi_apply _
        · simp only [ext, hj, dite_false]; exact measurable_const
      let ev : (({i} : Finset (Fin n)) → ℝ) → ℝ := fun z => z ⟨i, Finset.mem_singleton_self i⟩
      have hev : Measurable ev := measurable_pi_apply _
      have h3 := h2.comp (hF.comp hext) (hh.comp hev)
      have hfx : ∀ x : Fin n → ℝ, (F ∘ ext) (fun j : ({i}ᶜ : Finset (Fin n)) => x j) = F x := by
        intro x
        rw [Function.comp_apply]
        rw [← hupd x]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [ext]
        · simp [ext, hj]
      have h4 : IndepFun F (fun x => h (x i)) (Measure.pi m) := by
        have e1 : ((F ∘ ext) ∘ fun (a : Fin n → ℝ) (j : ({i}ᶜ : Finset (Fin n))) => a j) = F := by
          funext x; exact hfx x
        have e2 : ((h ∘ ev) ∘ fun (a : Fin n → ℝ) (j : ({i} : Finset (Fin n))) => a j) = fun (x : Fin n → ℝ) => h (x i) := by
          funext x; rfl
        rw [e1, e2] at h3; exact h3
      have := h4.integral_mul_eq_mul_integral hF.aestronglyMeasurable
        (hh.comp (measurable_pi_apply i)).aestronglyMeasurable
      rw [integral_comp_eval hh.aestronglyMeasurable] at this
      simpa using this
    have hsome : ∀ (τ : StoppingRule n) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (t : Fin n),
        stopTime τ σ x = some t → τ.stop t (observed σ x t) = true ∧
          ∀ s : Fin n, s < t → τ.stop s (observed σ x s) = false := by
      intro τ σ x t h
      unfold stopTime at h
      rw [List.find?_eq_some_iff_getElem] at h
      obtain ⟨h1, i, hi, h2, h3⟩ := h
      refine ⟨h1, fun s hs => ?_⟩
      simp only [List.getElem_finRange] at h2
      have := h3 s.val (by rw [← h2] at hs; exact hs)
      have e : ∀ h, (List.finRange n)[s.val]'h = s := fun h => by ext; simp
      rw [e] at this
      simpa using this
    have hnone : ∀ (τ : StoppingRule n) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
        stopTime τ σ x = none → ∀ s : Fin n, τ.stop s (observed σ x s) = false := by
      intro τ σ x h s
      unfold stopTime at h
      rw [List.find?_eq_none] at h
      simpa using h s (List.mem_finRange s)
    obtain ⟨I, hI⟩ : ∃ I : StoppingRule n → Equiv.Perm (Fin n) → ℕ → (Fin n → ℝ) → ℝ,
        ∀ τ σ t x, I τ σ t x = if (∀ s : Fin n, s.val < t → τ.stop s (observed σ x s) = false)
          then 1 else 0 := ⟨_, fun _ _ _ _ => rfl⟩
    obtain ⟨st, hst⟩ : ∃ st : StoppingRule n → Equiv.Perm (Fin n) → Fin n → (Fin n → ℝ) → ℝ,
        ∀ τ σ t x, st τ σ t x = if τ.stop t (observed σ x t) = true then 1 else 0 :=
      ⟨_, fun _ _ _ _ => rfl⟩
    have hIsome : ∀ (τ : StoppingRule n) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (t0 t : Fin n),
        stopTime τ σ x = some t0 → I τ σ t.val x = if t ≤ t0 then 1 else 0 := by
      intro τ σ x t0 t h
      obtain ⟨h1, h2⟩ := hsome τ σ x t0 h
      rw [hI]
      by_cases ht : t ≤ t0
      · rw [if_pos ht, if_pos]
        intro s hs
        exact h2 s (lt_of_lt_of_le (Fin.lt_def.mpr hs) ht)
      · rw [if_neg ht, if_neg]
        intro hall
        have := hall t0 (by simpa using ht)
        rw [h1] at this; exact Bool.noConfusion this
    have hR : ∀ (τ : StoppingRule n) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
        reward τ σ x = ∑ t : Fin n, I τ σ t.val x * (st τ σ t x * x (σ t)) := by
      intro τ σ x
      unfold reward
      cases h : stopTime τ σ x with
      | none =>
        simp only
        symm
        apply Finset.sum_eq_zero
        intro t _
        rw [hst, if_neg (by rw [hnone τ σ x h t]; simp)]; ring
      | some t0 =>
        simp only
        rw [Finset.sum_eq_single t0]
        · rw [hIsome τ σ x t0 t0 h, if_pos le_rfl, hst, if_pos (hsome τ σ x t0 h).1]; ring
        · intro t _ htne
          rw [hIsome τ σ x t0 t h]
          rcases lt_or_gt_of_ne htne with hlt | hgt
          · rw [if_pos hlt.le, hst, if_neg (by rw [(hsome τ σ x t0 h).2 t hlt]; simp)]; ring
          · rw [if_neg (not_le.mpr hgt)]; ring
        · intro h'; exact absurd (Finset.mem_univ t0) h'
    have hC : ∀ (c : Fin n → ℝ) (τ : StoppingRule n) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
        costPaid c σ τ x = ∑ t : Fin n, I τ σ t.val x * c (σ t) := by
      intro c τ σ x
      unfold costPaid
      cases h : stopTime τ σ x with
      | none =>
        simp only
        rw [← Equiv.sum_comp σ c]
        apply Finset.sum_congr rfl
        intro t _
        rw [hI, if_pos (fun s _ => hnone τ σ x h s)]; ring
      | some t0 =>
        simp only
        have : ∀ t : Fin n, I τ σ t.val x * c (σ t) = if t ≤ t0 then c (σ t) else 0 := by
          intro t; rw [hIsome τ σ x t0 t h]; split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun t _ => this t), ← Finset.sum_filter]
        congr 1
        ext t; simp
    have hobs : ∀ (σ : Equiv.Perm (Fin n)) (s : Fin n), Measurable (fun x => observed σ x s) :=
      fun σ s => measurable_pi_lambda _ (fun r => measurable_pi_apply _)
    have hIM : ∀ τ σ t, Measurable (I τ σ t) := by
      intro τ σ t
      have : I τ σ t = (fun b : Fin n → Bool => if ∀ s : Fin n, s.val < t → b s = false then (1:ℝ) else 0) ∘
          (fun x s => τ.stop s (observed σ x s)) := funext fun x => hI τ σ t x
      rw [this]
      exact (measurable_of_countable _).comp (measurable_pi_lambda _ fun s => (τ.measurable_stop s).comp (hobs σ s))
    have hstM : ∀ τ σ t, Measurable (st τ σ t) := by
      intro τ σ t
      have : st τ σ t = (fun b : Bool => if b = true then (1:ℝ) else 0) ∘
          (fun x => τ.stop t (observed σ x t)) := funext fun x => hst τ σ t x
      rw [this]
      exact (measurable_of_countable _).comp ((τ.measurable_stop t).comp (hobs σ t))
    have hI0 : ∀ τ σ x, I τ σ 0 x = 1 := by
      intro τ σ x; rw [hI, if_pos]; intro s hs; omega
    have hI01 : ∀ τ σ t x, I τ σ t x = 0 ∨ I τ σ t x = 1 := by
      intro τ σ t x; rw [hI]; split_ifs <;> simp
    have hst01 : ∀ τ σ t x, st τ σ t x = 0 ∨ st τ σ t x = 1 := by
      intro τ σ t x; rw [hst]; split_ifs <;> simp
    have hIsucc : ∀ τ σ (t : Fin n) x, I τ σ (t.val + 1) x = I τ σ t.val x * (1 - st τ σ t x) := by
      intro τ σ t x
      rw [hI, hI, hst]
      by_cases h1 : ∀ s : Fin n, s.val < t.val → τ.stop s (observed σ x s) = false
      · by_cases h2 : τ.stop t (observed σ x t) = true
        · rw [if_pos h1, if_pos h2, if_neg]
          · ring
          · intro h; have := h t (by omega); rw [h2] at this; exact Bool.noConfusion this
        · rw [if_pos h1, if_neg h2, if_pos]
          · ring
          · intro s hs
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
            · exact h1 s h
            · have : s = t := Fin.ext h
              subst this; simpa using h2
      · rw [if_neg h1, if_neg]
        · ring
        · intro h; exact h1 (fun s hs => h s (by omega))
    have hIupd : ∀ τ σ (t : Fin n) x, I τ σ t.val (Function.update x (σ t) 0) = I τ σ t.val x := by
      intro τ σ t x
      rw [hI, hI]
      have : ∀ s : Fin n, s.val < t.val → observed σ (Function.update x (σ t) 0) s = observed σ x s := by
        intro s hs
        funext r
        unfold observed
        rw [Function.update_of_ne]
        intro he
        have := σ.injective he
        have := congrArg Fin.val this
        simp at this
        omega
      congr 1
      apply propext
      constructor
      · intro h s hs; rw [← this s hs]; exact h s hs
      · intro h s hs; rw [this s hs]; exact h s hs
    obtain ⟨kr, hkr⟩ : ∃ kr : Fin n → ℝ, ∀ i, kr i = sInf {k : ℝ | ∫ x, max (x - k) 0 ∂(P.X.μ i) ≤ P.c i} :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ → ℝ, ∀ i z, e i z = if P.c i = 0 then 0 else max (z - kr i) 0 :=
      ⟨_, fun _ _ => rfl⟩
    have heM : ∀ i, Measurable (e i) := by
      intro i
      have : e i = fun z => if P.c i = 0 then 0 else max (z - kr i) 0 := funext (he i)
      rw [this]
      split_ifs
      · exact measurable_const
      · exact (measurable_id.sub measurable_const).max measurable_const
    have he0 : ∀ i z, 0 ≤ e i z := by
      intro i z; rw [he]; split_ifs
      · exact le_rfl
      · exact le_max_right _ _
    have hFint : ∀ i (k : ℝ), Integrable (fun x => max (x - k) 0) (P.X.μ i) :=
      fun i k => ((P.X.integrable i).sub (integrable_const k)).pos_part
    have heI : ∀ i, Integrable (e i) (P.X.μ i) := by
      intro i
      have : e i = fun z => if P.c i = 0 then 0 else max (z - kr i) 0 := funext (he i)
      rw [this]
      split_ifs
      · exact integrable_const _
      · exact hFint i (kr i)
    have heY : ∀ i z, z - e i z ≤ yMap (kappa P i) z := by
      intro i z
      rw [he]
      unfold yMap kappa
      by_cases hc : P.c i = 0
      · simp [hc]
      · simp only [hc, if_false, WithTop.coe_ne_top, dite_false, WithTop.untop_coe]
        rw [← hkr i]
        rcases le_total z (kr i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; simp
        · rw [min_eq_right h, max_eq_left (by linarith)]
          calc z - (z - kr i) = kr i := by ring
            _ ≤ _ := le_max_left _ _
    have heE : ∀ i, ∫ z, e i z ∂(P.X.μ i) ≤ P.c i := by
      intro i
      have : e i = fun z => if P.c i = 0 then 0 else max (z - kr i) 0 := funext (he i)
      rw [this]
      by_cases hc : P.c i = 0
      · simp [hc]
      simp only [hc, if_false]
      have hcpos : 0 < P.c i := lt_of_le_of_ne (P.c_nonneg i) (Ne.symm hc)
      set S := {k : ℝ | ∫ x, max (x - k) 0 ∂(P.X.μ i) ≤ P.c i} with hS
      -- bounded below
      have hX : Integrable (fun x : ℝ => x) (P.X.μ i) := P.X.integrable i
      have hbdd : BddBelow S := by
        refine ⟨(∫ x, x ∂(P.X.μ i)) - P.c i, fun k hk => ?_⟩
        have h1 : ∫ x, (x - k) ∂(P.X.μ i) ≤ ∫ x, max (x - k) 0 ∂(P.X.μ i) :=
          integral_mono (hX.sub (integrable_const k)) (hFint i k) (fun x => le_max_left _ _)
        rw [integral_sub hX (integrable_const k)] at h1
        simp at h1
        have := hk; simp only [hS, Set.mem_ofPred_eq] at this
        linarith
      -- nonempty
      have hne : S.Nonempty := by
        have hlim : Tendsto (fun k : ℝ => ∫ x, max (x - k) 0 ∂(P.X.μ i)) atTop (𝓝 0) := by
          have := tendsto_integral_filter_of_dominated_convergence (μ := P.X.μ i) (l := atTop)
            (F := fun (k : ℝ) (x : ℝ) => max (x - k) 0) (f := fun _ => (0:ℝ)) (fun x => |x|)
            (Eventually.of_forall fun k => (hFint i k).aestronglyMeasurable)
            (by
              filter_upwards [eventually_ge_atTop (0:ℝ)] with k hk
              refine Eventually.of_forall fun x => ?_
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              exact max_le (by linarith [le_abs_self x]) (abs_nonneg x))
            (P.X.integrable i).abs
            (Eventually.of_forall fun x => by
              apply tendsto_const_nhds.congr'
              filter_upwards [eventually_ge_atTop x] with k hk
              rw [max_eq_right (by linarith)])
          simpa using this
        have := (hlim.eventually (gt_mem_nhds hcpos)).exists
        obtain ⟨k, hk⟩ := this
        exact ⟨k, le_of_lt hk⟩
      apply le_of_forall_pos_lt_add
      intro ε hε
      obtain ⟨k, hkS, hk⟩ := Real.lt_sInf_add_pos hne hε
      have hle : kr i ≤ k := by rw [hkr i]; exact csInf_le hbdd hkS
      have h1 : ∫ x, max (x - kr i) 0 ∂(P.X.μ i) ≤ ∫ x, (max (x - k) 0 + (k - kr i)) ∂(P.X.μ i) := by
        apply integral_mono (hFint i _) ((hFint i k).add (integrable_const _))
        intro x
        show max (x - kr i) 0 ≤ max (x - k) 0 + (k - kr i)
        rcases le_total x k with h | h
        · rw [max_eq_right (by linarith : x - k ≤ 0)]
          exact max_le (by linarith) (by linarith)
        · rw [max_eq_left (by linarith : 0 ≤ x - k)]
          exact max_le (by linarith) (by linarith)
      rw [integral_add (hFint i k) (integrable_const _)] at h1
      simp at h1
      have hkS' : ∫ x, max (x - k) 0 ∂(P.X.μ i) ≤ P.c i := hkS
      rw [← hkr i] at hk
      linarith
    -- telescoping
    have tele : ∀ f : ℕ → ℝ, ∑ t : Fin n, (f t.val - f (t.val + 1)) = f 0 - f n := by
      intro f
      rw [Fin.sum_univ_eq_sum_range (fun t => f t - f (t + 1)) n]
      exact Finset.sum_range_sub' f n
    have bddI : ∀ τ σ t x, |I τ σ t x| ≤ 1 := by
      intro τ σ t x; rcases hI01 τ σ t x with h | h <;> rw [h] <;> simp
    have bddst : ∀ τ σ t x, |st τ σ t x| ≤ 1 := by
      intro τ σ t x; rcases hst01 τ σ t x with h | h <;> rw [h] <;> simp
    have hbm : ∀ (m : Fin n → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (m i)) (F g : (Fin n → ℝ) → ℝ),
        Measurable F → (∀ x, |F x| ≤ 1) → Integrable g (Measure.pi m) →
        Integrable (fun x => F x * g x) (Measure.pi m) := by
      intro m hm F g hF hb hg
      exact hg.bdd_mul hF.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
    have hIint : ∀ (m : Fin n → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (m i)) τ σ t,
        Integrable (I τ σ t) (Measure.pi m) := by
      intro m hm τ σ t
      exact Integrable.of_bound (hIM τ σ t).aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bddI τ σ t x)
    have hIst : ∀ τ σ t x, |I τ σ t.val x * st τ σ t x| ≤ 1 := by
      intro τ σ t x; rw [abs_mul]
      exact mul_le_one₀ (bddI _ _ _ _) (abs_nonneg _) (bddst _ _ _ _)
    -- the Y laws
    have hνint : ∀ i (w : ℝ), Integrable (fun y => max y w) ((Ylaw P).μ i) := by
      intro i w
      have hY : Integrable (fun y : ℝ => y) ((Ylaw P).μ i) := (Ylaw P).integrable i
      refine Integrable.mono' (hY.abs.add (integrable_const |w|))
        ((measurable_id.max measurable_const).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
      show |max y w| ≤ |y| + |w|
      rcases le_total y w with h | h
      · rw [max_eq_right h]; linarith [abs_nonneg y]
      · rw [max_eq_left h]; linarith [abs_nonneg w]
    have main : ∀ σ : Equiv.Perm (Fin n), ∃ W0 : ℝ, 0 ≤ W0 ∧ W0 ≤ V (Ylaw P) σ ∧
        ∀ τ, pandoraValue P (some (σ, τ)) ≤ W0 := by
      intro σ
      obtain ⟨W, hWn, hWs, hW0⟩ : ∃ W : ℕ → ℝ, W n = 0 ∧
          (∀ t : Fin n, W t.val = ∫ y, max y (W (t.val + 1)) ∂((Ylaw P).μ (σ t))) ∧ ∀ t, 0 ≤ W t := by
        let m : ℕ → Measure ℝ := fun t => if h : t < n then (Ylaw P).μ (σ ⟨t, h⟩) else 0
        let U : ℕ → ℝ := fun k => Nat.rec (0:ℝ) (fun k u => ∫ y, max y u ∂(m (n - 1 - k))) k
        have hU : ∀ k, 0 ≤ U k := by
          intro k
          induction k with
          | zero => exact le_rfl
          | succ k ih =>
            show 0 ≤ ∫ y, max y (U k) ∂(m (n - 1 - k))
            exact integral_nonneg fun y => le_trans ih (le_max_right _ _)
        refine ⟨fun t => U (n - t), by simp [U], fun t => ?_, fun t => hU _⟩
        simp only
        have e1 : n - t.val = (n - (t.val + 1)) + 1 := by omega
        rw [e1]
        show ∫ y, max y (U (n - (t.val + 1))) ∂(m (n - 1 - (n - (t.val + 1)))) = _
        have e2 : n - 1 - (n - (t.val + 1)) = t.val := by omega
        rw [e2]
        simp only [m, t.isLt, dite_true]
      refine ⟨W 0, hW0 0, ?_, ?_⟩
      · -- threshold rule on Y
        obtain ⟨τs, hτs⟩ : ∃ τs : StoppingRule n, ∀ t obs,
            τs.stop t obs = decide (W (t.val + 1) ≤ obs ⟨t.val, Nat.lt_succ_self _⟩) :=
          ⟨{ stop := fun t obs => decide (W (t.val + 1) ≤ obs ⟨t.val, Nat.lt_succ_self _⟩)
             measurable_stop := by
              intro t
              apply measurable_to_bool
              have : (fun obs : Fin (t.val + 1) → ℝ => decide (W (t.val + 1) ≤ obs ⟨t.val, Nat.lt_succ_self _⟩)) ⁻¹' {true}
                  = (fun obs : Fin (t.val + 1) → ℝ => obs ⟨t.val, Nat.lt_succ_self _⟩) ⁻¹' Set.Ici (W (t.val + 1)) := by
                ext obs; simp
              rw [this]
              exact measurableSet_Ici.preimage (measurable_pi_apply _) }, fun _ _ => rfl⟩
        have hsts : ∀ t y, st τs σ t y = if W (t.val + 1) ≤ y (σ t) then 1 else 0 := by
          intro t y; rw [hst, hτs]
          have : (observed σ y t) ⟨t.val, Nat.lt_succ_self _⟩ = y (σ t) := rfl
          rw [this]
          rcases em (W (t.val + 1) ≤ y (σ t)) with h | h <;> simp [h]
        have hbdd : BddAbove (Set.range fun τ : StoppingRule n =>
            ∫ y, reward τ σ y ∂(Measure.pi (Ylaw P).μ)) := by
          refine ⟨∫ y, ∑ i, |y i| ∂(Measure.pi (Ylaw P).μ), ?_⟩
          rintro _ ⟨τ, rfl⟩
          show ∫ y, reward τ σ y ∂(Measure.pi (Ylaw P).μ) ≤ _
          have hsum : Integrable (fun y : Fin n → ℝ => ∑ i, |y i|) (Measure.pi (Ylaw P).μ) :=
            integrable_finsetSum _ fun i _ => (integrable_eval ((Ylaw P).integrable i)).abs
          have hpt : ∀ y, reward τ σ y ≤ ∑ i, |y i| := by
            intro y; unfold reward
            cases stopTime τ σ y with
            | none => exact Finset.sum_nonneg fun i _ => abs_nonneg _
            | some t =>
              exact (le_abs_self _).trans
                (Finset.single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _))
          by_cases hint : Integrable (reward τ σ) (Measure.pi (Ylaw P).μ)
          · exact integral_mono hint hsum hpt
          · rw [integral_undef hint]
            exact integral_nonneg fun y => Finset.sum_nonneg fun i _ => abs_nonneg _
        unfold V
        refine le_trans ?_ (le_ciSup hbdd τs)
        show W 0 ≤ ∫ y, reward τs σ y ∂(Measure.pi (Ylaw P).μ)
        have hterm : ∀ t : Fin n, Integrable (fun y => I τs σ t.val y * (st τs σ t y * y (σ t)))
            (Measure.pi (Ylaw P).μ) := by
          intro t
          have := hbm (Ylaw P).μ (Ylaw P).prob (fun y => I τs σ t.val y * st τs σ t y) (fun y => y (σ t))
            ((hIM _ _ _).mul (hstM _ _ _)) (hIst τs σ t) (integrable_eval ((Ylaw P).integrable (σ t)))
          simpa [mul_assoc] using this
        have hstep : ∀ t : Fin n, ∫ y, I τs σ t.val y * (st τs σ t y * y (σ t)) ∂(Measure.pi (Ylaw P).μ)
            = (∫ y, I τs σ t.val y ∂(Measure.pi (Ylaw P).μ)) * W t.val
              - (∫ y, I τs σ (t.val + 1) y ∂(Measure.pi (Ylaw P).μ)) * W (t.val + 1) := by
          intro t
          have hpt : ∀ y, I τs σ t.val y * (st τs σ t y * y (σ t)) + W (t.val + 1) * I τs σ (t.val + 1) y
              = I τs σ t.val y * max (y (σ t)) (W (t.val + 1)) := by
            intro y
            rw [hIsucc, hsts]
            split_ifs with h
            · rw [max_eq_left h]; ring
            · rw [max_eq_right (le_of_lt (not_le.mp h))]; ring
          have hind := indep (Ylaw P).μ (Ylaw P).prob (σ t) (I τs σ t.val) (fun z => max z (W (t.val + 1)))
            (hIM _ _ _) (measurable_id.max measurable_const) (hIupd τs σ t)
          have hint2 : Integrable (fun y => W (t.val + 1) * I τs σ (t.val + 1) y) (Measure.pi (Ylaw P).μ) :=
            (hIint (Ylaw P).μ (Ylaw P).prob τs σ _).const_mul _
          have := integral_add (hterm t) hint2
          rw [integral_congr_ae (ae_of_all _ hpt), hind, integral_const_mul, ← hWs t] at this
          linarith
        have hval : ∫ y, reward τs σ y ∂(Measure.pi (Ylaw P).μ)
            = ∑ t : Fin n, ∫ y, I τs σ t.val y * (st τs σ t y * y (σ t)) ∂(Measure.pi (Ylaw P).μ) := by
          rw [← integral_finsetSum _ (fun t _ => hterm t)]
          exact integral_congr_ae (ae_of_all _ fun y => hR τs σ y)
        rw [hval, Finset.sum_congr rfl (fun t _ => hstep t),
          tele (fun k => (∫ y, I τs σ k y ∂(Measure.pi (Ylaw P).μ)) * W k)]
        simp only [hI0, hWn, integral_const, mul_zero, sub_zero]
        simp
      · -- X side
        intro τ
        have hg : ∀ t : Fin n, Integrable (fun x => I τ σ t.val x * (st τ σ t x * x (σ t))
            - I τ σ t.val x * P.c (σ t)) (Measure.pi P.X.μ) := by
          intro t
          have h1 := hbm P.X.μ P.X.prob (fun x => I τ σ t.val x * st τ σ t x) (fun x => x (σ t))
            ((hIM _ _ _).mul (hstM _ _ _)) (hIst τ σ t) (integrable_eval (P.X.integrable (σ t)))
          have h2 := (hIint P.X.μ P.X.prob τ σ t.val).mul_const (P.c (σ t))
          refine Integrable.sub ?_ h2
          simpa [mul_assoc] using h1
        have hval : pandoraValue P (some (σ, τ)) = ∑ t : Fin n, ∫ x, (I τ σ t.val x * (st τ σ t x * x (σ t))
            - I τ σ t.val x * P.c (σ t)) ∂(Measure.pi P.X.μ) := by
          rw [← integral_finsetSum _ (fun t _ => hg t)]
          unfold pandoraValue pandoraUtility
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only
          rw [hR, hC, ← Finset.sum_sub_distrib]
        have hstep : ∀ t : Fin n, ∫ x, (I τ σ t.val x * (st τ σ t x * x (σ t))
            - I τ σ t.val x * P.c (σ t)) ∂(Measure.pi P.X.μ)
            ≤ (∫ x, I τ σ t.val x ∂(Measure.pi P.X.μ)) * W t.val
              - (∫ x, I τ σ (t.val + 1) x ∂(Measure.pi P.X.μ)) * W (t.val + 1) := by
          intro t
          set i := σ t with hi
          set w := W (t.val + 1) with hw
          let h : ℝ → ℝ := fun z => max (yMap (kappa P i) z) w + e i z - P.c i
          have hhM : Measurable h :=
            (((measurable_yMap _).max measurable_const).add (heM i)).sub measurable_const
          have hmaxI : Integrable (fun z => max (yMap (kappa P i) z) w) (P.X.μ i) := by
            have := (integrable_map_measure (hνint i w).aestronglyMeasurable
              (measurable_yMap (kappa P i)).aemeasurable).mp (hνint i w)
            exact this
          have hhI : Integrable h (P.X.μ i) := (hmaxI.add (heI i)).sub (integrable_const _)
          have hmaxE : ∫ z, max (yMap (kappa P i) z) w ∂(P.X.μ i) = W t.val := by
            rw [hWs t]
            show _ = ∫ y, max y w ∂((P.X.μ i).map (yMap (kappa P i)))
            rw [integral_map (measurable_yMap _).aemeasurable (hνint i w).aestronglyMeasurable]
          have hhE : ∫ z, h z ∂(P.X.μ i) ≤ W t.val := by
            show ∫ z, (max (yMap (kappa P i) z) w + e i z - P.c i) ∂(P.X.μ i) ≤ W t.val
            have hA : Integrable (fun z => max (yMap (kappa P i) z) w + e i z) (P.X.μ i) :=
              hmaxI.add (heI i)
            rw [integral_sub hA (integrable_const _), integral_add hmaxI (heI i),
              hmaxE]
            simp
            linarith [heE i]
          have hpt : ∀ x, (I τ σ t.val x * (st τ σ t x * x (σ t)) - I τ σ t.val x * P.c (σ t))
              + w * I τ σ (t.val + 1) x ≤ I τ σ t.val x * h (x i) := by
            intro x
            rw [hIsucc]
            show _ ≤ I τ σ t.val x * (max (yMap (kappa P i) (x i)) w + e i (x i) - P.c i)
            have a1 := heY i (x i)
            have a2 := he0 i (x i)
            have a3 := le_max_left (yMap (kappa P i) (x i)) w
            have a4 := le_max_right (yMap (kappa P i) (x i)) w
            rw [← hi]
            rcases hI01 τ σ t.val x with h1 | h1 <;> rcases hst01 τ σ t x with h2 | h2 <;>
              rw [h1, h2] <;> nlinarith
          have hind := indep P.X.μ P.X.prob i (I τ σ t.val) h (hIM _ _ _) hhM (hIupd τ σ t)
          have hint2 : Integrable (fun x => w * I τ σ (t.val + 1) x) (Measure.pi P.X.μ) :=
            (hIint P.X.μ P.X.prob τ σ _).const_mul _
          have hRint : Integrable (fun x => I τ σ t.val x * h (x i)) (Measure.pi P.X.μ) :=
            hbm P.X.μ P.X.prob _ _ (hIM _ _ _) (bddI τ σ t.val) (integrable_comp_eval hhI)
          have hmono : ∫ x, ((I τ σ t.val x * (st τ σ t x * x (σ t)) - I τ σ t.val x * P.c (σ t))
              + w * I τ σ (t.val + 1) x) ∂(Measure.pi P.X.μ)
              ≤ ∫ x, I τ σ t.val x * h (x i) ∂(Measure.pi P.X.μ) := integral_mono ((hg t).add hint2) hRint hpt
          rw [integral_add (hg t) hint2, hind, integral_const_mul] at hmono
          have hp0 : 0 ≤ ∫ x, I τ σ t.val x ∂(Measure.pi P.X.μ) :=
            integral_nonneg fun x => by rcases hI01 τ σ t.val x with h1 | h1 <;> rw [h1] <;> norm_num
          have := mul_le_mul_of_nonneg_left hhE hp0
          linarith
        rw [hval]
        refine (Finset.sum_le_sum fun t _ => hstep t).trans ?_
        rw [tele (fun k => (∫ x, I τ σ k x ∂(Measure.pi P.X.μ)) * W k)]
        simp only [hI0, hWn, integral_const, mul_zero, sub_zero]
        simp
    refine ciSup_le fun π => ?_
    have hle : ∀ σ, V (Ylaw P) σ ≤ OPT (Ylaw P) := fun σ =>
      Finset.le_sup' (V (Ylaw P)) (Finset.mem_univ σ)
    rcases π with _ | ⟨σ, τ⟩
    · obtain ⟨W0, h0, h1, _⟩ := main 1
      have : pandoraValue P none = 0 := by simp [pandoraValue, pandoraUtility]
      rw [this]; exact h0.trans (h1.trans (hle 1))
    · obtain ⟨W0, _, h1, h2⟩ := main σ
      exact (h2 τ).trans (h1.trans (hle σ)))
