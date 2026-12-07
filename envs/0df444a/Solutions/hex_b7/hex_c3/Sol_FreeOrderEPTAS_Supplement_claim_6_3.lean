-- Prove2me | solution 1 for FreeOrderEPTAS.Supplement.claim_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:14:31.927222+00:00
-- url     : https://prove2.me/submissions/19819712-444e-4a65-8eb4-9847e25ddbe5

import Mathlib
import Definitions.hex_27.hex_25.Def_FreeOrderEPTAS_Supplement_convert
import Definitions.hex_6c.hex_20.Def_FreeOrderEPTAS_V

open FreeOrderEPTAS
open FreeOrderEPTAS.Supplement

/-- Claim 6.3 (arXiv:2007.13121v3, p.32): every permutation `σ` converts to a solution of Pandora's
Box with Commitment with expected utility at least `V_Y(σ)`, the value of the optimal stopping rule
for `Y` on `σ`. The conversion is `convert`: probe in the order `σ` the boxes whose threshold
`t_s = R_{s+1}` is at most `κ_{σ(s)}`, and select the first `X ≥ t`. -/
theorem solution {n : ℕ} (P : PandoraInstance n) (σ : Equiv.Perm (Fin n)) :
    V (Ylaw P) σ ≤ pandoraValue P (convert P σ) := by
      classical
      have KL : ∀ (μ : Fin n → MeasureTheory.Measure ℝ) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
          (ρ : Equiv.Perm (Fin n)) (τ : StoppingRule n) (w : Fin n) (g : ℝ → ℝ), Measurable g →
          ∫ x, (if (∀ v : Fin n, v < w → τ.stop v (observed ρ x v) = false) then (1:ℝ) else 0)
              * g (x (ρ w)) ∂(MeasureTheory.Measure.pi μ)
            = (∫ x, (if (∀ v : Fin n, v < w → τ.stop v (observed ρ x v) = false) then (1:ℝ) else 0)
              ∂(MeasureTheory.Measure.pi μ)) * ∫ y, g y ∂(μ (ρ w)) := by
        intro μ _ ρ τ w g hg
        set F : (Fin n → ℝ) → ℝ := fun x =>
          if (∀ v : Fin n, v < w → τ.stop v (observed ρ x v) = false) then (1:ℝ) else 0 with hF
        have hobs : ∀ v, Measurable (fun x : Fin n → ℝ => observed ρ x v) := fun v =>
          measurable_pi_lambda _ fun s => measurable_pi_apply _
        have hFm : Measurable F := by
          refine Measurable.ite ?_ measurable_const measurable_const
          rw [Set.ofPred_forall]
          refine MeasurableSet.iInter fun v => ?_
          by_cases hv : v < w
          · simp only [hv, true_implies]
            exact (τ.measurable_stop v).comp (hobs v) (measurableSet_singleton false)
          · simp [hv]
        let S : Finset (Fin n) := {ρ w}ᶜ
        let T : Finset (Fin n) := {ρ w}
        have hST : Disjoint S T := by simp [S, T]
        have hind := (ProbabilityTheory.iIndepFun_pi (μ := μ) (X := fun _ => id)
          (fun i => measurable_id.aemeasurable)).indepFun_finset S T hST
          (fun i => measurable_pi_apply i)
        let ext : (S → ℝ) → (Fin n → ℝ) := fun y j => if h : j ∈ S then y ⟨j, h⟩ else 0
        have hext : Measurable ext := by
          refine measurable_pi_lambda _ fun j => ?_
          by_cases h : j ∈ S
          · simp only [ext, h, dite_true]; exact measurable_pi_apply _
          · simp only [ext, h, dite_false]; exact measurable_const
        have hFeq : F = (F ∘ ext) ∘ (fun x (i : S) => x i) := by
          funext x
          simp only [Function.comp, hF]
          have : ∀ v, v < w → observed ρ x v = observed ρ (ext fun i : S => x i) v := by
            intro v hv
            funext s
            have hmem : ρ ⟨s.val, by omega⟩ ∈ S := by
              simp only [S, Finset.mem_compl, Finset.mem_singleton]
              intro h
              have := ρ.injective h
              have h2 : (⟨s.val, by omega⟩ : Fin n) < w := by
                have := s.isLt; rw [Fin.lt_iff_val_lt_val] at hv ⊢; simp only; omega
              rw [this] at h2; exact lt_irrefl _ h2
            simp [observed, ext, hmem]
          congr 1
          apply propext
          constructor
          · intro h v hv; rw [← this v hv]; exact h v hv
          · intro h v hv; rw [this v hv]; exact h v hv
        have hGeq : (fun x : Fin n → ℝ => g (x (ρ w))) =
            (fun y : T → ℝ => g (y ⟨ρ w, by simp [T]⟩)) ∘ (fun x (i : T) => x i) := by
          funext x; rfl
        have hI : ProbabilityTheory.IndepFun F (fun x : Fin n → ℝ => g (x (ρ w)))
            (MeasureTheory.Measure.pi μ) := by
          rw [hFeq, hGeq]
          exact hind.comp (hFm.comp hext) (hg.comp (measurable_pi_apply _))
        rw [hI.integral_fun_mul_eq_mul_integral hFm.aestronglyMeasurable
          (hg.comp (measurable_pi_apply _)).aestronglyMeasurable]
        congr 1
        exact MeasureTheory.integral_comp_eval hg.aestronglyMeasurable
      have Rsucc : ∀ (I : Instance n) (ρ : Equiv.Perm (Fin n)) (u : ℕ) (hu : u < n),
          R I ρ u = orc I (ρ ⟨u, hu⟩) (R I ρ (u+1)) := by
        intro I ρ u hu
        unfold R
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      have Rn : ∀ (I : Instance n) (ρ : Equiv.Perm (Fin n)) (u : ℕ), n ≤ u → R I ρ u = 0 := by
        intro I ρ u hu
        unfold R
        rw [List.drop_eq_nil_of_le (by simp; omega)]
        rfl
      have intmax : ∀ (I : Instance n) (i : Fin n) (v : ℝ),
          MeasureTheory.Integrable (fun x => max x v) (I.μ i) := fun I i v =>
        (I.integrable i).sup (MeasureTheory.integrable_const v)
      have orc_ge : ∀ (I : Instance n) (i : Fin n) (v : ℝ), v ≤ orc I i v := by
        intro I i v
        unfold orc
        calc v = ∫ _x, v ∂(I.μ i) := by simp
          _ ≤ _ := MeasureTheory.integral_mono (MeasureTheory.integrable_const v) (intmax I i v)
              (fun x => le_max_right x v)
      have Rnonneg : ∀ (I : Instance n) (ρ : Equiv.Perm (Fin n)) (u : ℕ), 0 ≤ R I ρ u := by
        intro I ρ
        have : ∀ d u, u + d = n → 0 ≤ R I ρ u := by
          intro d
          induction d with
          | zero => intro u hu; rw [Rn I ρ u (by omega)]
          | succ d ih =>
            intro u hu
            rw [Rsucc I ρ u (by omega)]
            exact (ih (u+1) (by omega)).trans (orc_ge _ _ _)
        intro u
        by_cases hu : u ≤ n
        · exact this (n - u) u (by omega)
        · rw [Rn I ρ u (by omega)]
      have ST : ∀ (τ : StoppingRule n) (ρ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
          (∃ t, stopTime τ ρ x = some t ∧ τ.stop t (observed ρ x t) = true ∧
            ∀ v, v < t → τ.stop v (observed ρ x v) = false) ∨
          (stopTime τ ρ x = none ∧ ∀ v, τ.stop v (observed ρ x v) = false) := by
        intro τ ρ x
        cases h : stopTime τ ρ x with
        | none =>
          right
          refine ⟨rfl, fun v => ?_⟩
          unfold stopTime at h
          rw [List.find?_eq_none] at h
          simpa using h v (List.mem_finRange v)
        | some t =>
          left
          refine ⟨t, rfl, ?_⟩
          unfold stopTime at h
          rw [List.find?_eq_some_iff_getElem] at h
          obtain ⟨h1, i, hi, hit, hj⟩ := h
          refine ⟨h1, fun v hv => ?_⟩
          simp at hit
          subst hit
          have := hj v.val (by rw [Fin.lt_def] at hv; simpa using hv)
          have key : ∀ v' : Fin n, v' = v → τ.stop v' (observed ρ x v') = false →
              τ.stop v (observed ρ x v) = false := by rintro v' rfl h; exact h
          exact key ((List.finRange n)[v.val]'(by simp)) (by simp [Fin.ext_iff]) (by simpa using this)
      have CV : ∀ (f : Fin n → ℝ) (t : Fin n), ∑ u ∈ Finset.Iic t, f u =
          ∑ u ∈ Finset.range (t.val + 1), (if h : u < n then f ⟨u, h⟩ else 0) := by
        intro f t
        rw [Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic, Finset.sum_map]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [u.isLt]
      have TL : ∀ (a d : ℕ → ℝ) (m : ℕ), (∀ u < m, a (u+1) - a u ≤ d u) →
          a m - a 0 ≤ ∑ u ∈ Finset.range m, d u := by
        intro a d m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro h
          rw [Finset.sum_range_succ]
          have := ih (fun u hu => h u (by omega))
          have := h m (by omega)
          linarith
      have FM : ∀ (ρ : Equiv.Perm (Fin n)) (τ : StoppingRule n) (w : Fin n), Measurable (fun x : Fin n → ℝ =>
          if (∀ v : Fin n, v < w → τ.stop v (observed ρ x v) = false) then (1:ℝ) else 0) := by
        intro ρ τ w
        have hobs : ∀ v, Measurable (fun x : Fin n → ℝ => observed ρ x v) := fun v =>
          measurable_pi_lambda _ fun s => measurable_pi_apply _
        refine Measurable.ite ?_ measurable_const measurable_const
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun v => ?_
        by_cases hv : v < w
        · simp only [hv, true_implies]
          exact (τ.measurable_stop v).comp (hobs v) (measurableSet_singleton false)
        · simp [hv]
      have NSB : ∀ (τ : StoppingRule n) (ρ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (t : Fin n),
          τ.stop t (observed ρ x t) = true → (∀ v, v < t → τ.stop v (observed ρ x v) = false) →
          ∀ u, ((∀ v, v < u → τ.stop v (observed ρ x v) = false) ↔ u ≤ t) := by
        intro τ ρ x t h1 h2 u
        constructor
        · intro h; by_contra hc; rw [not_le] at hc; have := h t hc; rw [h1] at this; exact absurd this (by simp)
        · intro hu v hv; exact h2 v (lt_of_lt_of_le hv hu)
      have hA : V (Ylaw P) σ ≤ R (Ylaw P) σ 0 := by
        set Y := Ylaw P with hY
        unfold V
        haveI : Nonempty (StoppingRule n) := ⟨⟨fun _ _ => true, fun _ => measurable_const⟩⟩
        refine ciSup_le fun τ => ?_
        set D : Fin n → ℝ → ℝ := fun u y => max y (R Y σ (u.val+1)) - R Y σ u.val with hD
        set Fi : Fin n → (Fin n → ℝ) → ℝ := fun u x =>
          if (∀ v : Fin n, v < u → τ.stop v (observed σ x v) = false) then (1:ℝ) else 0 with hFi
        have hpath : ∀ x, reward τ σ x ≤ R Y σ 0 + ∑ u, Fi u x * D u (x (σ u)) := by
          intro x
          set d' : ℕ → ℝ := fun u => if h : u < n then D ⟨u, h⟩ (x (σ ⟨u, h⟩)) else 0 with hd'
          have hstep : ∀ u < n, R Y σ (u+1) - R Y σ u ≤ d' u := by
            intro u hu
            simp only [hd', hu, dite_true, hD]
            linarith [le_max_right (x (σ ⟨u, hu⟩)) (R Y σ (u+1))]
          rcases ST τ σ x with ⟨t, ht, hst, hbefore⟩ | ⟨hn, hall⟩
          · have hr : reward τ σ x = x (σ t) := by unfold reward; rw [ht]
            have hsum : ∑ u, Fi u x * D u (x (σ u)) = ∑ u ∈ Finset.Iic t, D u (x (σ u)) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ≤ t)]
              have h0 : ∑ u ∈ Finset.univ.filter (fun u => ¬ u ≤ t), Fi u x * D u (x (σ u)) = 0 := by
                refine Finset.sum_eq_zero fun u hu => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                simp only [hFi]
                rw [if_neg (fun h => hu ((NSB τ σ x t hst hbefore u).1 h))]; simp
              rw [h0, add_zero]
              have : Finset.univ.filter (fun u => u ≤ t) = Finset.Iic t := by ext u; simp
              rw [this]
              refine Finset.sum_congr rfl fun u hu => ?_
              simp only [hFi]
              rw [if_pos ((NSB τ σ x t hst hbefore u).2 (by simpa using hu))]; simp
            rw [hr, hsum, CV (fun u => D u (x (σ u))) t, Finset.sum_range_succ]
            have h1 := TL (fun u => R Y σ u) d' t.val (fun u hu => hstep u (by omega))
            have h2 : d' t.val = max (x (σ t)) (R Y σ (t.val+1)) - R Y σ t.val := by
              simp [hd', t.isLt, hD]
            try simp only at h1
            change x (σ t) ≤ R Y σ 0 + (∑ u ∈ Finset.range t.val, d' u + d' t.val)
            rw [h2]
            linarith [le_max_left (x (σ t)) (R Y σ (t.val+1))]
          · have hr : reward τ σ x = 0 := by unfold reward; rw [hn]
            have hsum : ∑ u, Fi u x * D u (x (σ u)) = ∑ u ∈ Finset.range n, d' u := by
              rw [Finset.sum_range]
              refine Finset.sum_congr rfl fun u _ => ?_
              simp only [hFi, hd', u.isLt, dite_true]
              rw [if_pos (fun v _ => hall v)]; simp
            rw [hr, hsum]
            have h1 := TL (fun u => R Y σ u) d' n hstep
            simp only [Rn Y σ n le_rfl] at h1
            linarith
        have hDint : ∀ u : Fin n, MeasureTheory.Integrable (D u) (Y.μ (σ u)) := fun u =>
          (intmax Y _ _).sub (MeasureTheory.integrable_const _)
        have hDm : ∀ u, Measurable (D u) := fun u =>
          (measurable_id.max measurable_const).sub measurable_const
        have hDzero : ∀ u : Fin n, ∫ y, D u y ∂(Y.μ (σ u)) = 0 := by
          intro u
          simp only [hD]
          rw [MeasureTheory.integral_sub (intmax Y _ _) (MeasureTheory.integrable_const _)]
          rw [Rsucc Y σ u.val u.isLt]
          simp [orc]
        have hint : ∀ u, MeasureTheory.Integrable (fun x => Fi u x * D u (x (σ u)))
            (MeasureTheory.Measure.pi Y.μ) := by
          intro u
          refine MeasureTheory.Integrable.bdd_mul (c := 1)
            (MeasureTheory.integrable_comp_eval (hDint u)) (FM σ τ u).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => ?_)
          simp only [hFi]; split_ifs <;> simp
        by_cases hr : MeasureTheory.Integrable (fun x => reward τ σ x) (MeasureTheory.Measure.pi Y.μ)
        · calc ∫ x, reward τ σ x ∂(MeasureTheory.Measure.pi Y.μ)
              ≤ ∫ x, (R Y σ 0 + ∑ u, Fi u x * D u (x (σ u))) ∂(MeasureTheory.Measure.pi Y.μ) :=
                MeasureTheory.integral_mono hr ((MeasureTheory.integrable_const _).add
                  (MeasureTheory.integrable_finset_sum _ fun u _ => hint u)) hpath
            _ = R Y σ 0 := by
              rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _)
                (MeasureTheory.integrable_finset_sum _ fun u _ => hint u),
                MeasureTheory.integral_finset_sum _ fun u _ => hint u]
              simp only [hFi]
              simp only [KL Y.μ σ τ _ _ (hDm _), hDzero, mul_zero, Finset.sum_const_zero, add_zero]
              simp
        · rw [MeasureTheory.integral_undef hr]; exact Rnonneg _ _ _
      refine hA.trans ?_
      set Y := Ylaw P with hY
      have hXi : ∀ i, MeasureTheory.Integrable (fun x : ℝ => x) (P.X.μ i) := fun i => P.X.integrable i
      have kint : ∀ i (k : ℝ), MeasureTheory.Integrable (fun x => max (x - k) 0) (P.X.μ i) := fun i k =>
        ((hXi i).sub (MeasureTheory.integrable_const k)).sup (MeasureTheory.integrable_const 0)
      have kap : ∀ i, P.c i ≠ 0 → P.c i ≤ ∫ x, max (x - sInf {k : ℝ | ∫ x, max (x - k) 0 ∂(P.X.μ i) ≤ P.c i}) 0 ∂(P.X.μ i) := by
        intro i hc
        set S := {k : ℝ | ∫ x, max (x - k) 0 ∂(P.X.μ i) ≤ P.c i} with hS
        by_cases hne : S.Nonempty
        · have bdd : BddBelow S := by
            refine ⟨(∫ x, x ∂(P.X.μ i)) - P.c i, fun k hk => ?_⟩
            have hk' : ∫ x, max (x - k) 0 ∂(P.X.μ i) ≤ P.c i := hk
            have : ∫ x, (x - k) ∂(P.X.μ i) ≤ ∫ x, max (x - k) 0 ∂(P.X.μ i) :=
              MeasureTheory.integral_mono ((hXi i).sub (MeasureTheory.integrable_const k))
                (kint i k) (fun x => le_max_left _ _)
            rw [MeasureTheory.integral_sub (hXi i) (MeasureTheory.integrable_const k)] at this
            simp at this
            linarith
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          have hnot : sInf S - ε ∉ S := notMem_of_lt_csInf (by linarith) bdd
          simp only [hS, Set.mem_setOf_eq, not_le] at hnot
          have : ∫ x, max (x - (sInf S - ε)) 0 ∂(P.X.μ i) ≤ ∫ x, (max (x - sInf S) 0 + ε) ∂(P.X.μ i) :=
            MeasureTheory.integral_mono (kint i _) ((kint i _).add (MeasureTheory.integrable_const ε))
              (fun x => by simp only; rw [max_def, max_def]; split_ifs <;> linarith)
          rw [MeasureTheory.integral_add (kint i _) (MeasureTheory.integrable_const ε)] at this
          simp at this
          linarith
        · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          rw [hSe, Real.sInf_empty]
          have h0 : (0:ℝ) ∉ S := by rw [hSe]; exact fun h => h
          simp only [hS, Set.mem_setOf_eq, not_le] at h0
          exact h0.le
      have orcY : ∀ i θ, orc Y i θ = ∫ x, max (yMap (kappa P i) x) θ ∂(P.X.μ i) := by
        intro i θ
        unfold orc
        show ∫ y, max y θ ∂((P.X.μ i).map (yMap (kappa P i))) = _
        rw [MeasureTheory.integral_map (measurable_yMap _).aemeasurable
          (continuous_id'.max continuous_const).aestronglyMeasurable]
      have kapc : ∀ i, P.c i ≠ 0 → kappa P i =
          ((sInf {k : ℝ | ∫ x, max (x - k) 0 ∂(P.X.μ i) ≤ P.c i} : ℝ) : WithTop ℝ) := by
        intro i hc; simp [kappa, hc]
      have BOX : ∀ i (θ : ℝ), 0 ≤ θ → ((θ : ℝ) : WithTop ℝ) ≤ kappa P i →
          orc Y i θ + P.c i ≤ ∫ x, max x θ ∂(P.X.μ i) := by
        intro i θ hθ hle
        rw [orcY]
        by_cases hc : P.c i = 0
        · have : kappa P i = ⊤ := by simp [kappa, hc]
          rw [this, hc]; simp [yMap]
        · rw [kapc i hc] at hle ⊢
          set k0 := sInf {k : ℝ | ∫ x, max (x - k) 0 ∂(P.X.μ i) ≤ P.c i} with hk0
          have hle' : θ ≤ k0 := WithTop.coe_le_coe.mp hle
          have hpt : ∀ x, max (yMap (k0 : WithTop ℝ) x) θ = max x θ - max (x - k0) 0 := by
            intro x
            simp only [yMap, WithTop.coe_ne_top, dite_false, WithTop.untop_coe]
            rw [max_def, max_def, min_def, max_def, max_def]
            split_ifs <;> linarith
          simp only [hpt]
          rw [MeasureTheory.integral_sub (intmax P.X i θ) (kint i k0)]
          have := kap i hc
          linarith
      have SKIP : ∀ i (θ : ℝ), 0 ≤ θ → ¬ ((θ : ℝ) : WithTop ℝ) ≤ kappa P i → orc Y i θ = θ := by
        intro i θ hθ hle
        rw [orcY]
        by_cases hc : P.c i = 0
        · exfalso; apply hle; simp [kappa, hc]
        · rw [kapc i hc] at hle ⊢
          set k0 := sInf {k : ℝ | ∫ x, max (x - k) 0 ∂(P.X.μ i) ≤ P.c i} with hk0
          have hlt : k0 < θ := by
            by_contra h; push Not at h; exact hle (WithTop.coe_le_coe.mpr h)
          have hpt : ∀ x, max (yMap (k0 : WithTop ℝ) x) θ = θ := by
            intro x
            simp only [yMap, WithTop.coe_ne_top, dite_false, WithTop.untop_coe]
            rw [max_def, min_def, max_def]
            split_ifs <;> linarith
          simp [hpt]
      set K : Fin n → Prop := fun s => ((R Y σ (s.val + 1) : ℝ) : WithTop ℝ) ≤ kappa P (σ s) with hK
      have stretch : ∀ d a, (∀ s : Fin n, a ≤ s.val → s.val < a + d → ¬ K s) →
          R Y σ a = R Y σ (a + d) := by
        intro d
        induction d with
        | zero => intro a _; rfl
        | succ d ih =>
          intro a h
          rw [ih a (fun s h1 h2 => h s h1 (by omega))]
          by_cases hn : a + d < n
          · have hs := h ⟨a + d, hn⟩ (by simp) (by simp)
            rw [Rsucc Y σ (a + d) hn, SKIP _ _ (Rnonneg _ _ _) hs]; rfl
          · rw [Rn Y σ _ (by omega), Rn Y σ _ (by omega)]
      set k := (Finset.univ.filter K).card with hk
      have hkn : k ≤ n := by
        rw [hk]; exact (Finset.card_filter_le _ _).trans (by simp)
      have main : ∀ (π : Equiv.Perm (Fin n)) (τ' : StoppingRule n), 0 < k →
          Monotone ((fun s => if K s then s.val else n + s.val) ∘ π) →
          (∀ u obs, τ'.stop u obs = true ↔
            (u.val + 1 = k ∨ R Y σ ((π u).val + 1) ≤ obs (Fin.last u.val))) →
          R Y σ 0 ≤ pandoraValue P (some (π.trans σ, τ')) := by
        intro π τ' hk0 hmono hstop
        set f : Fin n → ℕ := fun s => if K s then s.val else n + s.val with hf
        have flt : ∀ s, f s < n ↔ K s := by
          intro s; simp only [hf]; split_ifs with h <;> simp [h, s.isLt]
        have finj : Function.Injective f := by
          intro s s' h
          simp only [hf] at h
          split_ifs at h with h1 h2 h2 <;> (try omega) <;> exact Fin.ext (by omega)
        have gsm : StrictMono (f ∘ π) := hmono.strictMono_of_injective (finj.comp π.injective)
        have fK : ∀ s, K s → f s = s.val := fun s h => by simp [hf, h]
        have ORD : ∀ u w, K (π u) → K (π w) → ((π u).val < (π w).val ↔ u < w) := by
          intro u w hu hw
          rw [← gsm.lt_iff_lt]; simp only [Function.comp, fK _ hu, fK _ hw]
        have DOWN : ∀ u w, w ≤ u → K (π u) → K (π w) := by
          intro u w hwu hu
          rw [← flt] at hu ⊢
          exact lt_of_le_of_lt (gsm.monotone hwu) hu
        have hk2 : (Finset.univ.filter (fun u => K (π u))).card = k := by
          rw [hk]
          apply Finset.card_bij (fun u _ => π u)
          · intro a ha; simpa using ha
          · intro a _ b _ h; exact π.injective h
          · intro b hb; exact ⟨π.symm b, by simpa using hb, by simp⟩
        have S1 : ∀ u, K (π u) ↔ u.val < k := by
          intro u
          constructor
          · intro hu
            have hsub : Finset.Iic u ⊆ Finset.univ.filter (fun u => K (π u)) := by
              intro w hw; simp only [Finset.mem_Iic] at hw; simpa using DOWN u w hw hu
            have := Finset.card_le_card hsub
            rw [hk2, Fin.card_Iic] at this; omega
          · intro hu
            by_contra hnot
            have hsub : Finset.univ.filter (fun u => K (π u)) ⊆ Finset.Iio u := by
              intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              simp only [Finset.mem_Iio]
              by_contra hc; rw [not_lt] at hc
              exact hnot (DOWN w u hc hw)
            have := Finset.card_le_card hsub
            rw [hk2, Fin.card_Iio] at this; omega
        set a : ℕ → ℝ := fun j => if h : j < n then R Y σ (π ⟨j, h⟩).val else 0 with ha
        have C0 : R Y σ 0 = a 0 := by
          have h0n : 0 < n := by omega
          simp only [ha, h0n, dite_true]
          have := stretch (π ⟨0, h0n⟩).val 0 (by
            intro s _ hs hKs
            have hw : K (π (π.symm s)) := by simpa using hKs
            have h0 : K (π ⟨0, h0n⟩) := (S1 _).2 (by simp; omega)
            have := (ORD (π.symm s) ⟨0, h0n⟩ hw h0).1 (by simpa using hs)
            exact absurd this (by simp [Fin.lt_def]))
          simpa using this
        have C1 : ∀ u : Fin n, u.val < k →
            R Y σ ((π u).val + 1) = if u.val + 1 = k then 0 else a (u.val + 1) := by
          intro u hu
          have hKu : K (π u) := (S1 u).2 hu
          split_ifs with h1
          · have := stretch (n - ((π u).val + 1)) ((π u).val + 1) (by
              intro s hs1 _ hKs
              have hw : K (π (π.symm s)) := by simpa using hKs
              have := (ORD u (π.symm s) hKu hw).1 (by simp; omega)
              have := (S1 _).1 hw
              rw [Fin.lt_def] at *; omega)
            rw [this, Rn Y σ _ (by omega)]
          · have hu1 : u.val + 1 < n := by omega
            have hKu1 : K (π ⟨u.val + 1, hu1⟩) := (S1 _).2 (by simp; omega)
            have hlt := (ORD u ⟨u.val + 1, hu1⟩ hKu hKu1).2 (by simp [Fin.lt_def])
            simp only [ha, hu1, dite_true]
            have := stretch ((π ⟨u.val + 1, hu1⟩).val - ((π u).val + 1)) ((π u).val + 1) (by
              intro s hs1 hs2 hKs
              have hw : K (π (π.symm s)) := by simpa using hKs
              have e1 := (ORD u (π.symm s) hKu hw).1 (by simp; omega)
              have e2 := (ORD (π.symm s) ⟨u.val + 1, hu1⟩ hw hKu1).1 (by simp; omega)
              rw [Fin.lt_def] at e1 e2; simp at e2; omega)
            rw [this]; congr 1; omega
        set ρ := π.trans σ with hρ
        have hρu : ∀ u, ρ u = σ (π u) := fun u => rfl
        set G : Fin n → ℝ → ℝ := fun u y => if u.val < k then
          ((if u.val + 1 = k then y else max y (R Y σ ((π u).val + 1))) - P.c (σ (π u))
            - R Y σ (π u).val) else 0 with hG
        set Fi : Fin n → (Fin n → ℝ) → ℝ := fun u x =>
          if (∀ v : Fin n, v < u → τ'.stop v (observed ρ x v) = false) then (1:ℝ) else 0 with hFi
        have obsL : ∀ x (u : Fin n), observed ρ x u (Fin.last u.val) = x (ρ u) := by
          intro x u; simp [observed, Fin.last]
        have km1 : k - 1 < n := by omega
        have stopk : ∀ x, τ'.stop ⟨k-1, km1⟩ (observed ρ x ⟨k-1, km1⟩) = true := by
          intro x; rw [hstop]; left; simp; omega
        have hpath : ∀ x, pandoraUtility P.c (some (ρ, τ')) x = a 0 + ∑ u, Fi u x * G u (x (ρ u)) := by
          intro x
          rcases ST τ' ρ x with ⟨t, ht, hst, hbefore⟩ | ⟨hn, hall⟩
          swap
          · exact absurd (hall ⟨k-1, km1⟩) (by rw [stopk x]; simp)
          have htk : t.val < k := by
            by_contra hc
            have := hbefore ⟨k-1, km1⟩ (by rw [Fin.lt_def]; simp; omega)
            rw [stopk x] at this; exact absurd this (by simp)
          have hsum : ∑ u, Fi u x * G u (x (ρ u)) = ∑ u ∈ Finset.Iic t, G u (x (ρ u)) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ≤ t)]
            have h0 : ∑ u ∈ Finset.univ.filter (fun u => ¬ u ≤ t), Fi u x * G u (x (ρ u)) = 0 := by
              refine Finset.sum_eq_zero fun u hu => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              simp only [hFi]
              rw [if_neg (fun h => hu ((NSB τ' ρ x t hst hbefore u).1 h))]; simp
            rw [h0, add_zero]
            have : Finset.univ.filter (fun u => u ≤ t) = Finset.Iic t := by ext u; simp
            rw [this]
            refine Finset.sum_congr rfl fun u hu => ?_
            simp only [hFi]
            rw [if_pos ((NSB τ' ρ x t hst hbefore u).2 (by simpa using hu))]; simp
          simp only [pandoraUtility, reward, costPaid, ht]
          rw [hsum, CV (fun u => G u (x (ρ u))) t, CV (fun u => P.c (ρ u)) t, Finset.sum_range_succ,
            Finset.sum_range_succ]
          have hlt : ∀ u ∈ Finset.range t.val,
              (if h : u < n then G ⟨u,h⟩ (x (ρ ⟨u,h⟩)) else 0) =
                (a (u+1) - a u) - (if h : u < n then P.c (ρ ⟨u,h⟩) else 0) := by
            intro u hu
            simp only [Finset.mem_range] at hu
            have hun : u < n := by omega
            have hs := hbefore ⟨u, hun⟩ (by rw [Fin.lt_def]; simpa using hu)
            have hs' : ¬ (u + 1 = k ∨ R Y σ ((π ⟨u,hun⟩).val + 1) ≤ x (ρ ⟨u, hun⟩)) := by
              intro h
              rw [← obsL x ⟨u,hun⟩] at h
              have := (hstop ⟨u, hun⟩ (observed ρ x ⟨u, hun⟩)).2 h
              rw [hs] at this; simp at this
            rw [not_or, not_le] at hs'
            have hC := C1 ⟨u, hun⟩ (by simp; omega)
            have huk : u < k := by omega
            simp only [hun, dite_true, hG, huk, if_true]
            rw [if_neg hs'.1, max_eq_right hs'.2.le, hC, if_neg hs'.1]
            simp only [ha, hun, dite_true, hρu]
            ring
          have htt : G t (x (ρ t)) = x (ρ t) - P.c (ρ t) - a t.val := by
            have hst' := (hstop _ _).1 hst
            rw [obsL, hρu] at hst'
            simp only [hG, htk, if_true, ha, t.isLt, dite_true, Fin.eta, hρu]
            split_ifs with h1
            · rfl
            · rw [max_eq_left (hst'.resolve_left h1)]
          rw [Finset.sum_congr rfl hlt, Finset.sum_sub_distrib, Finset.sum_range_sub]
          simp only [t.isLt, dite_true, Fin.eta]
          rw [htt]
          ring
        have hGm : ∀ u, Measurable (G u) := by
          intro u; simp only [hG]; split_ifs
          · exact (measurable_id.sub_const _).sub_const _
          · exact ((measurable_id.max measurable_const).sub_const _).sub_const _
          · exact measurable_const
        have hGi : ∀ u, MeasureTheory.Integrable (G u) (P.X.μ (ρ u)) := by
          intro u; simp only [hG]; split_ifs
          · exact ((hXi _).sub (MeasureTheory.integrable_const _)).sub (MeasureTheory.integrable_const _)
          · exact ((intmax P.X _ _).sub (MeasureTheory.integrable_const _)).sub
              (MeasureTheory.integrable_const _)
          · exact MeasureTheory.integrable_const _
        have hGnn : ∀ u, 0 ≤ ∫ y, G u y ∂(P.X.μ (ρ u)) := by
          intro u
          by_cases hu : u.val < k
          swap
          · simp [hG, hu]
          have hKu := (S1 u).2 hu
          set θ := R Y σ ((π u).val + 1) with hθdef
          have hθ : 0 ≤ θ := Rnonneg Y σ ((π u).val + 1)
          have hbox := BOX (σ (π u)) θ hθ hKu
          have hR : R Y σ (π u).val = orc Y (σ (π u)) θ := Rsucc Y σ _ (π u).isLt
          have hint2 : MeasureTheory.Integrable (fun y => if u.val + 1 = k then y else max y θ)
              (P.X.μ (σ (π u))) := by
            split_ifs
            · exact hXi _
            · exact intmax P.X _ _
          have hmain : ∫ y, max y θ ∂(P.X.μ (σ (π u))) ≤
              ∫ y, (if u.val + 1 = k then y else max y θ) ∂(P.X.μ (σ (π u))) := by
            split_ifs with h1
            · have : θ = 0 := by rw [hθdef, C1 u hu, if_pos h1]
              rw [this]
              apply le_of_eq
              apply MeasureTheory.integral_congr_ae
              have hnn : ∀ᵐ y ∂(P.X.μ (σ (π u))), 0 ≤ y := by
                rw [MeasureTheory.ae_iff]
                have := P.X.nonneg (σ (π u))
                simpa [not_le, Set.Iio] using this
              filter_upwards [hnn] with y hy
              exact max_eq_left hy
            · exact le_rfl
          rw [hρu]
          simp only [hG, hu, if_true]
          have hint3 : MeasureTheory.Integrable
              (fun y => (if u.val + 1 = k then y else max y θ) - P.c (σ (π u))) (P.X.μ (σ (π u))) :=
            hint2.sub (MeasureTheory.integrable_const _)
          rw [MeasureTheory.integral_sub hint3 (MeasureTheory.integrable_const _),
            MeasureTheory.integral_sub hint2 (MeasureTheory.integrable_const _)]
          simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
          rw [hR]
          linarith
        have hint : ∀ u, MeasureTheory.Integrable (fun x => Fi u x * G u (x (ρ u)))
            (MeasureTheory.Measure.pi P.X.μ) := by
          intro u
          refine MeasureTheory.Integrable.bdd_mul (c := 1)
            (MeasureTheory.integrable_comp_eval (hGi u)) (FM ρ τ' u).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => ?_)
          simp only [hFi]; split_ifs <;> simp
        unfold pandoraValue
        rw [show (fun x => pandoraUtility P.c (some (ρ, τ')) x) =
          (fun x => a 0 + ∑ u, Fi u x * G u (x (ρ u))) from funext hpath]
        rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _)
          (MeasureTheory.integrable_finset_sum _ fun u _ => hint u),
          MeasureTheory.integral_finset_sum _ fun u _ => hint u]
        simp only [hFi]
        simp only [KL P.X.μ ρ τ' _ _ (hGm _)]
        rw [C0]
        simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
        refine le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => mul_nonneg ?_ (hGnn u))
        exact MeasureTheory.integral_nonneg fun x => by dsimp only; split_ifs <;> norm_num
      unfold convert convertWith
      dsimp only
      split_ifs with hkk
      · have hk0 : k = 0 := by rw [hk]; convert hkk
        have hR0 : R Y σ 0 = 0 := by
          have := stretch n 0 (fun s _ _ hKs => by
            have hs : s ∈ Finset.univ.filter K := by simpa using hKs
            have h0 : Finset.univ.filter K = ∅ := Finset.card_eq_zero.mp (by rw [← hk]; exact hk0)
            rw [h0] at hs; simp at hs)
          rw [this]; simpa using Rn Y σ n le_rfl
        rw [hR0]; simp [pandoraValue, pandoraUtility]
      · have hk0 : k ≠ 0 := by rw [hk]; convert hkk
        refine main _ _ (by omega) ?_ ?_
        · convert Tuple.monotone_sort _ using 2
        · intro u obs
          simp only [decide_eq_true_eq]
          rw [hk]
