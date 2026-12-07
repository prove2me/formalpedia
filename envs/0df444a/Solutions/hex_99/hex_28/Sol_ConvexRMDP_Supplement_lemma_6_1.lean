-- Prove2me | solution 1 for ConvexRMDP.Supplement.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:00:37.8745+00:00
-- url     : https://prove2.me/submissions/71b3540c-1761-4bae-a8cf-dc72cd7bac00

import Mathlib
import Definitions.hex_e4.hex_8b.Def_ConvexRMDP_Supplement_Assumption61
import Definitions.hex_6d.hex_da.Def_ConvexRMDP_Supplement_SRMDP_tOp
import Definitions.hex_55.hex_35.Def_ConvexRMDP_Supplement_conj

open ConvexRMDP
open ConvexRMDP.Supplement

/-- **Lemma 6.1 (corrected: ξ_s ∈ ℝ^m_+; Slater point feasible)** (Grand-Clément & Petrik,
arXiv:2209.10187v2, p.21; proof in App. F, pp.33–34). Under Assumption 6.1, for each `x ∈ [1,+∞)^S`
and `s ∈ S`,
`t̃(x)_s = max −(ξ_sᵀ g_s)*(y_s) + ∑_a ω_b(s,a) (min_{s'}{α_{sa} log(x_{s'}) + y_{sas'}/ω_b(s,a)}
   − (α_{sa}/γ) log(α_{sa}/γ) + α_{sa}/γ)`
over `ξ_s ∈ ℝ^m_+`, `y_{sa} ∈ ℝ^S`, `α_{sa} ∈ ℝ₊` (`a ∈ A`), the maximum being attained.

**Formalization Note.** The page prints `ξ_s ∈ ℝ^m`; with a negative `ξ_{si}` and an affine `g_{s,i}`
with nonzero constant term the maximum is `+∞`, and the proof (App. F, p.33) and Theorem 6.2 use
`ξ_s ∈ ℝ^m_+`, which is stated here. Assumption 6.1 is `Assumption61` (corrected Slater). `t̃` is
`SRMDP.tOp` (6.2), `ω_b` is `SRMDP.omega`. `(ξ_sᵀ g_s)(P) = ∑_i ξ_{si} g_{s,i}(P)` and its conjugate is
taken on `ℝ^{A×S}` (uncurried `A × S → ℝ`). The objective is `EReal`-valued (the conjugate may be
`+∞`); "max … = value" is `IsGreatest`. Variables `q = (ξ_s, y_s, α_s)` with `y_s : A → S → ℝ`.
`min_{s'}` is the infimum over the finite set `S`, and `0 log 0 = 0`. `A` is nonempty and
`b > 0`, as required by the uniform weights. -/
theorem solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : SRMDP S A) (b : ℝ) (hb : 0 < b) (m : ℕ) (g : S → Fin m → (A → S → ℝ) → ℝ)
    (hg : Assumption61 M m g) (x : S → ℝ) (hx : ∀ s', 1 ≤ x s') (s : S) :
    IsGreatest
      ((fun q : (Fin m → ℝ) × (A → S → ℝ) × (A → ℝ) =>
          -conj (fun P : A × S → ℝ => ((∑ i, q.1 i * g s i (Function.curry P) : ℝ) : EReal))
              (Function.uncurry q.2.1) +
            ((∑ a, M.omega b s a *
                ((⨅ s', (q.2.2 a * Real.log (x s') + q.2.1 a s' / M.omega b s a)) -
                  q.2.2 a / M.γ * Real.log (q.2.2 a / M.γ) + q.2.2 a / M.γ) : ℝ) : EReal)) ''
        {q | (∀ i, 0 ≤ q.1 i) ∧ ∀ a, 0 ≤ q.2.2 a})
      ((M.tOp b x s : ℝ) : EReal) := by
        classical
        obtain ⟨hgcv, hU, hsl⟩ := hg
        have hγ : 0 < M.γ := M.γ_pos
        have hω : ∀ a, 0 < M.omega b s a := fun a => by
          unfold SRMDP.omega expB; positivity
        have hxpos : ∀ s', 0 < x s' := fun s' => lt_of_lt_of_le one_pos (hx s')
        set F : (A → S → ℝ) → ℝ := fun P => ∑ a, M.omega b s a *
          Real.exp (M.γ * ∑ s', P a s' * Real.log (x s')) with hF
        have hFeq : (fun P : A → S → ℝ => ∑ a, M.omega b s a * ∏ s', x s' ^ (M.γ * P a s')) = F := by
          funext P; simp only [hF]; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
          rw [Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_congr rfl fun s' _ => ?_
          rw [Real.rpow_def_of_pos (hxpos s')]; congr 1; ring
        have hFc : Continuous F := by simp only [hF]; fun_prop
        obtain ⟨Ps, hPsU, hPsmin⟩ := (M.U_compact s).exists_isMinOn (M.U_nonempty s) hFc.continuousOn
        have htOp : M.tOp b x s = F Ps := by
          show sInf ((fun P : A → S → ℝ => ∑ a, M.omega b s a * ∏ s', x s' ^ (M.γ * P a s')) '' M.U s) = F Ps
          rw [hFeq]
          exact IsLeast.csInf_eq ⟨⟨Ps, hPsU, rfl⟩, by rintro _ ⟨P, hP, rfl⟩; exact hPsmin hP⟩
        have hPs : (∀ a, Ps a ∈ stdSimplex ℝ S) ∧ ∀ i, g s i Ps ≤ 0 := by
          have := hPsU; rw [hU s] at this; exact this
        have hSne : Nonempty S := by
          obtain ⟨a⟩ := (inferInstance : Nonempty A)
          by_contra hS
          rw [not_nonempty_iff] at hS
          have := (hPs.1 a).2
          simp at this
        set tt : A → ℝ := fun a => ∑ s', Ps a s' * Real.log (x s') with htt
        clear_value tt
        have hFP : F Ps = ∑ a, M.omega b s a * Real.exp (M.γ * tt a) := by rw [hF, htt]
        have lin3 : ∀ (K : ℝ) (u v w : S → ℝ), ∑ s', (u s' - K * w s') * v s' =
            ∑ s', u s' * v s' - K * ∑ s', v s' * w s' := by
          intro K u v w; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s' _ => by ring
        -- KEY (to be proven)
        have KEY : ∃ ξ : Fin m → ℝ, (∀ i, 0 ≤ ξ i) ∧ ∃ ρ : A → ℝ, ∃ π : A → S → ℝ,
            (∀ a s', ρ a ≤ π a s') ∧ ∀ P : A → S → ℝ,
              (∑ a, ∑ s', π a s' * P a s') -
                (∑ a, M.omega b s a * Real.exp (M.γ * tt a) * M.γ * ∑ s', P a s' * Real.log (x s')) -
                ∑ i, ξ i * g s i P ≤
              ∑ a, ρ a - ∑ a, M.omega b s a * Real.exp (M.γ * tt a) * M.γ * tt a := by
          have hgc : ∀ i, Continuous (g s i) := fun i => (hgcv s i).locallyLipschitz.continuous
          let ev : A → S → ((A → S → ℝ) →ₗ[ℝ] ℝ) := fun a s' =>
            (LinearMap.proj s' : (S → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (LinearMap.proj a : (A → S → ℝ) →ₗ[ℝ] (S → ℝ))
          have hev : ∀ a s' d, ev a s' d = d a s' := fun _ _ _ => rfl
          let L : (A → S → ℝ) →ₗ[ℝ] ℝ :=
            ∑ a, (M.omega b s a * Real.exp (M.γ * tt a) * M.γ) • ∑ s', Real.log (x s') • ev a s'
          have hLapp : ∀ d, L d = ∑ a, M.omega b s a * Real.exp (M.γ * tt a) * M.γ *
              ∑ s', d a s' * Real.log (x s') := by
            intro d
            simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hev]
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1; exact Finset.sum_congr rfl fun s' _ => by ring
          have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
          -- first-order optimality
          have hFO : ∀ P ∈ M.U s, 0 ≤ L (P - Ps) := by
            intro P hP
            set d := P - Ps with hd
            let φ : ℝ → ℝ := fun θ => ∑ a, M.omega b s a *
              Real.exp (M.γ * ∑ s', (Ps a s' + θ * d a s') * Real.log (x s'))
            have hφ : ∀ θ, φ θ = F (Ps + θ • d) := by
              intro θ; simp only [φ, hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hder : HasDerivAt φ (L d) 0 := by
              have : HasDerivAt φ (∑ a, M.omega b s a *
                  (Real.exp (M.γ * ∑ s', (Ps a s' + 0 * d a s') * Real.log (x s')) *
                    (M.γ * ∑ s', (1 * d a s') * Real.log (x s')))) 0 := by
                apply HasDerivAt.fun_sum; intro a _
                apply HasDerivAt.const_mul
                apply HasDerivAt.exp
                apply HasDerivAt.const_mul
                apply HasDerivAt.fun_sum; intro s' _
                exact (((hasDerivAt_id' (0:ℝ)).mul_const (d a s')).const_add (Ps a s')).mul_const
                  (Real.log (x s'))
              convert this using 1
              rw [hLapp]; refine Finset.sum_congr rfl fun a _ => ?_
              simp only [htt, zero_mul, add_zero, one_mul]; ring
            have hslope := hder.tendsto_slope_zero_right
            have hev2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
              filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
              rw [smul_eq_mul, zero_add]
              apply mul_nonneg (inv_nonneg.2 ht.1.le)
              rw [sub_nonneg, hφ, hφ, zero_smul, add_zero]
              exact hPsmin ((M.U_convex s).add_smul_sub_mem hPsU hP ⟨ht.1.le, ht.2.le⟩)
            exact ge_of_tendsto hslope hev2
          have farkasFin : ∀ (k : ℕ) (f : Fin k → ((A → S → ℝ) →ₗ[ℝ] ℝ)) (h : (A → S → ℝ) →ₗ[ℝ] ℝ),
              (∀ d, (∀ i, 0 ≤ f i d) → 0 ≤ h d) → ∃ κ : Fin k → ℝ, (∀ i, 0 ≤ κ i) ∧ h = ∑ i, κ i • f i := by
            intro k
            induction k with
            | zero =>
              intro f h H
              refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
              refine LinearMap.ext fun d => ?_
              have h1 := H d (fun i => i.elim0)
              have h2 := H (-d) (fun i => i.elim0)
              simp only [map_neg] at h2
              simp only [Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply]
              linarith
            | succ k ih =>
              intro f h H
              by_cases H' : ∀ d, (∀ i : Fin k, 0 ≤ f (Fin.castSucc i) d) → 0 ≤ h d
              · obtain ⟨κ, hκ, hh⟩ := ih (fun i => f (Fin.castSucc i)) h H'
                refine ⟨Fin.lastCases 0 κ, fun i => ?_, ?_⟩
                · refine Fin.lastCases ?_ (fun j => ?_) i
                  · simp
                  · simpa using hκ j
                · rw [Fin.sum_univ_castSucc]; simp [hh]
              · push_neg at H'
                obtain ⟨y, hy, hhy⟩ := H'
                set a := f (Fin.last k)
                have hα : a y < 0 := by
                  by_contra hc
                  push_neg at hc
                  have := H y (fun i => Fin.lastCases hc (fun j => hy j) i)
                  linarith
                set α := a y
                have hα0 : α ≠ 0 := hα.ne
                obtain ⟨κ, hκ, hh⟩ := ih (fun i => (f (Fin.castSucc i) y) • a - α • f (Fin.castSucc i))
                  ((h y) • a - α • h) (by
                    intro d hd
                    set z := d - (a d / α) • y
                    have hz : ∀ i, 0 ≤ f i z := by
                      intro i
                      refine Fin.lastCases ?_ (fun j => ?_) i
                      · simp only [z, map_sub, map_smul, smul_eq_mul]
                        show 0 ≤ a d - a d / α * a y
                        rw [div_mul_cancel₀ _ hα0]; simp
                      · have := hd j
                        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
                        simp only [z, map_sub, map_smul, smul_eq_mul]
                        have e : f j.castSucc d - a d / α * f j.castSucc y
                            = (f j.castSucc y * a d - α * f j.castSucc d) / (-α) := by
                          field_simp; ring
                        rw [e]; exact div_nonneg this (by linarith)
                    have := H z hz
                    simp only [z, map_sub, map_smul, smul_eq_mul] at this
                    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
                    have e : h y * a d - α * h d = (-α) * (h d - a d / α * h y) := by
                      field_simp; ring
                    rw [e]; exact mul_nonneg (by linarith) this)
                refine ⟨Fin.lastCases ((∑ i, κ i * f (Fin.castSucc i) y - h y) / (-α)) κ, fun i => ?_, ?_⟩
                · refine Fin.lastCases ?_ (fun j => ?_) i
                  · simp only [Fin.lastCases_last]
                    apply div_nonneg _ (by linarith)
                    have : 0 ≤ ∑ i, κ i * f (Fin.castSucc i) y :=
                      Finset.sum_nonneg fun i _ => mul_nonneg (hκ i) (hy i)
                    linarith
                  · simpa using hκ j
                · refine LinearMap.ext fun d => ?_
                  have hd := congrArg (fun φ => φ d) hh
                  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, mul_sub, Finset.sum_sub_distrib] at hd
                  rw [Fin.sum_univ_castSucc]
                  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply]
                  have e1 : ∑ i, κ i * (f i.castSucc y * a d) = (∑ i, κ i * f i.castSucc y) * a d := by
                    rw [Finset.sum_mul]; congr 1; ext; ring
                  have e2 : ∑ i, κ i * (α * f i.castSucc d) = α * ∑ i, κ i * f i.castSucc d := by
                    rw [Finset.mul_sum]; congr 1; ext; ring
                  rw [e1, e2] at hd
                  change h d = _ + _ * a d
                  field_simp
                  linarith
          -- affine data
          let aff : Fin m → Prop := fun i => ∃ φ : (A → S → ℝ) →ᵃ[ℝ] ℝ, ⇑φ = g s i
          let φi : Fin m → ((A → S → ℝ) →ᵃ[ℝ] ℝ) := fun i =>
            if h : aff i then Classical.choose h else AffineMap.const ℝ (A → S → ℝ) (0:ℝ)
          have hφi : ∀ i, aff i → ⇑(φi i) = g s i := fun i h => by
            simp only [φi, dif_pos h]; exact Classical.choose_spec h
          have hlin : ∀ i, aff i → ∀ d, g s i (Ps + d) = (φi i).linear d + g s i Ps := by
            intro i h d
            rw [← hφi i h]
            have := (φi i).map_vadd Ps d
            simpa [vadd_eq_add, add_comm] using this
          let act : Fin m → Prop := fun i => aff i ∧ g s i Ps = 0
          let G : (A × S) ⊕ (A ⊕ (A ⊕ Fin m)) → ((A → S → ℝ) →ₗ[ℝ] ℝ) :=
            Sum.elim (fun p => if Ps p.1 p.2 = 0 then ev p.1 p.2 else 0)
              (Sum.elim (fun a => ∑ s', ev a s')
                (Sum.elim (fun a => -∑ s', ev a s')
                  (fun i => if act i then -(φi i).linear else 0)))
          have hGT1 : ∀ e, (∀ j, 0 ≤ G j e) → (∀ a s', Ps a s' = 0 → 0 ≤ e a s') ∧
              (∀ a, ∑ s', e a s' = 0) ∧ ∀ i, act i → (φi i).linear e ≤ 0 := by
            intro e he
            refine ⟨fun a s' h => ?_, fun a => ?_, fun i hi => ?_⟩
            · have := he (Sum.inl (a, s'))
              simpa [G, h, hev] using this
            · have h1 := he (Sum.inr (Sum.inl a))
              have h2 := he (Sum.inr (Sum.inr (Sum.inl a)))
              simp only [G, Sum.elim_inl, Sum.elim_inr, LinearMap.sum_apply, LinearMap.neg_apply, hev] at h1 h2
              linarith
            · have := he (Sum.inr (Sum.inr (Sum.inr i)))
              simp only [G, Sum.elim_inr, if_pos hi, LinearMap.neg_apply] at this
              linarith
          have hGT2 : ∀ e, (∀ a s', Ps a s' = 0 → 0 ≤ e a s') → (∀ a, ∑ s', e a s' = 0) →
              (∀ i, act i → (φi i).linear e ≤ 0) → ∀ j, 0 ≤ G j e := by
            rintro e h1 h2 h3 (⟨a, s'⟩ | a | a | i)
            · simp only [G, Sum.elim_inl]
              split_ifs with h
              · exact h1 a s' h
              · simp
            · simp only [G, Sum.elim_inl, Sum.elim_inr, LinearMap.sum_apply, hev, h2 a, le_refl]
            · simp only [G, Sum.elim_inl, Sum.elim_inr, LinearMap.sum_apply, LinearMap.neg_apply, hev, h2 a,
                neg_zero, le_refl]
            · simp only [G, Sum.elim_inr]
              split_ifs with h
              · simp only [LinearMap.neg_apply]; linarith [h3 i h]
              · simp
          -- Slater point
          obtain ⟨P0, hP0int, hP0⟩ := hsl s
          have hP0Δ : ∀ a, P0 a ∈ stdSimplex ℝ S := intrinsicInterior_subset hP0int
          have hd0 : ∀ j, 0 ≤ G j (P0 - Ps) := by
            refine hGT2 _ (fun a s' h => ?_) (fun a => ?_) (fun i hi => ?_)
            · simp only [Pi.sub_apply, h, sub_zero]; exact (hP0Δ a).1 s'
            · simp only [Pi.sub_apply, Finset.sum_sub_distrib, (hP0Δ a).2, (hPs.1 a).2, sub_self]
            · have := hlin i hi.1 (P0 - Ps)
              rw [add_sub_cancel, hi.2, add_zero] at this
              rw [← this]; exact (hP0 i).1 hi.1
          let cc : Fin m → ℝ := fun i => if aff i then 1 else 0
          have hP0cc : ∀ i, g s i P0 - cc i < 0 := by
            intro i
            by_cases h : aff i
            · simp only [cc, if_pos h]; linarith [(hP0 i).1 h]
            · simp only [cc, if_neg h, sub_zero]; exact (hP0 i).2 h
          let O : Set ((Fin m → ℝ) × (A → S → ℝ) × ℝ) := {z | ∃ e, (∀ j, 0 ≤ G j e) ∧
            (∀ i, g s i (Ps + (z.2.1 + e)) - cc i < z.1 i) ∧ L (z.2.1 + e) < z.2.2}
          have hOopen : IsOpen O := by
            have : O = ⋃ e ∈ {e | ∀ j, 0 ≤ G j e}, {z : (Fin m → ℝ) × (A → S → ℝ) × ℝ |
                (∀ i, g s i (Ps + (z.2.1 + e)) - cc i < z.1 i) ∧ L (z.2.1 + e) < z.2.2} := by
              ext z; simp only [O, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
            rw [this]
            refine isOpen_biUnion fun e _ => ?_
            rw [Set.setOf_and, Set.setOf_forall]
            exact (isOpen_iInter_of_finite fun i => isOpen_lt
                (((hgc i).comp (continuous_const.add (continuous_snd.fst.add continuous_const))).sub
                  continuous_const) ((continuous_apply i).comp continuous_fst)).inter
              (isOpen_lt (hLc.comp (continuous_snd.fst.add continuous_const)) continuous_snd.snd)
          have hOconv : Convex ℝ O := by
            rw [convex_iff_forall_pos]
            rintro ⟨u1, w1, t1⟩ ⟨e1, he1, hu1, ht1⟩ ⟨u2, w2, t2⟩ ⟨e2, he2, hu2, ht2⟩ a b ha hb hab
            simp only at hu1 ht1 hu2 ht2
            refine ⟨a • e1 + b • e2, fun j => ?_, fun i => ?_, ?_⟩
            · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
              exact add_nonneg (mul_nonneg ha.le (he1 j)) (mul_nonneg hb.le (he2 j))
            · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hx : Ps + ((a • w1 + b • w2) + (a • e1 + b • e2)) =
                  a • (Ps + (w1 + e1)) + b • (Ps + (w2 + e2)) := by
                funext a' s'
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                linear_combination (-(Ps a' s')) * hab
              rw [hx]
              have hcv := (hgcv s i).2 (Set.mem_univ (Ps + (w1 + e1))) (Set.mem_univ (Ps + (w2 + e2)))
                ha.le hb.le hab
              simp only [smul_eq_mul] at hcv
              have hc2 : cc i = a * cc i + b * cc i := by rw [← add_mul, hab, one_mul]
              have k1 := mul_lt_mul_of_pos_left (hu1 i) ha
              have k2 := mul_lt_mul_of_pos_left (hu2 i) hb
              rw [mul_sub] at k1 k2
              linarith
            · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
              have hx : (a • w1 + b • w2) + (a • e1 + b • e2) = a • (w1 + e1) + b • (w2 + e2) := by
                module
              rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
              nlinarith [mul_lt_mul_of_pos_left ht1 ha, mul_lt_mul_of_pos_left ht2 hb]
          have h0O : (0 : (Fin m → ℝ) × (A → S → ℝ) × ℝ) ∉ O := by
            rintro ⟨e, he, hu, ht⟩
            simp only [Prod.fst_zero, Prod.snd_zero, zero_add, Pi.zero_apply] at hu ht
            obtain ⟨hz, hrow, hact⟩ := hGT1 e he
            have hevt : ∀ᶠ θ in nhdsWithin (0:ℝ) (Set.Ioi 0), Ps + θ • e ∈ M.U s := by
              have h1 : ∀ᶠ θ in nhdsWithin (0:ℝ) (Set.Ioi 0), θ ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
              have h2 : ∀ᶠ θ in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ a s', 0 < Ps a s' →
                  0 < Ps a s' + θ * e a s' := by
                rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro s'
                by_cases hp : 0 < Ps a s'
                · have hc : Continuous (fun θ : ℝ => Ps a s' + θ * e a s') := by fun_prop
                  have := hc.continuousAt (x := 0) |>.eventually (lt_mem_nhds (by simpa using hp))
                  exact (this.filter_mono nhdsWithin_le_nhds).mono fun θ hθ _ => hθ
                · exact Filter.Eventually.of_forall fun θ h => absurd h hp
              have h3 : ∀ᶠ θ in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ i, g s i Ps < 0 →
                  g s i (Ps + θ • e) < 0 := by
                rw [Filter.eventually_all]; intro i
                by_cases hp : g s i Ps < 0
                · have hc : Continuous (fun θ : ℝ => g s i (Ps + θ • e)) := (hgc i).comp (by fun_prop)
                  have := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds (by simpa using hp))
                  exact (this.filter_mono nhdsWithin_le_nhds).mono fun θ hθ _ => hθ
                · exact Filter.Eventually.of_forall fun θ h => absurd h hp
              filter_upwards [h1, h2, h3] with θ hθ1 hθ2 hθ3
              rw [hU s]
              refine ⟨fun a => ⟨fun s' => ?_, ?_⟩, fun i => ?_⟩
              · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rcases ((hPs.1 a).1 s').eq_or_lt with h | h
                · rw [← h, zero_add]; exact mul_nonneg hθ1.1.le (hz a s' h.symm)
                · exact (hθ2 a s' h).le
              · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                  ← Finset.mul_sum, hrow a, (hPs.1 a).2, mul_zero, add_zero]
              · by_cases hai : aff i
                · rcases (hPs.2 i).eq_or_lt with h | h
                  · rw [hlin i hai, map_smul, smul_eq_mul, h]
                    have := hact i ⟨hai, h⟩
                    nlinarith [hθ1.1]
                  · exact (hθ3 i h).le
                · have hgi := hu i
                  simp only [cc, if_neg hai, sub_zero] at hgi
                  have hx : Ps + θ • e = (1 - θ) • Ps + θ • (Ps + e) := by module
                  rw [hx]
                  have := (hgcv s i).2 (Set.mem_univ Ps) (Set.mem_univ (Ps + e))
                    (by linarith [hθ1.2] : (0:ℝ) ≤ 1 - θ) hθ1.1.le (by ring)
                  simp only [smul_eq_mul] at this
                  nlinarith [hPs.2 i, hθ1.1, hθ1.2]
            obtain ⟨θ, hθU, hθpos⟩ := (hevt.and self_mem_nhdsWithin).exists
            have := hFO _ hθU
            rw [add_sub_cancel_left, map_smul, smul_eq_mul] at this
            have hθ0 : (0:ℝ) < θ := hθpos
            nlinarith
          obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hOconv hOopen h0O
          simp only [map_zero] at hf
          have hfd : ∀ (u : Fin m → ℝ) (w : A → S → ℝ) (t : ℝ), f (u, w, t) =
              ∑ i, u i * f (Pi.single i 1, 0, 0) + f (0, w, 0) + t * f (0, 0, 1) := by
            intro u w t
            have : ((u, w, t) : (Fin m → ℝ) × (A → S → ℝ) × ℝ) =
                ∑ i, u i • ((Pi.single i 1, 0, 0) : (Fin m → ℝ) × (A → S → ℝ) × ℝ) + (0, w, 0) +
                  t • ((0, 0, 1) : (Fin m → ℝ) × (A → S → ℝ) × ℝ) := by
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext k; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
              · simp [Prod.snd_sum, Prod.fst_sum]
              · simp [Prod.snd_sum]
            rw [this, map_add, map_add, map_sum, map_smul]
            simp only [map_smul, smul_eq_mul]
          set μ := -f (0, 0, 1) with hμdef
          let lam : Fin m → ℝ := fun i => -f (Pi.single i 1, 0, 0)
          let η : (A → S → ℝ) →ₗ[ℝ] ℝ := (f : _ →ₗ[ℝ] ℝ) ∘ₗ
            (LinearMap.inr ℝ (Fin m → ℝ) ((A → S → ℝ) × ℝ) ∘ₗ LinearMap.inl ℝ (A → S → ℝ) ℝ)
          have hη : ∀ w, η w = f (0, w, 0) := fun w => rfl
          have hfd' : ∀ u w t, f (u, w, t) = -∑ i, lam i * u i + η w - μ * t := by
            intro u w t
            rw [hfd, hη]
            have : ∑ i, lam i * u i = -∑ i, u i * f (Pi.single i 1, 0, 0) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [lam]; ring
            rw [this, hμdef]; ring
          set t0 : ℝ := |L (P0 - Ps)| + 1 with ht0
          have ht0pos : 0 < t0 := by positivity
          have hbase : ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
              ((u, 0, t0) : (Fin m → ℝ) × (A → S → ℝ) × ℝ) ∈ O := by
            intro u hu
            refine ⟨P0 - Ps, hd0, fun i => ?_, ?_⟩
            · simp only [zero_add, add_sub_cancel]; exact lt_of_lt_of_le (hP0cc i) (hu i)
            · simp only [zero_add]; have := le_abs_self (L (P0 - Ps)); linarith
          have hμ : 0 < μ := by
            have := hf _ (hbase 0 (fun _ => le_rfl))
            rw [hfd'] at this
            simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, map_zero, zero_add] at this
            nlinarith
          have hlam : ∀ i, 0 ≤ lam i := by
            intro i
            by_contra hneg
            push_neg at hneg
            set k := (μ * t0 + 1) / (-lam i) with hk
            have hkpos : 0 < k := div_pos (by positivity) (by linarith)
            have := hf _ (hbase (fun j => if j = i then k else 0) (fun j => by split_ifs <;> linarith))
            rw [hfd'] at this
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero] at this
            have hk2 : lam i * k = -(μ * t0 + 1) := by
              rw [hk, mul_div_assoc', div_eq_iff (by linarith : -lam i ≠ 0)]; ring
            linarith
          have hmain : ∀ d e, (∀ j, 0 ≤ G j e) →
              0 ≤ ∑ i, lam i * (g s i (Ps + d) - cc i) + μ * L d - η (d - e) := by
            intro d e he
            set X := ∑ i, lam i * (g s i (Ps + d) - cc i) + μ * L d - η (d - e) with hX
            have hδ : ∀ δ > 0, -(δ * (∑ i, lam i + μ)) < X := by
              intro δ hδ
              have hmem : ((fun i => g s i (Ps + d) - cc i + δ, d - e, L d + δ) :
                  (Fin m → ℝ) × (A → S → ℝ) × ℝ) ∈ O :=
                ⟨e, he, fun i => by simp only [sub_add_cancel]; linarith,
                  by simp only [sub_add_cancel]; linarith⟩
              have := hf _ hmem
              rw [hfd'] at this
              have e1 : ∑ i, lam i * (g s i (Ps + d) - cc i + δ) =
                  ∑ i, lam i * (g s i (Ps + d) - cc i) + δ * ∑ i, lam i := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
              rw [e1] at this
              rw [hX]; nlinarith
            by_contra hXn
            push_neg at hXn
            have hpos : 0 < ∑ i, lam i + μ := by
              have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hlam i
              linarith
            have := hδ (-X / (2 * (∑ i, lam i + μ))) (div_pos (by linarith) (by linarith))
            have e2 : -X / (2 * (∑ i, lam i + μ)) * (∑ i, lam i + μ) = -X / 2 := by
              field_simp
            linarith
          have hηT : ∀ e, (∀ j, 0 ≤ G j e) → 0 ≤ η e := by
            intro e he
            by_contra hneg
            push_neg at hneg
            set C0 := ∑ i, lam i * (g s i Ps - cc i) with hC0
            set k := (|C0| + 1) / (-η e) with hk
            have hkpos : 0 < k := div_pos (by positivity) (by linarith)
            have hke : ∀ j, 0 ≤ G j (k • e) := fun j => by
              rw [map_smul, smul_eq_mul]; exact mul_nonneg hkpos.le (he j)
            have := hmain 0 (k • e) hke
            simp only [map_zero, mul_zero, add_zero, zero_sub, map_neg, sub_neg_eq_add, map_smul,
              smul_eq_mul] at this
            have hk2 : k * η e = -(|C0| + 1) := by
              rw [hk, div_mul_eq_mul_div, div_eq_iff (by linarith : -η e ≠ 0)]; ring
            have := le_abs_self C0
            linarith [hC0]
          obtain ⟨κ0, hκ0, hκ0eq⟩ := farkasFin _
            (fun i => G ((Fintype.equivFin ((A × S) ⊕ (A ⊕ (A ⊕ Fin m)))).symm i)) η
            (fun d hd => hηT d (fun j => by
              simpa using hd (Fintype.equivFin ((A × S) ⊕ (A ⊕ (A ⊕ Fin m))) j)))
          set κ : (A × S) ⊕ (A ⊕ (A ⊕ Fin m)) → ℝ :=
            fun j => κ0 (Fintype.equivFin ((A × S) ⊕ (A ⊕ (A ⊕ Fin m))) j) with hκdef
          have hκ : ∀ j, 0 ≤ κ j := fun j => hκ0 _
          have hκeq : η = ∑ j, κ j • G j := by
            rw [hκ0eq, ← (Fintype.equivFin ((A × S) ⊕ (A ⊕ (A ⊕ Fin m)))).symm.sum_comp
              (fun j => κ j • G j)]
            simp [κ]
          -- unnormalized multipliers
          let ρt : A → ℝ := fun a => κ (Sum.inr (Sum.inl a)) - κ (Sum.inr (Sum.inr (Sum.inl a)))
          let πt : A → S → ℝ := fun a s' => (if Ps a s' = 0 then κ (Sum.inl (a, s')) else 0) + ρt a
          let κt : Fin m → ℝ := fun i => if act i then κ (Sum.inr (Sum.inr (Sum.inr i))) else 0
          have hηP : ∀ P : A → S → ℝ, η (P - Ps) =
              ∑ a, (∑ s', πt a s' * P a s' - ρt a) - ∑ i, κt i * g s i P := by
            intro P
            rw [hκeq, LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
              Fintype.sum_sum_type, Fintype.sum_prod_type]
            have h1 : ∀ a, (∑ s', (κ (Sum.inl (a, s')) • G (Sum.inl (a, s'))) (P - Ps)) +
                (κ (Sum.inr (Sum.inl a)) • G (Sum.inr (Sum.inl a))) (P - Ps) +
                (κ (Sum.inr (Sum.inr (Sum.inl a))) • G (Sum.inr (Sum.inr (Sum.inl a)))) (P - Ps) =
                ∑ s', πt a s' * P a s' - ρt a := by
              intro a
              simp only [G, Sum.elim_inl, Sum.elim_inr, LinearMap.smul_apply, smul_eq_mul,
                LinearMap.sum_apply, LinearMap.neg_apply, hev, Pi.sub_apply, Finset.sum_sub_distrib,
                (hPs.1 a).2]
              have e1 : ∀ s', κ (Sum.inl (a, s')) * (if Ps a s' = 0 then ev a s' else 0) (P - Ps) =
                  (if Ps a s' = 0 then κ (Sum.inl (a, s')) else 0) * P a s' := by
                intro s'
                split_ifs with h
                · rw [hev]; simp [h]
                · simp
              rw [Finset.sum_congr rfl fun s' _ => e1 s']
              simp only [πt, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
            have h2 : ∀ i, (κ (Sum.inr (Sum.inr (Sum.inr i))) • G (Sum.inr (Sum.inr (Sum.inr i))))
                (P - Ps) = -(κt i * g s i P) := by
              intro i
              simp only [G, Sum.elim_inr, LinearMap.smul_apply, smul_eq_mul, κt]
              split_ifs with h
              · have := hlin i h.1 (P - Ps)
                rw [add_sub_cancel, h.2, add_zero] at this
                rw [LinearMap.neg_apply, ← this]; ring
              · simp
            rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_neg_distrib, ← add_assoc,
              ← Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib,
              Finset.sum_congr rfl fun a _ => h1 a]
            ring
          have hLPs : L Ps = ∑ a, M.omega b s a * Real.exp (M.γ * tt a) * M.γ * tt a := by
            rw [hLapp, htt]
          refine ⟨fun i => (lam i + κt i) / μ, fun i => div_nonneg (add_nonneg (hlam i)
            (by simp only [κt]; split_ifs; exacts [hκ _, le_rfl])) hμ.le,
            fun a => ρt a / μ, fun a s' => πt a s' / μ, fun a s' => div_le_div_of_nonneg_right
              (by simp only [πt]; split_ifs; exacts [by linarith [hκ (Sum.inl (a, s'))], by linarith])
              hμ.le, fun P => ?_⟩
          have hm := hmain (P - Ps) 0 (fun j => by simp)
          rw [add_sub_cancel, sub_zero, hηP, map_sub] at hm
          have hcc : 0 ≤ ∑ i, lam i * cc i := Finset.sum_nonneg fun i _ =>
            mul_nonneg (hlam i) (by simp only [cc]; split_ifs <;> norm_num)
          have hsplit : ∑ i, lam i * (g s i P - cc i) = ∑ i, lam i * g s i P - ∑ i, lam i * cc i := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          have key : (∑ a, ∑ s', πt a s' * P a s') - μ * L P - ∑ i, (lam i + κt i) * g s i P ≤
              ∑ a, ρt a - μ * L Ps := by
            have e3 : ∑ i, (lam i + κt i) * g s i P = ∑ i, lam i * g s i P + ∑ i, κt i * g s i P := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
            have e4 : ∑ a, (∑ s', πt a s' * P a s' - ρt a) = ∑ a, ∑ s', πt a s' * P a s' - ∑ a, ρt a :=
              Finset.sum_sub_distrib _ _
            rw [e3]; rw [hsplit, e4] at hm
            linarith
          rw [← hLapp P, ← hLPs]
          have e5 : ∑ a, ∑ s', πt a s' / μ * P a s' = (∑ a, ∑ s', πt a s' * P a s') / μ := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s' _ => by ring
          have e6 : ∑ i, (lam i + κt i) / μ * g s i P = (∑ i, (lam i + κt i) * g s i P) / μ := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
          have e7 : ∑ a, ρt a / μ = (∑ a, ρt a) / μ := (Finset.sum_div _ _ _).symm
          rw [e5, e6, e7]
          have := div_le_div_of_nonneg_right key hμ.le
          have e8 : ((∑ a, ∑ s', πt a s' * P a s') - μ * L P - ∑ i, (lam i + κt i) * g s i P) / μ =
              (∑ a, ∑ s', πt a s' * P a s') / μ - L P - (∑ i, (lam i + κt i) * g s i P) / μ := by
            field_simp
          have e9 : (∑ a, ρt a - μ * L Ps) / μ = (∑ a, ρt a) / μ - L Ps := by
            field_simp
          linarith
        -- Fenchel-Young
        have FY : ∀ β u : ℝ, 0 ≤ β → β * u - β * Real.log β + β ≤ Real.exp u := by
          intro β u hβ
          rcases hβ.eq_or_lt with h | h
          · subst h; simp; positivity
          · have h1 := Real.add_one_le_exp (u - Real.log β)
            rw [Real.exp_sub, Real.exp_log h] at h1
            have h2 : β * (u - Real.log β + 1) ≤ Real.exp u := by
              have := mul_le_mul_of_nonneg_left h1 h.le
              rwa [mul_div_cancel₀ _ h.ne'] at this
            linarith
        -- EReal helpers
        have Eub : ∀ (X : EReal) (r k : ℝ), (k : EReal) ≤ X → -X + (r : EReal) ≤ ((r - k : ℝ) : EReal) := by
          intro X r k h
          have h1 : -X ≤ ((-k : ℝ) : EReal) := by rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 h
          calc -X + (r : EReal) ≤ ((-k : ℝ) : EReal) + (r : EReal) := add_le_add_left h1 _
            _ = ((r - k : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
        have Elb : ∀ (X : EReal) (r k : ℝ), X ≤ (k : EReal) → ((r - k : ℝ) : EReal) ≤ -X + (r : EReal) := by
          intro X r k h
          have h1 : ((-k : ℝ) : EReal) ≤ -X := by rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 h
          calc ((r - k : ℝ) : EReal) = ((-k : ℝ) : EReal) + (r : EReal) := by
                rw [← EReal.coe_add]; congr 1; ring
            _ ≤ -X + (r : EReal) := add_le_add_left h1 _
        have hbdd : ∀ f : S → ℝ, BddBelow (Set.range f) := fun f => (Set.finite_range f).bddBelow
        rw [htOp]
        have main : ∀ (T : Set EReal) (v : EReal), v ∈ upperBounds T → (v ∈ upperBounds T → v ∈ T) →
            IsGreatest T v := fun T v h1 h2 => ⟨h2 h1, h1⟩
        apply main
        · rintro _ ⟨⟨ξ, y, α⟩, ⟨hξ, hα⟩, rfl⟩
          dsimp only
          have hc : ((∑ p, Function.uncurry y p * Function.uncurry Ps p - ∑ i, ξ i * g s i Ps : ℝ) : EReal)
              ≤ conj (fun P : A × S → ℝ => ((∑ i, ξ i * g s i (Function.curry P) : ℝ) : EReal))
                (Function.uncurry y) := by
            unfold conj
            refine le_trans ?_ (le_iSup _ (Function.uncurry Ps))
            dsimp only
            rw [Function.curry_uncurry, EReal.coe_sub]
          refine le_trans (Eub _ _ _ hc) ?_
          rw [EReal.coe_le_coe_iff]
          have hh : ∑ i, ξ i * g s i Ps ≤ 0 :=
            Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hξ i) (hPs.2 i)
          have hY : ∑ p, Function.uncurry y p * Function.uncurry Ps p = ∑ a, ∑ s', Ps a s' * y a s' := by
            rw [Fintype.sum_prod_type]; simp only [Function.uncurry_apply_pair]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => by ring
          have hI : ∀ a, M.omega b s a * ((⨅ s', (α a * Real.log (x s') + y a s' / M.omega b s a)) -
              α a / M.γ * Real.log (α a / M.γ) + α a / M.γ) ≤
              M.omega b s a * Real.exp (M.γ * tt a) + ∑ s', Ps a s' * y a s' := by
            intro a
            have h1 : (⨅ s', (α a * Real.log (x s') + y a s' / M.omega b s a)) ≤
                ∑ s', Ps a s' * (α a * Real.log (x s') + y a s' / M.omega b s a) := by
              calc (⨅ s', (α a * Real.log (x s') + y a s' / M.omega b s a))
                  = ∑ s', Ps a s' * (⨅ s', (α a * Real.log (x s') + y a s' / M.omega b s a)) := by
                    rw [← Finset.sum_mul, (hPs.1 a).2, one_mul]
                _ ≤ _ := Finset.sum_le_sum fun s' _ =>
                    mul_le_mul_of_nonneg_left (ciInf_le (hbdd _) s') ((hPs.1 a).1 s')
            have h2 : ∑ s', Ps a s' * (α a * Real.log (x s') + y a s' / M.omega b s a) =
                α a * tt a + (∑ s', Ps a s' * y a s') / M.omega b s a := by
              simp only [htt, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
              congr 1 <;> refine Finset.sum_congr rfl fun s' _ => by ring
            have h3 := FY (α a / M.γ) (M.γ * tt a) (div_nonneg (hα a) hγ.le)
            have h4 : α a / M.γ * (M.γ * tt a) = α a * tt a := by field_simp
            rw [h4] at h3
            have h5 : M.omega b s a * ((∑ s', Ps a s' * y a s') / M.omega b s a) = ∑ s', Ps a s' * y a s' :=
              mul_div_cancel₀ _ (hω a).ne'
            have := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (hω a).le
            nlinarith [hω a]
          have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hI a
          rw [Finset.sum_add_distrib] at this
          rw [hY, hFP]; linarith
        · intro hub
          obtain ⟨ξ, hξ, ρ, π, hπ, hkey⟩ := KEY
          refine ⟨(ξ, fun a s' => π a s' - M.omega b s a * Real.exp (M.γ * tt a) * M.γ * Real.log (x s'),
            fun a => M.γ * Real.exp (M.γ * tt a)), ⟨hξ, fun a => by positivity⟩, ?_⟩
          refine le_antisymm (hub ⟨_, ⟨hξ, fun a => by positivity⟩, rfl⟩) ?_
          · dsimp only
            have hc : conj (fun P : A × S → ℝ => ((∑ i, ξ i * g s i (Function.curry P) : ℝ) : EReal))
                (Function.uncurry fun a s' => π a s' - M.omega b s a * Real.exp (M.γ * tt a) * M.γ *
                  Real.log (x s')) ≤
                ((∑ a, ρ a - ∑ a, M.omega b s a * Real.exp (M.γ * tt a) * M.γ * tt a : ℝ) : EReal) := by
              unfold conj
              refine iSup_le fun P => ?_
              rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
              have := hkey (Function.curry P)
              rw [Fintype.sum_prod_type]
              simp only [Function.uncurry_apply_pair]
              have e : ∑ a, ∑ s', (π a s' - M.omega b s a * Real.exp (M.γ * tt a) * M.γ * Real.log (x s')) *
                  P (a, s') = (∑ a, ∑ s', π a s' * Function.curry P a s') -
                  (∑ a, M.omega b s a * Real.exp (M.γ * tt a) * M.γ *
                    ∑ s', Function.curry P a s' * Real.log (x s')) := by
                rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
                exact lin3 _ (π a) (fun s' => P (a, s')) (fun s' => Real.log (x s'))
              rw [e]; exact this
            refine le_trans ?_ (Elb _ _ _ hc)
            rw [EReal.coe_le_coe_iff]
            have hI : ∀ a, ρ a ≤ M.omega b s a * ⨅ s', (M.γ * Real.exp (M.γ * tt a) * Real.log (x s') +
                (π a s' - M.omega b s a * Real.exp (M.γ * tt a) * M.γ * Real.log (x s')) / M.omega b s a) := by
              intro a
              have : ρ a / M.omega b s a ≤ ⨅ s', (M.γ * Real.exp (M.γ * tt a) * Real.log (x s') +
                (π a s' - M.omega b s a * Real.exp (M.γ * tt a) * M.γ * Real.log (x s')) / M.omega b s a) := by
                refine le_ciInf fun s' => ?_
                have e : M.γ * Real.exp (M.γ * tt a) * Real.log (x s') +
                  (π a s' - M.omega b s a * Real.exp (M.γ * tt a) * M.γ * Real.log (x s')) / M.omega b s a
                  = π a s' / M.omega b s a := by have := (hω a).ne'; field_simp; ring
                rw [e]; exact div_le_div_of_nonneg_right (hπ a s') (hω a).le
              have := mul_le_mul_of_nonneg_left this (hω a).le
              rwa [mul_div_cancel₀ _ (hω a).ne'] at this
            have hβ : ∀ a, M.γ * Real.exp (M.γ * tt a) / M.γ = Real.exp (M.γ * tt a) := fun a =>
              mul_div_cancel_left₀ _ hγ.ne'
            have key : ∀ a, ρ a + M.omega b s a * Real.exp (M.γ * tt a) -
                M.omega b s a * Real.exp (M.γ * tt a) * M.γ * tt a ≤
                M.omega b s a * ((⨅ s', (M.γ * Real.exp (M.γ * tt a) * Real.log (x s') +
                (π a s' - M.omega b s a * Real.exp (M.γ * tt a) * M.γ * Real.log (x s')) / M.omega b s a)) -
                M.γ * Real.exp (M.γ * tt a) / M.γ * Real.log (M.γ * Real.exp (M.γ * tt a) / M.γ) +
                M.γ * Real.exp (M.γ * tt a) / M.γ) := by
              intro a
              rw [hβ, Real.log_exp]
              nlinarith [hI a]
            have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => key a
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
            rw [hFP]
            linarith
