-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_6_3_iv
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:24.629862+00:00
-- url     : https://prove2.me/submissions/5bcf0ed4-0f36-4337-938b-73bdb24c1629

import Mathlib
import Definitions.hex_90.hex_14.Def_ArapostathisAC_CanonicalTriplet_CMP
import Definitions.hex_b6.hex_06.Def_ArapostathisAC_VanishingDiscount_Supplement_BorelCriteria

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open ArapostathisAC.CanonicalTriplet

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 6.3 (iv) (p. 318). Let `(ρ, h, π*)` be a canonical triplet and `c ∈ 𝓜_b(K)`. Then for
every `β ∈ (0, 1)` and every `x ∈ S`,
`h⁻(x) + ρ(x)/(1 − β) ≤ J*_β(x) ≤ h⁺(x) + ρ(x)/(1 − β)`,
where `h⁺ = h − inf h` and `h⁻ = h − sup h` (p. 283). -/
theorem solution {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (M : BorelCMP S A) (hc : CostBounded M) (ρ h : S → ℝ) (πs : Policy M)
    (hcan : IsCanonical M ρ h πs) (β : ℝ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (x : S) :
    (((h x - ⨆ y, h y) + ρ x / (1 - β) : ℝ) : EReal) ≤ (discValue M β x : EReal) ∧
      (discValue M β x : EReal) ≤ (((h x - ⨅ y, h y) + ρ x / (1 - β) : ℝ) : EReal) := by
        classical
        have : Nonempty S := ⟨x⟩
        obtain ⟨Cc, hCc⟩ := hc
        obtain ⟨-, ⟨hhm, Ch, hCh⟩, hcanN⟩ := hcan
        obtain ⟨hβ0, hβ1⟩ := hβ
        have hinit (π : Policy M) : IsProbabilityMeasure (initMeasure π x) := by
          unfold initMeasure
          exact Measure.isProbabilityMeasure_map (measurable_const.prodMk measurable_id).aemeasurable
        have hprob (π : Policy M) : IsProbabilityMeasure (pathMeasure M π x) := by
          have := hinit π
          unfold pathMeasure
          infer_instance
        have hmarg0 (π : Policy M) :
            (pathMeasure M π x).map (fun ω => ω 0) = initMeasure π x := by
          unfold pathMeasure Kernel.trajMeasure
          have he : (fun ω : ℕ → S × A => ω 0) =
              (fun z : (j : Finset.Iic 0) → S × A => z ⟨0, by simp⟩) ∘
                Preorder.frestrictLe 0 := rfl
          rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
            Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
            Kernel.partialTraj_le le_rfl, Measure.deterministic_comp_eq_map]
          change Measure.map (fun z : (j : Finset.Iic 0) → S × A => z ⟨0, by simp⟩)
            (Measure.map id _) = _
          rw [Measure.map_id, Measure.map_map (measurable_pi_apply _) (by fun_prop)]
          exact Measure.map_id
        have hstep (π : Policy M) (t : ℕ) (g : (S × A) → ℝ≥0∞)
            (hg : Measurable g) :
            (∫⁻ ω, g (ω (t + 1)) ∂pathMeasure M π x) =
            ∫⁻ ω, ∫⁻ y, g y ∂stepKernel M π t (Preorder.frestrictLe t ω)
              ∂pathMeasure M π x := by
          have := hinit π
          have hh := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ => S × A) (μ₀ := initMeasure π x) (κ := stepKernel M π) (a := t)
          have he := congrArg (fun μ => ∫⁻ p, g p.2 ∂μ) hh
          rw [Measure.lintegral_compProd (show Measurable (fun p : ((j : Finset.Iic t) → S × A) × (S × A) => g p.2) from hg.comp measurable_snd),
            lintegral_map (f := fun p : ((j : Finset.Iic t) → S × A) × (S × A) => g p.2) (hg.comp measurable_snd) (by fun_prop)] at he
          change (∫⁻ z, ∫⁻ y, g y ∂stepKernel M π t z
            ∂(pathMeasure M π x).map (Preorder.frestrictLe t)) = _ at he
          rw [lintegral_map (f := fun z => ∫⁻ y, g y ∂stepKernel M π t z)
            hg.lintegral_kernel (Preorder.measurable_frestrictLe t)] at he
          exact he.symm
        have hsupport (π : Policy M) (T : Set (S × A))
            (hT : MeasurableSet T) (h0 : initMeasure π x Tᶜ = 0)
            (hs : ∀ t hist, stepKernel M π t hist Tᶜ = 0) (t : ℕ) :
            ∀ᵐ ω ∂pathMeasure M π x, ω t ∈ T := by
          rw [ae_iff]
          change (pathMeasure M π x) ((fun ω => ω t) ⁻¹' Tᶜ) = 0
          cases t with
          | zero =>
            rw [← Measure.map_apply (measurable_pi_apply 0) hT.compl, hmarg0]
            exact h0
          | succ t =>
            rw [← lintegral_indicator_one (hT.compl.preimage (measurable_pi_apply (t + 1)))]
            have hh := hstep π t (Tᶜ.indicator (1 : (S × A) → ℝ≥0∞))
              (measurable_one.indicator hT.compl)
            simp_rw [lintegral_indicator_one hT.compl, hs, lintegral_zero] at hh
            simpa only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply] using hh
        have hadm (π : Policy M) (t : ℕ) :
            ∀ᵐ ω ∂pathMeasure M π x, (ω t).2 ∈ M.U (ω t).1 := by
          apply hsupport π _ M.K_meas
          · unfold initMeasure
            rw [Measure.map_apply (show Measurable (fun a : A => (x, a)) from
              measurable_const.prodMk measurable_id) M.K_meas.compl]
            exact π.adm 0 (fun j => j.elim0, x)
          · intro n hist
            unfold stepKernel
            set_option backward.isDefEq.respectTransparency false in
            erw [Kernel.compProd_apply M.K_meas.compl]
            simp only [Kernel.comap_apply]
            change (∫⁻ j, π.rule (n + 1) (histFin n hist, j) (M.U j)ᶜ
              ∂M.P (lastPair n hist)) = 0
            simp only [π.adm, lintegral_zero]
        have hcae (π : Policy M) (t : ℕ) :
            ∀ᵐ ω ∂pathMeasure M π x, 0 ≤ M.c (ω t) ∧ M.c (ω t) ≤ Cc := by
          filter_upwards [hadm π t] with ω hω
          have h1 := M.c_nonneg (ω t).1 (ω t).2 hω
          have h2 := hCc (ω t).1 (ω t).2 hω
          exact ⟨h1, le_trans (le_abs_self _) h2⟩
        have hcint (π : Policy M) (t : ℕ) :
            Integrable (fun ω => M.c (ω t)) (pathMeasure M π x) := by
          have := hprob π
          refine Integrable.of_bound
            (M.c_meas.comp (measurable_pi_apply t)).aestronglyMeasurable Cc ?_
          filter_upwards [hcae π t] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
          exact hω.2
        have hhint (π : Policy M) (N : ℕ) :
            Integrable (fun ω => h (ω N).1) (pathMeasure M π x) := by
          have := hprob π
          refine Integrable.of_bound
            (hhm.comp (measurable_fst.comp (measurable_pi_apply N))).aestronglyMeasurable Ch ?_
          exact Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hCh _)
        let e : Policy M → ℕ → ℝ := fun π t => ∫ ω, M.c (ω t) ∂pathMeasure M π x
        let a : Policy M → ℕ → ℝ := fun π N => ∑ t ∈ Finset.range N, e π t
        have he0 (π : Policy M) (t : ℕ) : 0 ≤ e π t :=
          integral_nonneg_of_ae (by filter_upwards [hcae π t] with ω hω; exact hω.1)
        have heC (π : Policy M) (t : ℕ) : e π t ≤ Cc := by
          have := hprob π
          have hh : e π t ≤ ∫ ω, Cc ∂pathMeasure M π x :=
            integral_mono_ae (hcint π t) (integrable_const _)
              (by filter_upwards [hcae π t] with ω hω; exact hω.2)
          simpa using hh
        have hJN (π : Policy M) (N : ℕ) :
            JN M π N h x = a π N + ∫ ω, h (ω N).1 ∂pathMeasure M π x := by
          unfold JN
          rw [integral_add (integrable_finsetSum _ (fun t _ => hcint π t)) (hhint π N),
            integral_finsetSum _ (fun t _ => hcint π t)]
        have hbddA : BddAbove (Set.range h) := ⟨Ch, by
          rintro _ ⟨y, rfl⟩; exact le_trans (le_abs_self _) (hCh y)⟩
        have hbddB : BddBelow (Set.range h) := ⟨-Ch, by
          rintro _ ⟨y, rfl⟩; exact neg_le_of_abs_le (hCh y)⟩
        have hIup (π : Policy M) (N : ℕ) : ∫ ω, h (ω N).1 ∂pathMeasure M π x ≤ ⨆ y, h y := by
          have := hprob π
          have hh : ∫ ω, h (ω N).1 ∂pathMeasure M π x ≤ ∫ ω, (⨆ y, h y) ∂pathMeasure M π x :=
            integral_mono (hhint π N) (integrable_const _) (fun ω => le_ciSup hbddA _)
          simpa using hh
        have hIlo (π : Policy M) (N : ℕ) : (⨅ y, h y) ≤ ∫ ω, h (ω N).1 ∂pathMeasure M π x := by
          have := hprob π
          have hh : ∫ ω, (⨅ y, h y) ∂pathMeasure M π x ≤ ∫ ω, h (ω N).1 ∂pathMeasure M π x :=
            integral_mono (integrable_const _) (hhint π N) (fun ω => ciInf_le hbddB _)
          simpa using hh
        have hJlo (π : Policy M) (N : ℕ) : -Ch ≤ JN M π N h x := by
          rw [hJN]
          have h1 : 0 ≤ a π N := Finset.sum_nonneg (fun t _ => he0 π t)
          have h2 : -Ch ≤ ∫ ω, h (ω N).1 ∂pathMeasure M π x := by
            refine le_trans ?_ (hIlo π N)
            exact le_ciInf (fun y => neg_le_of_abs_le (hCh y))
          linarith
        have haLo (π : Policy M) (N : ℕ) : h x - (⨆ y, h y) + N * ρ x ≤ a π N := by
          have h1 : JNopt M N h x ≤ JN M π N h x :=
            ciInf_le ⟨-Ch, by rintro _ ⟨π', rfl⟩; exact hJlo π' N⟩ π
          rw [(hcanN N x).2, hJN] at h1
          have := hIup π N
          linarith
        have haUp (N : ℕ) : a πs N ≤ h x - (⨅ y, h y) + N * ρ x := by
          have h1 := (hcanN N x).1
          rw [(hcanN N x).2, hJN] at h1
          have := hIlo πs N
          linarith
        have hG (u : ℕ → ℝ) (n : ℕ) :
            ∑ t ∈ Finset.range n, β ^ t * (u (t + 1) - u t) =
              (1 - β) * ∑ t ∈ Finset.range n, β ^ t * u (t + 1) + β ^ n * u n - u 0 := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
            ring
        have hcomp (u v : ℕ → ℝ) (huv : ∀ m, u m ≤ v m) (n : ℕ) :
            ∑ t ∈ Finset.range n, β ^ t * (u (t + 1) - u t) + u 0 ≤
              ∑ t ∈ Finset.range n, β ^ t * (v (t + 1) - v t) + v 0 := by
          rw [hG u n, hG v n]
          have h1 : ∑ t ∈ Finset.range n, β ^ t * u (t + 1) ≤
              ∑ t ∈ Finset.range n, β ^ t * v (t + 1) :=
            Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (huv _) (pow_nonneg hβ0.le _))
          have h2 : β ^ n * u n ≤ β ^ n * v n := mul_le_mul_of_nonneg_left (huv _) (pow_nonneg hβ0.le _)
          have h3 : 0 ≤ 1 - β := by linarith
          nlinarith
        have hda (π : Policy M) (t : ℕ) : a π (t + 1) - a π t = e π t := by
          simp only [a, Finset.sum_range_succ]; ring
        have ha0 (π : Policy M) : a π 0 = 0 := by simp [a]
        have hsumm (π : Policy M) : Summable (fun t => β ^ t * e π t) := by
          refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hβ0.le _) (he0 π t))
            (fun t => mul_le_mul_of_nonneg_left (heC π t) (pow_nonneg hβ0.le _)) ?_
          exact (summable_geometric_of_lt_one hβ0.le hβ1).mul_right Cc
        have hgeo : HasSum (fun t => β ^ t * ρ x) (ρ x / (1 - β)) := by
          have := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_right (ρ x)
          simpa [div_eq_mul_inv, mul_comm] using this
        have hlin (c0 : ℝ) (t : ℕ) : (c0 + ((t + 1 : ℕ) : ℝ) * ρ x) - (c0 + (t : ℝ) * ρ x) = ρ x := by
          push_cast; ring
        have hLo (π : Policy M) : h x - (⨆ y, h y) + ρ x / (1 - β) ≤ ∑' t, β ^ t * e π t := by
          have hn (n : ℕ) : h x - (⨆ y, h y) + ∑ t ∈ Finset.range n, β ^ t * ρ x ≤
              ∑ t ∈ Finset.range n, β ^ t * e π t := by
            have := hcomp (fun m => h x - (⨆ y, h y) + (m : ℝ) * ρ x) (a π) (haLo π) n
            simp only [hlin, hda, ha0] at this
            simpa [add_comm] using this
          have ht1 := ((hsumm π).hasSum).tendsto_sum_nat
          have ht2 := (hgeo.tendsto_sum_nat).const_add (h x - (⨆ y, h y))
          exact le_of_tendsto_of_tendsto' ht2 ht1 hn
        have hUp : ∑' t, β ^ t * e πs t ≤ h x - (⨅ y, h y) + ρ x / (1 - β) := by
          have hn (n : ℕ) : ∑ t ∈ Finset.range n, β ^ t * e πs t ≤
              h x - (⨅ y, h y) + ∑ t ∈ Finset.range n, β ^ t * ρ x := by
            have := hcomp (a πs) (fun m => h x - (⨅ y, h y) + (m : ℝ) * ρ x) haUp n
            simp only [hlin, hda, ha0] at this
            simpa [add_comm] using this
          have ht1 := ((hsumm πs).hasSum).tendsto_sum_nat
          have ht2 := (hgeo.tendsto_sum_nat).const_add (h x - (⨅ y, h y))
          exact le_of_tendsto_of_tendsto' ht1 ht2 hn
        have hdisc (π : Policy M) : discCost M π β x = ENNReal.ofReal (∑' t, β ^ t * e π t) := by
          unfold discCost
          rw [lintegral_tsum (f := fun t (ω : ℕ → S × A) => ENNReal.ofReal (β ^ t * M.c (ω t)))
            (fun t => Measurable.aemeasurable (by have := M.c_meas; fun_prop))]
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun t => mul_nonneg (pow_nonneg hβ0.le _) (he0 π t)) (hsumm π)]
          congr 1
          funext t
          rw [← ofReal_integral_eq_lintegral_ofReal ((hcint π t).const_mul _)]
          · rw [integral_const_mul]
          · filter_upwards [hcae π t] with ω hω
            exact mul_nonneg (pow_nonneg hβ0.le _) hω.1
        have hsum0 (π : Policy M) : 0 ≤ ∑' t, β ^ t * e π t :=
          tsum_nonneg (fun t => mul_nonneg (pow_nonneg hβ0.le _) (he0 π t))
        constructor
        · rcases le_or_gt (h x - (⨆ y, h y) + ρ x / (1 - β)) 0 with hr | hr
          · exact le_trans (EReal.coe_le_coe_iff.mpr hr) (EReal.coe_ennreal_nonneg _)
          · have hle : ENNReal.ofReal (h x - (⨆ y, h y) + ρ x / (1 - β)) ≤ discValue M β x := by
              unfold discValue
              refine le_iInf (fun π => ?_)
              rw [hdisc]
              exact ENNReal.ofReal_le_ofReal (hLo π)
            have hc := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
            rw [EReal.coe_ennreal_ofReal, max_eq_left hr.le] at hc
            exact hc
        · have hle : discValue M β x ≤ ENNReal.ofReal (h x - (⨅ y, h y) + ρ x / (1 - β)) := by
            refine le_trans (iInf_le _ πs) ?_
            rw [hdisc]
            exact ENNReal.ofReal_le_ofReal hUp
          have hc := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
          rw [EReal.coe_ennreal_ofReal, max_eq_left (le_trans (hsum0 πs) hUp)] at hc
          exact hc
