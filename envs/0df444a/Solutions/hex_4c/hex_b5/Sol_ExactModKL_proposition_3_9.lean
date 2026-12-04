-- Prove2me | solution 1 for ExactModKL.proposition_3_9
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T23:07:47.596918+00:00
-- url     : https://prove2.me/submissions/842bbf83-64d9-4dbc-ab1a-a76ca2409fe0

import Mathlib
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff
import Definitions.hex_e4.hex_d9.Def_NonconvexSplitting_Shared_StandingAssumptions
import Definitions.hex_e3.hex_e7.Def_ExactModKL_Ieta
import Definitions.hex_e8.hex_53.Def_ExactModKL_leftDeriv
import Definitions.hex_0f.hex_ae.Def_ExactModKL_PhiClass
import Definitions.hex_3c.hex_b3.Def_ExactModKL_KLIneq
import Definitions.hex_c3.hex_f5.Def_ExactModKL_dist0
import Definitions.hex_dd.hex_38.Def_ExactModKL_hfun
import Definitions.hex_7f.hex_7d.Def_ExactModKL_exactModulus
import Theorems.hex_90.hex_f0.Thm_ExactModKL_lemma_3_1_ii
import Theorems.hex_3b.hex_2b.Thm_ExactModKL_proposition_3_9_h_le_leftDeriv
import Theorems.hex_94.hex_e6.Thm_ExactModKL_lemma_3_1_i
import Theorems.hex_a6.hex_6d.Thm_ExactModKL_proposition_3_9_h_antitone
import Theorems.hex_70.hex_e4.Thm_ExactModKL_lemma_3_8
import Theorems.hex_3a.hex_52.Thm_ExactModKL_proposition_3_9_leftDeriv_ge

open scoped ENNReal
open MeasureTheory Filter Topology
open ExactModKL NonconvexSplitting.Shared

private lemma aestronglyMeasurable_of_antitoneOn_Ioc_39 {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hanti : AntitoneOn g (Set.Ioc 0 t)) :
    AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 t)) := by
  let u : ℕ → ℝ := fun n => t / ((n : ℝ) + 2)
  have hu_pos : ∀ n, 0 < u n := fun n => div_pos ht (by positivity)
  have hu_lt : ∀ n, u n < t := fun n => by
    dsimp [u]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith
  have hIoc_eq : Set.Ioc 0 t = ⋃ n : ℕ, Set.Ioc (u n) t := by
    ext s
    simp only [Set.mem_Ioc, Set.mem_iUnion]
    constructor
    · rintro ⟨hs0, hst⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (t / s)
      refine ⟨N, ?_, hst⟩
      dsimp [u]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      have h1 : t < (N : ℝ) * s := by rwa [div_lt_iff₀ hs0] at hN
      nlinarith
    · rintro ⟨n, h1, h2⟩
      exact ⟨(hu_pos n).trans h1, h2⟩
  rw [hIoc_eq, aestronglyMeasurable_iUnion_iff]
  intro n
  have hsub : Set.uIcc (u n) t ⊆ Set.Ioc 0 t := by
    rw [Set.uIcc_of_le (hu_lt n).le]
    intro s hs
    exact ⟨(hu_pos n).trans_le hs.1, hs.2⟩
  have hi : IntervalIntegrable g volume (u n) t := (hanti.mono hsub).intervalIntegrable
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hu_lt n).le).mp hi).aestronglyMeasurable

private lemma mem_interior_Ieta_39 {η : ℝ≥0∞} {s : ℝ} (hs : 0 < s) (hsη : ENNReal.ofReal s < η) :
    s ∈ interior (Ieta η) := by
  have hopen : IsOpen {x : ℝ | 0 < x ∧ ENNReal.ofReal x < η} :=
    isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hsub : {x : ℝ | 0 < x ∧ ENNReal.ofReal x < η} ⊆ Ieta η :=
    fun x hx => ⟨hx.1.le, hx.2⟩
  exact interior_maximal hsub hopen ⟨hs, hsη⟩

private lemma hasDerivWithinAt_leftDeriv_of_concave {η : ℝ≥0∞} {g : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ieta η) g) {s : ℝ} (hs : 0 < s) (hsη : ENNReal.ofReal s < η) :
    HasDerivWithinAt g (leftDeriv g s) (Set.Iio s) s := by
  have hs_int : s ∈ interior (Ieta η) := mem_interior_Ieta_39 hs hsη
  have hd_neg : HasDerivWithinAt (-g) (derivWithin (-g) (Set.Iio s) s) (Set.Iio s) s :=
    hconc.neg.hasDerivWithinAt_leftDeriv_of_mem_interior hs_int
  have hd : HasDerivWithinAt g (-derivWithin (-g) (Set.Iio s) s) (Set.Iio s) s := by
    simpa using hd_neg.neg
  have hEq : leftDeriv g s = -derivWithin (-g) (Set.Iio s) s :=
    hd.derivWithin (uniqueDiffWithinAt_Iio s)
  rwa [← hEq] at hd

private lemma exactModulus_le_any {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (hf : IsProperFn f)
    (hlsc : LowerSemicontinuous f) (xbar : EuclideanSpace ℝ (Fin n))
    (hxbar : (LimitingSubdiff f xbar).Nonempty) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU : U ∈ 𝓝 xbar) (η : ℝ≥0∞) (hη : 0 < η)
    (ψ : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ieta η) ψ) (hψ : PhiClass η ψ)
    (hKL : KLIneq f xbar U η ψ) :
    ∀ t ∈ Ieta η, exactModulus f xbar U η t ≤ ψ t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · simp [exactModulus, hψ.2.1]
  · have hh_le := ExactModKL.proposition_3_9_h_le_leftDeriv f hf hlsc xbar hxbar U hU η hη ψ hconc hψ hKL
    have h31i := ExactModKL.lemma_3_1_i η hη ψ hconc hψ t htpos ht.2
    have h31ii := ExactModKL.lemma_3_1_ii η hη ψ hconc hψ
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] leftDeriv ψ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (h31ii.2 s hs.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) ht.2)).le
    have hlint_le : ∫⁻ s in Set.Ioc 0 t, hfun f xbar U η s ≤ ENNReal.ofReal (ψ t) := by
      calc ∫⁻ s in Set.Ioc 0 t, hfun f xbar U η s
          ≤ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (leftDeriv ψ s) := by
            refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
            exact hh_le s hs.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) ht.2)
        _ = ENNReal.ofReal (∫ s in Set.Ioc 0 t, leftDeriv ψ s) :=
            (ofReal_integral_eq_lintegral_ofReal h31i.1 hnn).symm
        _ = ENNReal.ofReal (ψ t) := by rw [h31i.2.1]
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    rwa [ENNReal.toReal_ofReal (hψ.1 t ht)] at htoReal

theorem solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (hf : IsProperFn f)
    (hlsc : LowerSemicontinuous f) (xbar : EuclideanSpace ℝ (Fin n))
    (hxbar : (LimitingSubdiff f xbar).Nonempty) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU : U ∈ 𝓝 xbar) (η : ℝ≥0∞) (hη : 0 < η)
    (ϕ : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ieta η) ϕ) (hϕ : PhiClass η ϕ)
    (hKL : KLIneq f xbar U η ϕ) :
    (∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → hfun f xbar U η s < ⊤) ∧
      (∀ t ∈ Ieta η, ∫⁻ s in Set.Ioc 0 t, hfun f xbar U η s < ⊤) ∧
      ConcaveOn ℝ (Ieta η) (exactModulus f xbar U η) ∧
      (exactModulus f xbar U η 0 = 0 ∧
        ContinuousWithinAt (exactModulus f xbar U η) (Set.Ici 0) 0 ∧
        MonotoneOn (exactModulus f xbar U η) (Ieta η)) ∧
      (∀ t ∈ Ieta η, exactModulus f xbar U η t ≤ ϕ t) ∧
      KLIneq f xbar U η (exactModulus f xbar U η) ∧
      (∀ t ∈ Ieta η, IsGLB {r : ℝ | ∃ ψ : ℝ → ℝ, ConcaveOn ℝ (Ieta η) ψ ∧ PhiClass η ψ ∧
          KLIneq f xbar U η ψ ∧ r = ψ t} (exactModulus f xbar U η t)) ∧
      (PhiClass η (exactModulus f xbar U η) ↔
        ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η →
          ∃ x ∈ U, (LimitingSubdiff f x).Nonempty ∧ (s : EReal) ≤ f x - f xbar ∧
            f x - f xbar < (η : EReal)) := by
  have hh_le := ExactModKL.proposition_3_9_h_le_leftDeriv f hf hlsc xbar hxbar U hU η hη ϕ hconc hϕ hKL
  have hM4 := ExactModKL.proposition_3_9_h_antitone f hf hlsc xbar hxbar U hU η hη
  have hh_anti := hM4.1
  have hM1 := ExactModKL.lemma_3_1_ii η hη ϕ hconc hϕ
  -- Conjunct 1: h < ⊤ on (0, η)
  have h1 : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → hfun f xbar U η s < ⊤ := fun s hs hsη =>
    lt_of_le_of_lt (hh_le s hs hsη) ENNReal.ofReal_lt_top
  -- Conjunct 2: ∫⁻ s in Ioc 0 t, h s < ⊤ on Ieta η
  have h2 : ∀ t ∈ Ieta η, ∫⁻ s in Set.Ioc 0 t, hfun f xbar U η s < ⊤ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp
    · have h31i := ExactModKL.lemma_3_1_i η hη ϕ hconc hϕ t htpos ht.2
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] leftDeriv ϕ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hM1.2 s hs.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) ht.2)).le
      calc ∫⁻ s in Set.Ioc 0 t, hfun f xbar U η s
          ≤ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (leftDeriv ϕ s) := by
            refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
            exact hh_le s hs.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) ht.2)
        _ = ENNReal.ofReal (∫ s in Set.Ioc 0 t, leftDeriv ϕ s) :=
            (ofReal_integral_eq_lintegral_ofReal h31i.1 hnn).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
  -- Set up real-valued hR and apply Lemma 3.8
  let hR : ℝ → ℝ := fun s => (hfun f xbar U η s).toReal
  have hhR_nn : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → 0 ≤ hR s := fun _ _ _ =>
    ENNReal.toReal_nonneg
  have hhR_anti : AntitoneOn hR {s | 0 < s ∧ ENNReal.ofReal s < η} := by
    intro a ha b hb hab
    exact ENNReal.toReal_mono (h1 a ha.1 ha.2).ne (hh_anti ha hb hab)
  have hhR_int : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → IntegrableOn hR (Set.Ioc 0 t) := by
    intro t ht htη
    have hint_phi : IntegrableOn (leftDeriv ϕ) (Set.Ioc 0 t) :=
      (ExactModKL.lemma_3_1_i η hη ϕ hconc hϕ t ht htη).1
    have hsub : Set.Ioc 0 t ⊆ {s | 0 < s ∧ ENNReal.ofReal s < η} := fun s hs =>
      ⟨hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) htη⟩
    have haesm : AEStronglyMeasurable hR (volume.restrict (Set.Ioc 0 t)) :=
      aestronglyMeasurable_of_antitoneOn_Ioc_39 ht (hhR_anti.mono hsub)
    refine hint_phi.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_mem := hsub hs
    rw [Real.norm_of_nonneg (hhR_nn s hs_mem.1 hs_mem.2)]
    have hld_pos : 0 ≤ leftDeriv ϕ s := (hM1.2 s hs_mem.1 hs_mem.2).le
    have hle_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh_le s hs_mem.1 hs_mem.2)
    rwa [ENNReal.toReal_ofReal hld_pos] at hle_toReal
  have h38 := ExactModKL.lemma_3_8 η hη hR hhR_nn hhR_anti hhR_int
  let Φ : ℝ → ℝ := fun t => ∫ s in Set.Ioc 0 t, hR s
  have hEq_mod : ∀ r : ℝ, ENNReal.ofReal r < η → exactModulus f xbar U η r = Φ r := by
    intro r hrη
    rcases le_or_gt r 0 with hr0 | hrpos
    · have hemp : Set.Ioc 0 r = ∅ := Set.Ioc_eq_empty_of_le hr0
      simp [exactModulus, Φ, hemp]
    · have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 r)] hR := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact ENNReal.toReal_nonneg
      have hlint : ∫⁻ s in Set.Ioc 0 r, hfun f xbar U η s =
          ∫⁻ s in Set.Ioc 0 r, ENNReal.ofReal (hR s) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hsη : ENNReal.ofReal s < η := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hrη
        exact (ENNReal.ofReal_toReal (h1 s hs.1 hsη).ne).symm
      rw [exactModulus, hlint, ← ofReal_integral_eq_lintegral_ofReal (hhR_int r hrpos hrη) hnn]
      exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)
  -- Conjunct 3: ConcaveOn ℝ (Ieta η) (exactModulus ...)
  have h3 : ConcaveOn ℝ (Ieta η) (exactModulus f xbar U η) := by
    refine ⟨h38.1.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy := h38.1.1 hx hy ha hb hab
    rw [hEq_mod x hx.2, hEq_mod y hy.2, hEq_mod _ hxy.2]
    exact h38.1.2 hx hy ha hb hab
  -- Conjunct 4: exactModulus 0 = 0, ContinuousWithinAt at 0, MonotoneOn
  have h4_0 : exactModulus f xbar U η 0 = 0 := by simp [exactModulus]
  have h4_cont : ContinuousWithinAt (exactModulus f xbar U η) (Set.Ici 0) 0 := by
    have hIeta_mem : Ieta η ∈ 𝓝[≥] (0 : ℝ) := by
      have hopen : IsOpen {x : ℝ | ENNReal.ofReal x < η} :=
        isOpen_lt ENNReal.continuous_ofReal continuous_const
      have h0 : (0 : ℝ) ∈ {x : ℝ | ENNReal.ofReal x < η} := by simpa using hη
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h0), self_mem_nhdsWithin] with x hx1 hx2
      exact ⟨hx2, hx1⟩
    refine h38.2.2.1.congr_of_eventuallyEq ?_ (by simp [exactModulus])
    filter_upwards [hIeta_mem] with r hr
    exact hEq_mod r hr.2
  have h4_mono : MonotoneOn (exactModulus f xbar U η) (Ieta η) := by
    intro x hx y hy hxy
    rw [hEq_mod x hx.2, hEq_mod y hy.2]
    exact h38.2.1 hx hy hxy
  -- Conjunct 5: exactModulus ≤ ϕ on Ieta η
  have h5 : ∀ t ∈ Ieta η, exactModulus f xbar U η t ≤ ϕ t :=
    exactModulus_le_any f hf hlsc xbar hxbar U hU η hη ϕ hconc hϕ hKL
  -- Conjunct 6: KLIneq f xbar U η (exactModulus ...)
  have h6 : KLIneq f xbar U η (exactModulus f xbar U η) := by
    have hM6 := ExactModKL.proposition_3_9_leftDeriv_ge f hf hlsc xbar hxbar U hU η hη ϕ hconc hϕ hKL
    intro x hxU hpos hlt v hv
    have hpair := hM6 x hxU hpos hlt
    have hdist_inv_le : (dist0 f x)⁻¹ ≤
        ENNReal.ofReal (leftDeriv (exactModulus f xbar U η) (f x - f xbar).toReal) :=
      hpair.2.trans hpair.1
    have hKLv : 1 ≤ leftDeriv ϕ (f x - f xbar).toReal * ‖v‖ := hKL x hxU hpos hlt v hv
    have hv_pos : 0 < ‖v‖ := by
      by_contra hle
      have h0 : ‖v‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg v)
      rw [h0, mul_zero] at hKLv
      linarith
    have hdist_le : dist0 f x ≤ ENNReal.ofReal ‖v‖ := by
      have h := Metric.infEDist_le_edist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n))) hv
      simpa [dist0, edist_dist, dist_zero_left] using h
    have hinv_le : (ENNReal.ofReal ‖v‖)⁻¹ ≤
        ENNReal.ofReal (leftDeriv (exactModulus f xbar U η) (f x - f xbar).toReal) :=
      (ENNReal.inv_le_inv.mpr hdist_le).trans hdist_inv_le
    have hld_pos : 0 < leftDeriv (exactModulus f xbar U η) (f x - f xbar).toReal := by
      by_contra hle
      have hzero : ENNReal.ofReal (leftDeriv (exactModulus f xbar U η) (f x - f xbar).toReal) = 0 :=
        ENNReal.ofReal_of_nonpos (le_of_not_gt hle)
      rw [hzero] at hinv_le
      have hinv_pos : 0 < (ENNReal.ofReal ‖v‖)⁻¹ :=
        ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
      exact not_lt_of_ge hinv_le hinv_pos
    have hmul : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal (leftDeriv (exactModulus f xbar U η) (f x - f xbar).toReal * ‖v‖) := by
      rw [ENNReal.ofReal_mul hld_pos.le]
      have hne0 : ENNReal.ofReal ‖v‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hv_pos).ne'
      calc (1 : ℝ≥0∞) = (ENNReal.ofReal ‖v‖)⁻¹ * ENNReal.ofReal ‖v‖ :=
            (ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top).symm
        _ ≤ ENNReal.ofReal (leftDeriv (exactModulus f xbar U η) (f x - f xbar).toReal) *
              ENNReal.ofReal ‖v‖ := by gcongr
    have h1_eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
    rw [h1_eq] at hmul
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hld_pos.le hv_pos.le)).mp hmul
  -- Conjunct 7: IsGLB
  have h7 : ∀ t ∈ Ieta η, IsGLB {r : ℝ | ∃ ψ : ℝ → ℝ, ConcaveOn ℝ (Ieta η) ψ ∧ PhiClass η ψ ∧
      KLIneq f xbar U η ψ ∧ r = ψ t} (exactModulus f xbar U η t) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rintro r ⟨ψ, hψ_conc, hψ_phi, hψ_KL, rfl⟩
      exact exactModulus_le_any f hf hlsc xbar hxbar U hU η hη ψ hψ_conc hψ_phi hψ_KL t ht
    · intro b hb
      -- For every ε > 0, ψ_ε = exactModulus + ε • ϕ is admissible
      have h_eps : ∀ ε : ℝ, 0 < ε → b ≤ exactModulus f xbar U η t + ε * ϕ t := by
        intro ε hε
        let ψ : ℝ → ℝ := fun s => exactModulus f xbar U η s + ε * ϕ s
        have hψ_conc : ConcaveOn ℝ (Ieta η) ψ :=
          h3.add (hconc.smul hε.le)
        have hψ_phi : PhiClass η ψ := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro s hs
            exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg hε.le (hϕ.1 s hs))
          · simp [ψ, h4_0, hϕ.2.1]
          · exact h4_cont.add (hϕ.2.2.1.const_mul ε)
          · intro x hx y hy hxy
            have h1' := h4_mono hx hy hxy.le
            have h2' := mul_lt_mul_of_pos_left (hϕ.2.2.2 hx hy hxy) hε
            dsimp [ψ]
            linarith
        have hψ_KL : KLIneq f xbar U η ψ := by
          intro x hxU hpos hlt v hv
          set d := f x - f xbar
          set s := d.toReal
          have hd_ne_bot : d ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hpos)
          have hd_ne_top : d ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
          have hds : (s : EReal) = d := EReal.coe_toReal hd_ne_top hd_ne_bot
          have hs_pos : 0 < s := by
            have : (0 : EReal) < (s : EReal) := hds.symm ▸ hpos
            exact_mod_cast this
          have hsη : ENNReal.ofReal s < η := by
            have h1' : ((ENNReal.ofReal s : ℝ≥0∞) : EReal) = (s : EReal) := by
              rw [EReal.coe_ennreal_ofReal, max_eq_left hs_pos.le]
            have h2' : ((ENNReal.ofReal s : ℝ≥0∞) : EReal) < (η : EReal) := by rwa [h1', hds]
            exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp h2'
          have hd_mod := hasDerivWithinAt_leftDeriv_of_concave h3 hs_pos hsη
          have hd_phi := hasDerivWithinAt_leftDeriv_of_concave hconc hs_pos hsη
          have hd_psi : HasDerivWithinAt ψ
              (leftDeriv (exactModulus f xbar U η) s + ε * leftDeriv ϕ s) (Set.Iio s) s :=
            hd_mod.add (hd_phi.const_mul ε)
          have hld_psi : leftDeriv ψ s =
              leftDeriv (exactModulus f xbar U η) s + ε * leftDeriv ϕ s :=
            hd_psi.derivWithin (uniqueDiffWithinAt_Iio s)
          have hld_ge : leftDeriv (exactModulus f xbar U η) s ≤ leftDeriv ψ s := by
            rw [hld_psi]
            linarith [mul_pos hε (hM1.2 s hs_pos hsη)]
          exact (h6 x hxU hpos hlt v hv).trans (mul_le_mul_of_nonneg_right hld_ge (norm_nonneg v))
        exact hb ⟨ψ, hψ_conc, hψ_phi, hψ_KL, rfl⟩
      by_contra hlt_b
      have hgt : 0 < b - exactModulus f xbar U η t := sub_pos.mpr (lt_of_not_ge hlt_b)
      have hϕt_nn : 0 ≤ ϕ t := hϕ.1 t ht
      set ε := (b - exactModulus f xbar U η t) / (2 * (ϕ t + 1))
      have hε_pos : 0 < ε := div_pos hgt (by linarith)
      have hle := h_eps ε hε_pos
      have hmul_lt : ε * ϕ t < b - exactModulus f xbar U η t := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 * (ϕ t + 1))]
        nlinarith
      linarith
  -- Conjunct 8: PhiClass iff every level is reached
  have h8 : PhiClass η (exactModulus f xbar U η) ↔
      ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η →
        ∃ x ∈ U, (LimitingSubdiff f x).Nonempty ∧ (s : EReal) ≤ f x - f xbar ∧
          f x - f xbar < (η : EReal) := by
    constructor
    · intro hmod_phi s hs hsη
      by_contra hno
      push Not at hno
      -- Pick t ∈ (s, η)
      obtain ⟨t, hst, htη⟩ : ∃ t : ℝ, s < t ∧ ENNReal.ofReal t < η := by
        by_cases htop : η = ⊤
        · exact ⟨s + 1, by linarith, by simp [htop]⟩
        · have hs_lt : s < η.toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal hs.le htop).mp hsη
          refine ⟨(s + η.toReal) / 2, by linarith, ?_⟩
          exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).mpr (by linarith)
      have hh_zero : ∀ r ∈ Set.Ioc s t, hfun f xbar U η r = 0 := by
        intro r hr
        have hr_ge : (s : EReal) ≤ (r : EReal) := by exact_mod_cast hr.1.le
        refine le_antisymm ?_ bot_le
        refine iSup₂_le fun x hx => ?_
        rcases hx with ⟨hxU, hxpos, hxlt, hxr⟩
        have hxs : (s : EReal) ≤ f x - f xbar := hr_ge.trans hxr
        have hemp : LimitingSubdiff f x = ∅ := by
          by_contra hne
          have hne' : (LimitingSubdiff f x).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
          have := hno x hxU hne' hxs
          exact not_lt_of_ge this hxlt
        simp [dist0, hemp]
      have hunion : Set.Ioc 0 t = Set.Ioc 0 s ∪ Set.Ioc s t :=
        (Set.Ioc_union_Ioc_eq_Ioc hs.le hst.le).symm
      have hdisj : Disjoint (Set.Ioc 0 s) (Set.Ioc s t) := Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hlint_eq : ∫⁻ r in Set.Ioc 0 t, hfun f xbar U η r =
          ∫⁻ r in Set.Ioc 0 s, hfun f xbar U η r := by
        rw [hunion, lintegral_union measurableSet_Ioc hdisj]
        have h0 : ∫⁻ r in Set.Ioc s t, hfun f xbar U η r = 0 := by
          rw [setLIntegral_congr_fun measurableSet_Ioc hh_zero]
          simp
        rw [h0, add_zero]
      have hmod_eq : exactModulus f xbar U η t = exactModulus f xbar U η s := by
        simp only [exactModulus, hlint_eq]
      have hlt_strict := hmod_phi.2.2.2 ⟨hs.le, hsη⟩ ⟨(hs.trans hst).le, htη⟩ hst
      linarith
    · intro hreach
      have hhR_pos : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → 0 < hR s := by
        intro s hs hsη
        have hpos_enn : 0 < hfun f xbar U η s := hM4.2 s hs hsη (hreach s hs hsη)
        exact ENNReal.toReal_pos hpos_enn.ne' (h1 s hs hsη).ne
      have hstrict_Φ : StrictMonoOn Φ (Ieta η) := h38.2.2.2.2.1 hhR_pos
      refine ⟨fun _ _ => ENNReal.toReal_nonneg, h4_0, h4_cont, ?_⟩
      intro x hx y hy hxy
      rw [hEq_mod x hx.2, hEq_mod y hy.2]
      exact hstrict_Φ hx hy hxy
  exact ⟨h1, h2, h3, ⟨h4_0, h4_cont, h4_mono⟩, h5, h6, h7, h8⟩
