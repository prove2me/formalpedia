-- Prove2me | solution 1 for SelDisclosure.outcome_continuous_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:00:35.973465+00:00
-- url     : https://prove2.me/submissions/6012ed5e-ddd1-4196-a0e6-2aa080998593

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor
import Theorems.hex_32.hex_b0.Thm_SelDisclosure_theorem_4_v2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace CNT
open SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

lemma coord_iff (μ μ' a b : ℝ) (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ' * a ≤ μ * b ↔
      ENNReal.ofReal μ' * (ENNReal.ofReal a / ENNReal.ofReal b) ≤ ENNReal.ofReal μ := by
  rcases hb.eq_or_lt with rfl | hb
  · rcases ha.eq_or_lt with rfl | ha
    · simp
    · rw [ENNReal.ofReal_zero, ENNReal.div_zero (by simpa using ha)]
      rcases hμ'.eq_or_lt with rfl | hμ'
      · simp
      · rw [ENNReal.mul_top (by simpa using hμ')]
        simp only [mul_zero, top_le_iff, ENNReal.ofReal_ne_top, iff_false, not_le]
        positivity
  · rw [← ENNReal.ofReal_div_of_pos hb, ← ENNReal.ofReal_mul hμ',
      ENNReal.ofReal_le_ofReal_iff hμ, ← mul_div_assoc, div_le_iff₀ hb]

lemma canSend_iff (G : Game J D) (j k : Fin J) (μ μ' : ℝ) (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') :
    CanSend (dataset G (μ, j)) (dataset G (μ', k)) ↔
      ENNReal.ofReal μ' * distFactor G.f j k ≤ ENNReal.ofReal μ := by
  unfold CanSend dataset distFactor
  rw [ENNReal.mul_iSup, iSup_le_iff]
  constructor
  · rintro ⟨-, h⟩ d
    exact (coord_iff μ μ' _ _ hμ hμ' (G.f_nonneg k d) (G.f_nonneg j d)).mp (h d)
  · intro h
    refine ⟨fun d => mul_nonneg hμ' (G.f_nonneg k d), fun d => ?_⟩
    exact (coord_iff μ μ' _ _ hμ hμ' (G.f_nonneg k d) (G.f_nonneg j d)).mpr (h d)

lemma topPay {G : Game J D} {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ}
    (h : IsImitationEq_v2 G σ β) (v : ℝ) (t : ℝ × Fin J)
    (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    t ∈ upperSet G (frontier_v2 G β v) ↔ v ≤ outcomeAt G β (dataset G t) := by
  have := h.1.1
  have best (s : ℝ × Fin J) (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
      IsGreatest (postMean G β '' {m | CanSend (dataset G s) m})
        (outcomeAt G β (dataset G s)) := by
    obtain ⟨m,hm,hmax⟩ := (show ∀ᵐ m ∂σ s, CanSend (dataset G s) m ∧
      ∀ m', CanSend (dataset G s) m' → postMean G β m' ≤ postMean G β m
        from h.1.2.2.2 s hs).exists
    have ha : IsGreatest (postMean G β '' {m | CanSend (dataset G s) m}) (postMean G β m) := by
      refine ⟨⟨m, hm, rfl⟩, ?_⟩
      rintro _ ⟨m',hm',rfl⟩
      exact hmax _ hm'
    unfold outcomeAt
    rw [ha.csSup_eq]
    exact ha
  constructor
  · rintro ⟨_, _, ⟨k, x, hx, hv, rfl⟩, _, hle⟩
    obtain ⟨m, hm, he⟩ := (best (x,k) hx).1
    apply hv.trans
    exact (best _ ht).2 ⟨m, ⟨hm.1,hm.2.trans hle⟩,he⟩
  · intro hv
    exact ⟨ht, _, ⟨t.2,t.1,ht,hv,rfl⟩, fun d => mul_nonneg ht.1 (G.f_nonneg _ d), le_rfl⟩

lemma upper_mono (G : Game J D) (M : Set (D → ℝ)) {μ μ₀ : ℝ} {j : Fin J}
    (h : (μ, j) ∈ upperSet G M) (hle : μ ≤ μ₀) (h1 : μ₀ ≤ 1) : (μ₀, j) ∈ upperSet G M := by
  obtain ⟨hμ, m, hm, h0, hma⟩ := h
  exact ⟨⟨hμ.1.trans hle, h1⟩, m, hm, h0,
    fun d => (hma d).trans (mul_le_mul_of_nonneg_right hle (G.f_nonneg _ _))⟩

lemma typeLaw_pos (G : Game J D) (hreg : Regular G) (j : Fin J) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    0 < typeLaw G {t | t.2 = j ∧ t.1 ∈ Set.Ioo a b} := by
  have hS : MeasurableSet {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Ioo a b} :=
    (measurable_snd (measurableSet_singleton j)).inter (measurable_fst measurableSet_Ioo)
  unfold typeLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => (ENNReal.ofReal (G.prior k) •
    (volume.withDensity fun μ => ENNReal.ofReal (G.g k μ)).map (fun μ : ℝ => (μ, k)))
      {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Ioo a b}) (fun _ _ => zero_le) (Finset.mem_univ j))
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply (by fun_prop) hS]
  have hpre : (fun μ : ℝ => (μ, j)) ⁻¹' {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Ioo a b} =
      Set.Ioo a b := by ext x; simp
  rw [hpre, withDensity_apply _ measurableSet_Ioo]
  apply ENNReal.mul_pos (by simpa using hreg.1 j)
  intro h0
  have hf : AEMeasurable (fun μ => ENNReal.ofReal (G.g j μ)) (volume.restrict (Set.Ioo a b)) :=
    (G.g_integrable j).aemeasurable.ennreal_ofReal.restrict
  rw [lintegral_eq_zero_iff' hf, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo,
    ae_iff] at h0
  have : volume (Set.Ioo a b) = 0 := by
    apply measure_mono_null _ h0
    intro x hx
    simp only [Set.mem_setOf_eq, Pi.zero_apply, Classical.not_imp]
    refine ⟨hx, ?_⟩
    have := hreg.2.2 j x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
    simpa using this
  rw [Real.volume_Ioo] at this
  simp at this
  linarith



/-! ### Type-law computations -/

lemma typeLaw_apply (G : Game J D) (P : Set (ℝ × Fin J)) :
    typeLaw G P = ∑ k, ENNReal.ofReal (G.prior k) *
      ∫⁻ x in (fun y : ℝ => (y, k)) ⁻¹' P, ENNReal.ofReal (G.g k x) := by
  unfold typeLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, (measurableEmbedding_prod_mk_right k).map_apply,
    withDensity_apply']

lemma typeLaw_slice (G : Game J D) (P : Set (ℝ × Fin J)) (l : Fin J) :
    typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l) *
      ∫⁻ x in (fun y : ℝ => (y, l)) ⁻¹' P, ENNReal.ofReal (G.g l x) := by
  rw [typeLaw_apply, Finset.sum_eq_single l]
  · congr 2
    ext x; simp
  · intro k _ hk
    have : (fun y : ℝ => (y, k)) ⁻¹' (P ∩ {t | t.2 = l}) = ∅ := by
      ext x; simp [hk]
    rw [this]; simp
  · simp

lemma typeLaw_sum (G : Game J D) (P : Set (ℝ × Fin J)) :
    typeLaw G P = ∑ l, typeLaw G (P ∩ {t | t.2 = l}) := by
  rw [typeLaw_apply]
  exact Finset.sum_congr rfl fun l _ => (typeLaw_slice G P l).symm

lemma lint_interval (G : Game J D) (l : Fin J) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) (s : Set ℝ)
    (h1 : Set.Ioo x₁ x₂ ∩ Set.Icc 0 1 ⊆ s) (h2 : s ⊆ Set.Icc x₁ x₂) :
    ∫⁻ x in s, ENNReal.ofReal (G.g l x) = ENNReal.ofReal (∫ x in x₁..x₂, G.g l x) := by
  have hind : (fun x => ENNReal.ofReal (G.g l x)) =
      (Set.Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (G.g l x)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · simp [hx]
    · simp [hx, G.g_support l x hx]
  have key : ∫⁻ x in Set.Ioo x₁ x₂, ENNReal.ofReal (G.g l x) =
      ENNReal.ofReal (∫ x in x₁..x₂, G.g l x) := by
    rw [intervalIntegral.integral_of_le h, ofReal_integral_eq_lintegral_ofReal
      (G.g_integrable l).integrableOn (Filter.Eventually.of_forall fun x => G.g_nonneg l x),
      setLIntegral_congr Ioo_ae_eq_Ioc]
  apply le_antisymm
  · calc ∫⁻ x in s, ENNReal.ofReal (G.g l x) ≤ ∫⁻ x in Set.Icc x₁ x₂, ENNReal.ofReal (G.g l x) :=
          lintegral_mono_set h2
      _ = _ := by rw [← setLIntegral_congr Ioo_ae_eq_Icc, key]
  · calc ENNReal.ofReal (∫ x in x₁..x₂, G.g l x)
          = ∫⁻ x in Set.Ioo x₁ x₂ ∩ Set.Icc 0 1, ENNReal.ofReal (G.g l x) := by
            rw [← key, hind, setLIntegral_indicator measurableSet_Icc, Set.inter_comm]
            rw [← hind]
      _ ≤ _ := lintegral_mono_set h1

/-- Mass of a slice squeezed between an open and a closed interval. -/
lemma slice_mass (G : Game J D) (P : Set (ℝ × Fin J)) (l : Fin J) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂)
    (hin : ∀ μ ∈ Set.Icc (0:ℝ) 1, x₁ < μ → μ < x₂ → (μ, l) ∈ P)
    (hout : ∀ μ, (μ, l) ∈ P → x₁ ≤ μ ∧ μ ≤ x₂) :
    typeLaw G (P ∩ {t | t.2 = l}) =
      ENNReal.ofReal (G.prior l * ∫ x in x₁..x₂, G.g l x) := by
  rw [typeLaw_slice, lint_interval G l h]
  · rw [ENNReal.ofReal_mul (G.prior_nonneg l)]
  · rintro μ ⟨hμ, hI⟩
    exact hin μ hI hμ.1 hμ.2
  · intro μ hμ
    exact hout μ hμ

/-- A slice contained in a single point has mass zero. -/
lemma slice_point (G : Game J D) (P : Set (ℝ × Fin J)) (l : Fin J) (c : ℝ)
    (hout : ∀ μ, (μ, l) ∈ P → μ = c) :
    typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * 0) := by
  rw [typeLaw_slice, mul_zero, ENNReal.ofReal_zero]
  have : (fun y : ℝ => (y, l)) ⁻¹' P ⊆ {c} := fun μ hμ => hout μ hμ
  have h0 : ∫⁻ x in (fun y : ℝ => (y, l)) ⁻¹' P, ENNReal.ofReal (G.g l x) = 0 := by
    apply le_antisymm _ (zero_le)
    calc _ ≤ ∫⁻ x in ({c} : Set ℝ), ENNReal.ofReal (G.g l x) := lintegral_mono_set this
      _ = 0 := by simp
  rw [h0, mul_zero]

/-- Pool value from slice masses. -/
lemma pool_formula (G : Game J D) (P : Set (ℝ × Fin J)) (I : Fin J → ℝ)
    (hI0 : ∀ l, 0 ≤ I l)
    (hI : ∀ l, typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * I l)) :
    poolValue G P = (∑ l, G.θ l * (G.prior l * I l)) / ∑ l, G.prior l * I l := by
  unfold poolValue
  rw [typeLaw_sum G P]
  simp_rw [hI]
  rw [ENNReal.toReal_sum (fun l _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (G.prior_nonneg _) (hI0 _))]

lemma typeLaw_pos_iff_sum (G : Game J D) (P : Set (ℝ × Fin J)) (I : Fin J → ℝ)
    (hI : ∀ l, typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * I l))
    (hpos : 0 < ∑ l, G.prior l * I l) (hI0 : ∀ l, 0 ≤ I l) : 0 < typeLaw G P := by
  rw [typeLaw_sum G P]
  simp_rw [hI]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (G.prior_nonneg _) (hI0 _))]
  exact ENNReal.ofReal_pos.mpr hpos


/-! ### Distinguishability factors -/

lemma exists_pos (G : Game J D) (k : Fin J) : ∃ d, 0 < G.f k d := by
  by_contra h
  push Not at h
  have : ∑ d, G.f k d ≤ 0 := Finset.sum_nonpos fun d _ => h d
  rw [G.f_sum] at this; linarith

lemma distFactor_ne_zero (G : Game J D) (l k : Fin J) : distFactor G.f l k ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_pos G k
  unfold distFactor
  intro h
  have := le_antisymm ((le_iSup (fun d => ENNReal.ofReal (G.f k d) / ENNReal.ofReal (G.f l d)) d).trans h.le) (zero_le)
  rw [ENNReal.div_eq_zero_iff] at this
  rcases this with h1 | h1
  · simp at h1; linarith
  · exact ENNReal.ofReal_ne_top h1

lemma distFactor_self (G : Game J D) (k : Fin J) : distFactor G.f k k = 1 := by
  obtain ⟨d, hd⟩ := exists_pos G k
  unfold distFactor
  apply le_antisymm (iSup_le fun d => ENNReal.div_self_le_one)
  refine le_trans (le_of_eq ?_) (le_iSup _ d)
  rw [ENNReal.div_self (by simpa using hd) ENNReal.ofReal_ne_top]

lemma one_lt_distFactor (G : Game J D) (hreg : Regular G) {l k : Fin J} (hlk : l ≠ k) :
    1 < distFactor G.f l k := by
  by_contra h1
  rw [not_lt] at h1
  have hc := (canSend_iff G l k 1 1 zero_le_one zero_le_one).mpr (by simpa using h1)
  have hle : ∀ d, G.f k d ≤ G.f l d := fun d => by simpa [dataset] using hc.2 d
  have heq : G.f k = G.f l := by
    have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun d _ => hle d)).mp
      (by rw [G.f_sum, G.f_sum])
    funext d; exact this d (Finset.mem_univ d)
  exact hlk (hreg.2.1 heq).symm

/-! ### Reach thresholds -/

variable (G : Game J D) (β : (D → ℝ) → Fin J → ℝ)

/-- Masses of `f_k` earning at least `v`. -/
def S (k : Fin J) (v : ℝ) : Set ℝ := {μ | μ ∈ Set.Icc (0:ℝ) 1 ∧ v ≤ uhat G β k μ}

/-- The least mass of `f_l` data needed to send a complete `f_k` dataset earning `v`. -/
noncomputable def A (l k : Fin J) (v : ℝ) : ℝ≥0∞ :=
  ⨅ μ ∈ S G β k v, distFactor G.f l k * ENNReal.ofReal μ

/-- Frontier datasets of state `k` scaled by `c k`. -/
def Msc (c : Fin J → ℝ) (v : ℝ) : Set (D → ℝ) :=
  {m | ∃ k, ∃ μ ∈ S G β k v, m = dataset G (c k * μ, k)}

noncomputable def B (c : Fin J → ℝ) (l : Fin J) (v : ℝ) : ℝ≥0∞ :=
  ⨅ k, ENNReal.ofReal (c k) * A G β l k v

lemma frontier_eq_Msc (v : ℝ) : frontier_v2 G β v = Msc G β (fun _ => 1) v := by
  ext m
  simp only [frontier_v2, Msc, S, one_mul]
  constructor
  · rintro ⟨k, μ, hμ, hv, rfl⟩; exact ⟨k, μ, ⟨hμ, hv⟩, rfl⟩
  · rintro ⟨k, μ, ⟨hμ, hv⟩, rfl⟩; exact ⟨k, μ, hμ, hv, rfl⟩

variable {G β}

lemma A_mono {l k : Fin J} {v v' : ℝ} (h : v ≤ v') : A G β l k v ≤ A G β l k v' := by
  unfold A
  exact iInf_mono fun μ => iInf_mono' fun hμ => ⟨⟨hμ.1, h.trans hμ.2⟩, le_rfl⟩

lemma A_le {l k : Fin J} {v μ : ℝ} (hμ : μ ∈ S G β k v) :
    A G β l k v ≤ distFactor G.f l k * ENNReal.ofReal μ := iInf₂_le μ hμ

lemma mem_of_B_lt {c : Fin J → ℝ} (hc : ∀ k, 0 < c k) {l : Fin J} {v μ : ℝ}
    (hμ : μ ∈ Set.Icc (0:ℝ) 1) (h : B G β c l v < ENNReal.ofReal μ) :
    (μ, l) ∈ upperSet G (Msc G β c v) := by
  obtain ⟨k, hk⟩ := iInf_lt_iff.mp h
  unfold A at hk
  have hc0 : ENNReal.ofReal (c k) ≠ 0 := by simpa using hc k
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top] at hk
  obtain ⟨μ', hk⟩ := iInf_lt_iff.mp hk
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top] at hk
  obtain ⟨hS, hk⟩ := iInf_lt_iff.mp hk
  refine ⟨hμ, _, ⟨k, μ', hS, rfl⟩, ?_⟩
  rw [canSend_iff G l k μ _ hμ.1 (mul_nonneg (hc k).le hS.1.1)]
  rw [ENNReal.ofReal_mul (hc k).le]
  refine le_of_lt (lt_of_eq_of_lt ?_ hk)
  ring

lemma B_le_of_mem {c : Fin J → ℝ} (hc : ∀ k, 0 < c k) {l : Fin J} {v μ : ℝ}
    (h : (μ, l) ∈ upperSet G (Msc G β c v)) : B G β c l v ≤ ENNReal.ofReal μ := by
  obtain ⟨hμ, _, ⟨k, μ', hS, rfl⟩, hcs⟩ := h
  rw [canSend_iff G l k μ _ hμ.1 (mul_nonneg (hc k).le hS.1.1),
    ENNReal.ofReal_mul (hc k).le] at hcs
  refine le_trans (iInf_le _ k) (le_trans (mul_le_mul_right (A_le hS) _) (le_of_eq_of_le ?_ hcs))
  ring


/-! ### Monotonicity of outcomes -/

section Mono
variable {σ : Kernel (ℝ × Fin J) (D → ℝ)}

lemma uhat_le_of_canSend (hσ : IsImitationEq_v2 G σ β) {s t : ℝ × Fin J}
    (hs : s.1 ∈ Set.Icc (0:ℝ) 1) (ht : t.1 ∈ Set.Icc (0:ℝ) 1)
    (hst : CanSend (dataset G t) (dataset G s)) :
    outcomeAt G β (dataset G s) ≤ outcomeAt G β (dataset G t) := by
  have h1 := (topPay hσ (outcomeAt G β (dataset G s)) s hs).mpr le_rfl
  obtain ⟨_, m, hm, h0, hle⟩ := h1
  exact (topPay hσ _ t ht).mp ⟨ht, m, hm, h0, hle.trans hst.2⟩

lemma uhat_mono (hσ : IsImitationEq_v2 G σ β) (k : Fin J) {μ μ' : ℝ} (h0 : 0 ≤ μ)
    (hle : μ ≤ μ') (h1 : μ' ≤ 1) : uhat G β k μ ≤ uhat G β k μ' := by
  apply uhat_le_of_canSend hσ (s := (μ, k)) (t := (μ', k)) ⟨h0, hle.trans h1⟩ ⟨h0.trans hle, h1⟩
  exact ⟨fun d => mul_nonneg h0 (G.f_nonneg k d),
    fun d => mul_le_mul_of_nonneg_right hle (G.f_nonneg k d)⟩

lemma uhat_zero (k j : Fin J) : uhat G β k 0 = uhat G β j 0 := by
  unfold uhat
  congr 1
  funext d; simp [dataset]

/-- The payoff of a sent message is bounded by the sender's outcome. -/
lemma postMean_le (hσ : IsImitationEq_v2 G σ β) {t : ℝ × Fin J} (ht : t.1 ∈ Set.Icc (0:ℝ) 1)
    {m : D → ℝ} (hm : CanSend (dataset G t) m) :
    postMean G β m ≤ outcomeAt G β (dataset G t) := by
  have := hσ.1.1
  obtain ⟨m', hm', hmax⟩ := (show ∀ᵐ m ∂σ t, CanSend (dataset G t) m ∧
      ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m
        from hσ.1.2.2.2 t ht).exists
  have ha : IsGreatest (postMean G β '' {m | CanSend (dataset G t) m}) (postMean G β m') := by
    refine ⟨⟨m', hm', rfl⟩, ?_⟩
    rintro _ ⟨m'',hm'',rfl⟩
    exact hmax _ hm''
  unfold outcomeAt
  rw [ha.csSup_eq]
  exact hmax m hm

end Mono


/-! ### A jump of `û_j` at an interior point -/

noncomputable def X (k : Fin J) (v : ℝ) : ℝ≥0∞ := ⨅ μ ∈ S G β k v, ENNReal.ofReal μ

lemma A_eq_mul {l k : Fin J} (v : ℝ) (hr : distFactor G.f l k ≠ ⊤) :
    A G β l k v = distFactor G.f l k * X (G := G) (β := β) k v := by
  unfold A X
  rw [ENNReal.mul_iInf_of_ne (distFactor_ne_zero G l k) hr]
  congr 1; funext μ
  rw [ENNReal.mul_iInf_of_ne (distFactor_ne_zero G l k) hr]

section Jump
variable {σ : Kernel (ℝ × Fin J) (D → ℝ)} (hσ : IsImitationEq_v2 G σ β) {j : Fin J}
  {μ₀ L R : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo (0:ℝ) 1)
  (hL : ∀ μ ∈ Set.Ioo 0 μ₀, uhat G β j μ ≤ L) (hR : ∀ μ ∈ Set.Ioo μ₀ 1, R ≤ uhat G β j μ)
include hσ hμ₀ hL hR

lemma J_zero {v : ℝ} (hv : v ∈ Set.Ioo L R) (k : Fin J) : (0:ℝ) ∉ S G β k v := by
  rintro ⟨-, h⟩
  rw [uhat_zero k j] at h
  have := uhat_mono hσ j le_rfl (by linarith [hμ₀.1] : (0:ℝ) ≤ μ₀ / 2) (by linarith [hμ₀.2])
  have := hL (μ₀ / 2) ⟨by linarith [hμ₀.1], by linarith [hμ₀.1]⟩
  linarith [hv.1]

lemma J_pos {v : ℝ} (hv : v ∈ Set.Ioo L R) {k : Fin J} {μ : ℝ} (h : μ ∈ S G β k v) : 0 < μ :=
  lt_of_le_of_ne h.1.1 (fun h0 => J_zero hσ hμ₀ hL hR hv k (h0 ▸ h))

lemma J_S_ge {v : ℝ} (hv : v ∈ Set.Ioo L R) {μ : ℝ} (h : μ ∈ S G β j v) : μ₀ ≤ μ := by
  by_contra hlt
  rw [not_le] at hlt
  have := hL μ ⟨J_pos hσ hμ₀ hL hR hv h, hlt⟩
  linarith [h.2, hv.1]

lemma J_S_mem {v : ℝ} (hv : v ∈ Set.Ioo L R) {μ : ℝ} (h : μ ∈ Set.Ioo μ₀ 1) : μ ∈ S G β j v :=
  ⟨⟨by linarith [hμ₀.1, h.1], h.2.le⟩, hv.2.le.trans (hR μ h)⟩

lemma J_A_top {v : ℝ} (hv : v ∈ Set.Ioo L R) {l k : Fin J} (hr : distFactor G.f l k = ⊤) :
    A G β l k v = ⊤ := by
  unfold A
  refine le_antisymm le_top (le_iInf₂ fun μ hμ => ?_)
  rw [hr, ENNReal.top_mul (by simpa using J_pos hσ hμ₀ hL hR hv hμ)]

lemma J_A_j {v : ℝ} (hv : v ∈ Set.Ioo L R) (l : Fin J) :
    A G β l j v = distFactor G.f l j * ENNReal.ofReal μ₀ := by
  by_cases hr : distFactor G.f l j = ⊤
  · rw [J_A_top hσ hμ₀ hL hR hv hr, hr, ENNReal.top_mul (by simpa using hμ₀.1)]
  apply le_antisymm
  · have ht : Tendsto (fun μ => distFactor G.f l j * ENNReal.ofReal μ) (𝓝[>] μ₀)
        (𝓝 (distFactor G.f l j * ENNReal.ofReal μ₀)) :=
      ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_ofReal.tendsto μ₀).mono_left nhdsWithin_le_nhds) (Or.inr hr)
    apply ge_of_tendsto ht
    have hI : Set.Ioo μ₀ 1 ∈ 𝓝[>] μ₀ := Ioo_mem_nhdsGT hμ₀.2
    filter_upwards [hI] with μ hμ
    exact A_le (J_S_mem hσ hμ₀ hL hR hv hμ)
  · unfold A
    refine le_iInf₂ fun μ hμ => ?_
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (J_S_ge hσ hμ₀ hL hR hv hμ)) _

lemma J_A_ge {v : ℝ} (hv : v ∈ Set.Ioo L R) (k : Fin J) :
    ENNReal.ofReal μ₀ ≤ A G β j k v := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hqμ : q < μ₀ := (ENNReal.ofReal_lt_ofReal_iff hμ₀.1).mp hq2
  have hqpos : 0 < q := by
    rcases hq0.eq_or_lt with rfl | h
    · simp at hq1
    · exact h
  have hq1' : B G β (fun _ => 1) j v < ENNReal.ofReal q := by
    refine lt_of_le_of_lt (iInf_le _ k) ?_
    simpa using hq1
  have hmem := mem_of_B_lt (fun _ => one_pos) ⟨hq0, by linarith [hμ₀.2]⟩ hq1'
  rw [← frontier_eq_Msc, topPay hσ v (q, j) ⟨hq0, by linarith [hμ₀.2]⟩] at hmem
  have := hL q ⟨hqpos, hqμ⟩
  exact absurd (lt_of_lt_of_le hv.1 (hmem.trans this)) (lt_irrefl _)

/-- Rigidity: if one `A l k` is frozen and finite, all of `A · k` are frozen. -/
lemma J_frozen {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Ioo L R) (hv₂ : v₂ ∈ Set.Ioo L R) {l k : Fin J}
    (heq : A G β l k v₁ = A G β l k v₂) (hne : A G β l k v₁ ≠ ⊤) (l' : Fin J) :
    A G β l' k v₁ = A G β l' k v₂ := by
  have hr : distFactor G.f l k ≠ ⊤ := fun hr => hne (J_A_top hσ hμ₀ hL hR hv₁ hr)
  rw [A_eq_mul v₁ hr, A_eq_mul v₂ hr] at heq
  have hX := (ENNReal.mul_right_inj (distFactor_ne_zero G l k) hr).mp heq
  by_cases hr' : distFactor G.f l' k = ⊤
  · rw [J_A_top hσ hμ₀ hL hR hv₁ hr', J_A_top hσ hμ₀ hL hR hv₂ hr']
  · rw [A_eq_mul v₁ hr', A_eq_mul v₂ hr', hX]

end Jump


/-! ### Refinement of intervals -/

def ConstOrStrict {α : Type*} [LinearOrder α] (f : ℝ → α) (a b : ℝ) : Prop :=
  (∀ x ∈ Set.Icc a b, f x = f a) ∨ StrictMonoOn f (Set.Icc a b)

lemma ConstOrStrict.mono {α : Type*} [LinearOrder α] {f : ℝ → α} {a b a' b' : ℝ}
    (h : ConstOrStrict f a b) (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) :
    ConstOrStrict f a' b' := by
  rcases h with h | h
  · left
    intro x hx
    rw [h x ⟨ha.trans hx.1, hx.2.trans hb⟩, h a' ⟨ha, hab.trans hb⟩]
  · right
    exact h.mono (Set.Icc_subset_Icc ha hb)

lemma refine1 {α : Type*} [LinearOrder α] (f : ℝ → α) {a b : ℝ} (hab : a < b)
    (hf : MonotoneOn f (Set.Icc a b)) :
    ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ConstOrStrict f a' b' := by
  by_cases h : StrictMonoOn f (Set.Icc a b)
  · exact ⟨a, b, le_rfl, hab, le_rfl, Or.inr h⟩
  · simp only [StrictMonoOn, not_forall, not_lt] at h
    obtain ⟨x, hx, y, hy, hxy, hle⟩ := h
    refine ⟨x, y, hx.1, hxy, hy.2, Or.inl fun z hz => ?_⟩
    have hz' : z ∈ Set.Icc a b := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    exact le_antisymm ((hf hz' hy hz.2).trans hle) (hf hx hz' hz.1)

lemma refineFin {ι α : Type*} [Fintype ι] [LinearOrder α] (f : ι → ℝ → α) {a b : ℝ}
    (hab : a < b) (hf : ∀ i, MonotoneOn (f i) (Set.Icc a b)) :
    ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ i, ConstOrStrict (f i) a' b' := by
  classical
  suffices H : ∀ s : Finset ι, ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      ∀ i ∈ s, ConstOrStrict (f i) a' b' by
    obtain ⟨a', b', h1, h2, h3, h4⟩ := H Finset.univ
    exact ⟨a', b', h1, h2, h3, fun i => h4 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨a, b, le_rfl, hab, le_rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨a1, b1, h1, h2, h3, h4⟩ := ih
    obtain ⟨a2, b2, g1, g2, g3, g4⟩ :=
      refine1 (f i) h2 ((hf i).mono (Set.Icc_subset_Icc h1 h3))
    refine ⟨a2, b2, h1.trans g1, g2, g3.trans h3, ?_⟩
    intro i' hi'
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact g4
    · exact (h4 i' hi').mono g1 g2.le g3

lemma bool_const {f : ℝ → Bool} {a b : ℝ} (hab : a < b) (h : ConstOrStrict f a b) :
    ∀ x ∈ Set.Icc a b, f x = f a := by
  rcases h with h | h
  · exact h
  · exfalso
    have hm : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have h1 := h ⟨le_rfl, hab.le⟩ hm (by linarith)
    have h2 := h hm ⟨hab.le, le_rfl⟩ (by linarith)
    revert h1 h2
    cases f a <;> cases f ((a + b) / 2) <;> cases f b <;> decide

/-! ### Limits of thin shells -/

lemma shell_lim (F : ℝ → ℝ) (c y : ℝ) (hy : 0 ≤ y) (hF : 0 < y → HasDerivAt F c y) :
    Tendsto (fun h => (F y - F ((1 - h) * y)) / h) (𝓝[>] 0) (𝓝 (y * c)) ∧
    Tendsto (fun h => (F ((1 + h) * y) - F y) / h) (𝓝[>] 0) (𝓝 (y * c)) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have hd1 : HasDerivAt (fun h : ℝ => F ((1 + h) * y)) (c * y) 0 := by
    have hin : HasDerivAt (fun h : ℝ => (1 + h) * y) y 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).mul_const y
    have hF' : HasDerivAt F c ((1 + 0) * y) := by simpa using hF hy
    have := hF'.comp (0:ℝ) hin
    simpa [Function.comp_def] using this
  have hd2 : HasDerivAt (fun h : ℝ => F ((1 - h) * y)) (-(c * y)) 0 := by
    have hin : HasDerivAt (fun h : ℝ => (1 - h) * y) (-y) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_sub 1).mul_const y
    have hF' : HasDerivAt F c ((1 - 0) * y) := by simpa using hF hy
    have := hF'.comp (0:ℝ) hin
    simpa [Function.comp_def] using this
  constructor
  · have := hd2.tendsto_slope_zero_right
    have := this.neg
    refine (this.congr' ?_).trans (by rw [neg_neg, mul_comm])
    filter_upwards with h
    simp only [zero_add, one_mul, sub_zero, smul_eq_mul]
    ring
  · have := hd1.tendsto_slope_zero_right
    refine (this.congr' ?_).trans (by rw [mul_comm])
    filter_upwards with h
    simp only [zero_add, one_mul, smul_eq_mul]
    ring


/-! ### Slices of the pools -/

lemma low_in {c : Fin J → ℝ} (hc : ∀ k, 0 < c k) {l : Fin J} {v μ : ℝ}
    (hμ : μ ∈ Set.Icc (0:ℝ) 1) (h1 : B G β c l v < ENNReal.ofReal μ)
    (h2 : ENNReal.ofReal μ < B G β (fun _ => 1) l v) :
    (μ, l) ∈ upperSet G (Msc G β c v) \ upperSet G (frontier_v2 G β v) := by
  refine ⟨mem_of_B_lt hc hμ h1, fun hT => ?_⟩
  rw [frontier_eq_Msc] at hT
  exact absurd (B_le_of_mem (fun _ => one_pos) hT) (not_le.mpr h2)

lemma low_out {c : Fin J → ℝ} (hc : ∀ k, 0 < c k) {l : Fin J} {v μ : ℝ}
    (h : (μ, l) ∈ upperSet G (Msc G β c v) \ upperSet G (frontier_v2 G β v)) :
    B G β c l v ≤ ENNReal.ofReal μ ∧ ENNReal.ofReal μ ≤ B G β (fun _ => 1) l v := by
  refine ⟨B_le_of_mem hc h.1, le_of_not_gt fun hlt => h.2 ?_⟩
  rw [frontier_eq_Msc]
  exact mem_of_B_lt (fun _ => one_pos) h.1.1 hlt

lemma up_in {c : Fin J → ℝ} (hc : ∀ k, 0 < c k) {l : Fin J} {v μ : ℝ}
    (hμ : μ ∈ Set.Icc (0:ℝ) 1) (h1 : B G β (fun _ => 1) l v < ENNReal.ofReal μ)
    (h2 : ENNReal.ofReal μ < B G β c l v) :
    (μ, l) ∈ upperSet G (frontier_v2 G β v) \ upperSet G (Msc G β c v) := by
  refine ⟨?_, fun hU => absurd (B_le_of_mem hc hU) (not_le.mpr h2)⟩
  rw [frontier_eq_Msc]
  exact mem_of_B_lt (fun _ => one_pos) hμ h1

lemma up_out {c : Fin J → ℝ} (hc : ∀ k, 0 < c k) {l : Fin J} {v μ : ℝ}
    (h : (μ, l) ∈ upperSet G (frontier_v2 G β v) \ upperSet G (Msc G β c v)) :
    B G β (fun _ => 1) l v ≤ ENNReal.ofReal μ ∧ ENNReal.ofReal μ ≤ B G β c l v := by
  have h1 := h.1
  rw [frontier_eq_Msc] at h1
  exact ⟨B_le_of_mem (fun _ => one_pos) h1, le_of_not_gt fun hlt => h.2 (mem_of_B_lt hc h1.1 hlt)⟩

/-- Mass of a slice described by `ENNReal` thresholds `ofReal x₁ ≤ ofReal x₂`. -/
lemma slice_mass_enn (P : Set (ℝ × Fin J)) (hP : ∀ t ∈ P, t.1 ∈ Set.Icc (0:ℝ) 1) (l : Fin J)
    {x₁ x₂ : ℝ} (h0 : 0 ≤ x₁) (h : x₁ ≤ x₂)
    (hin : ∀ μ ∈ Set.Icc (0:ℝ) 1, ENNReal.ofReal x₁ < ENNReal.ofReal μ →
      ENNReal.ofReal μ < ENNReal.ofReal x₂ → (μ, l) ∈ P)
    (hout : ∀ μ, (μ, l) ∈ P → ENNReal.ofReal x₁ ≤ ENNReal.ofReal μ ∧
      ENNReal.ofReal μ ≤ ENNReal.ofReal x₂) :
    typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * ∫ x in x₁..x₂, G.g l x) := by
  apply slice_mass G P l h
  · intro μ hμ h1 h2
    have hpos : 0 < μ := lt_of_le_of_lt h0 h1
    exact hin μ hμ ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr h1)
      ((ENNReal.ofReal_lt_ofReal_iff (hpos.trans h2)).mpr h2)
  · intro μ hμ
    have hμ0 := (hP _ hμ).1
    obtain ⟨o1, o2⟩ := hout μ hμ
    exact ⟨(ENNReal.ofReal_le_ofReal_iff hμ0).mp o1,
      (ENNReal.ofReal_le_ofReal_iff (h0.trans h)).mp o2⟩

lemma slice_point_enn (P : Set (ℝ × Fin J)) (hP : ∀ t ∈ P, t.1 ∈ Set.Icc (0:ℝ) 1) (l : Fin J)
    (e : ℝ≥0∞) (hout : ∀ μ, (μ, l) ∈ P → e ≤ ENNReal.ofReal μ ∧ ENNReal.ofReal μ ≤ e) :
    typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * 0) := by
  apply slice_point G P l e.toReal
  intro μ hμ
  have hμ0 := (hP _ hμ).1
  have he := le_antisymm (hout μ hμ).2 (hout μ hμ).1
  rw [← he, ENNReal.toReal_ofReal hμ0]

lemma upperSet_Icc (M : Set (D → ℝ)) : ∀ t ∈ upperSet G M, t.1 ∈ Set.Icc (0:ℝ) 1 :=
  fun _ h => h.1

lemma B_split (K : Finset (Fin J)) {c : ℝ} (hc : 0 < c) (l : Fin J) (v : ℝ) :
    B G β (fun k => if k ∈ K then c else 1) l v =
      (ENNReal.ofReal c * ⨅ k, (if k ∈ K then A G β l k v else ⊤)) ⊓
        ⨅ k, (if k ∈ K then ⊤ else A G β l k v) := by
  unfold B
  rw [ENNReal.mul_iInf_of_ne (by simpa using hc) ENNReal.ofReal_ne_top, ← iInf_inf_eq]
  congr 1; funext k
  by_cases hk : k ∈ K
  · simp [hk]
  · simp only [hk, if_false, ENNReal.ofReal_one, one_mul]
    rw [ENNReal.mul_top (by simpa using hc)]; simp

lemma B_one_split (K : Finset (Fin J)) (l : Fin J) (v : ℝ) :
    B G β (fun _ => 1) l v =
      (⨅ k, (if k ∈ K then A G β l k v else ⊤)) ⊓
        ⨅ k, (if k ∈ K then ⊤ else A G β l k v) := by
  have := B_split (G := G) (β := β) K one_pos l v
  simp only [ite_self, ENNReal.ofReal_one, one_mul] at this
  exact this


/-! ### The density -/

lemma g_contAt (G : Game J D) (hG : MainTextData G) (l : Fin J) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (G.g l) y := by
  obtain ⟨g, hgk, hgc, hg1, -⟩ := hG
  rw [hgk l]
  have hzero : ∀ x, 1 < x → g x = 0 := fun x hx => by
    rw [← hgk l]; exact G.g_support l x (fun h => by linarith [h.2])
  rcases lt_trichotomy y 1 with h | rfl | h
  · exact hgc.continuousAt (Icc_mem_nhds hy h)
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · have := hgc 1 ⟨zero_le_one, le_rfl⟩
      exact this.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
    · have hc : ContinuousWithinAt (fun _ : ℝ => (0:ℝ)) (Set.Ici 1) 1 := continuousWithinAt_const
      refine hc.congr (fun x hx => ?_) hg1
      rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx
      · exact hg1
      · exact hzero x hx
  · have : g =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with x hx using hzero x hx
    exact (continuousAt_const).congr this.symm

lemma F_deriv (G : Game J D) (hG : MainTextData G) (l : Fin J) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..x, G.g l t) (G.g l y) y := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (G.g_integrable l).intervalIntegrable
  · exact ⟨Set.univ, Filter.univ_mem, by simpa using (G.g_integrable l).aestronglyMeasurable⟩
  · exact g_contAt G hG l hy

lemma int_sub (G : Game J D) (l : Fin J) (x y : ℝ) :
    ∫ t in x..y, G.g l t = (∫ t in (0:ℝ)..y, G.g l t) - ∫ t in (0:ℝ)..x, G.g l t :=
  (intervalIntegral.integral_interval_sub_left (G.g_integrable l).intervalIntegrable
    (G.g_integrable l).intervalIntegrable).symm


/-! ### No interior jump -/

theorem no_jump (hG : MainTextData G) (hreg : Regular G) {σ : Kernel (ℝ × Fin J) (D → ℝ)}
    (hσ : IsImitationEq_v2 G σ β) {j : Fin J} {μ₀ L R : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo (0:ℝ) 1)
    (hLR : L < R) (hL : ∀ μ ∈ Set.Ioo 0 μ₀, uhat G β j μ ≤ L)
    (hR : ∀ μ ∈ Set.Ioo μ₀ 1, R ≤ uhat G β j μ) : False := by
  classical
  have hab : (2 * L + R) / 3 < (L + 2 * R) / 3 := by linarith
  have hIab : ∀ v ∈ Set.Icc ((2 * L + R) / 3) ((L + 2 * R) / 3), v ∈ Set.Ioo L R :=
    fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨a1, b1, ha1, hab1, hb1, hcs⟩ :=
    refineFin (fun p : Fin J × Fin J => fun v => A G β p.1 p.2 v) hab
      (fun p => fun x _ y _ hxy => A_mono hxy)
  have hI1 : ∀ v ∈ Set.Icc a1 b1, v ∈ Set.Ioo L R :=
    fun v hv => hIab v ⟨ha1.trans hv.1, hv.2.trans hb1⟩
  set K : Finset (Fin J) := Finset.univ.filter
    (fun k => ∀ l, ∀ x ∈ Set.Icc a1 b1, A G β l k x = A G β l k a1) with hKdef
  set y : Fin J → ℝ≥0∞ := fun l => ⨅ k, (if k ∈ K then A G β l k a1 else ⊤) with hy
  set z : Fin J → ℝ → ℝ≥0∞ := fun l v => ⨅ k, (if k ∈ K then ⊤ else A G β l k v) with hz
  have zmono : ∀ l, Monotone (z l) := fun l v v' hvv' =>
    iInf_mono fun k => by split_ifs <;> [exact le_rfl; exact A_mono hvv']
  obtain ⟨v1, v2, ha2, hv12, hb2, hcs2⟩ :=
    refineFin (fun l => fun v => decide (y l ≤ z l v)) hab1
      (fun l => fun x _ x' _ hxx' => by
        simp only
        by_cases h : y l ≤ z l x
        · simp [h, h.trans (zmono l hxx')]
        · simp [h])
  have hv1I : v1 ∈ Set.Icc a1 b1 := ⟨ha2, hv12.le.trans hb2⟩
  have hv2I : v2 ∈ Set.Icc a1 b1 := ⟨ha2.trans hv12.le, hb2⟩
  have hv1 := hI1 v1 hv1I
  have hv2 := hI1 v2 hv2I
  -- frozen components
  have K1 : ∀ k ∈ K, ∀ l v, v ∈ Set.Icc a1 b1 → A G β l k v = A G β l k a1 := by
    intro k hk l v hv
    exact (Finset.mem_filter.mp hk).2 l v hv
  have K2 : ∀ k ∉ K, ∀ l, A G β l k v1 < A G β l k v2 ∨ A G β l k v1 = ⊤ := by
    intro k hk l
    have hk' : ¬ ∀ l, ∀ x ∈ Set.Icc a1 b1, A G β l k x = A G β l k a1 := fun h =>
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [not_forall] at hk'
    obtain ⟨l0, x, hx, hne⟩ := hk'
    have hstrict : A G β l0 k v1 < A G β l0 k v2 := by
      rcases hcs (l0, k) with hc | hc
      · exact absurd (hc x hx) hne
      · exact hc hv1I hv2I hv12
    rcases (A_mono (G := G) (β := β) (l := l) (k := k) hv12.le).lt_or_eq with h | h
    · exact Or.inl h
    · by_cases htop : A G β l k v1 = ⊤
      · exact Or.inr htop
      · exact absurd (J_frozen hσ hμ₀ hL hR hv1 hv2 h htop l0) hstrict.ne
  have yv : ∀ l v, v ∈ Set.Icc a1 b1 →
      (⨅ k, (if k ∈ K then A G β l k v else ⊤)) = y l := by
    intro l v hv
    simp only [hy]
    congr 1; funext k
    split_ifs with hk
    · exact K1 k hk l v hv
    · rfl
  have Bsplit : ∀ l v, v ∈ Set.Icc a1 b1 → ∀ c : ℝ, 0 < c →
      B G β (fun k => if k ∈ K then c else 1) l v = (ENNReal.ofReal c * y l) ⊓ z l v := by
    intro l v hv c hc
    rw [B_split K hc l v, yv l v hv]
  have B1split : ∀ l v, v ∈ Set.Icc a1 b1 → B G β (fun _ => 1) l v = y l ⊓ z l v := by
    intro l v hv
    rw [B_one_split K l v, yv l v hv]
  have hJne : Nonempty (Fin J) := ⟨j⟩
  have Zinc : ∀ l, z l v1 < z l v2 ∨ z l v1 = ⊤ := by
    intro l
    by_cases htop : z l v1 = ⊤
    · exact Or.inr htop
    left
    obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k => if k ∈ K then ⊤ else A G β l k v2)
    change _ < ⨅ k, (if k ∈ K then ⊤ else A G β l k v2)
    rw [← hk]
    have hlt : z l v1 < ⊤ := lt_top_iff_ne_top.mpr htop
    by_cases hkK : k ∈ K
    · simpa [hkK] using hlt
    · simp only [hkK, if_false]
      have hzle : z l v1 ≤ A G β l k v1 := by
        refine (iInf_le _ k).trans ?_
        simp [hkK]
      rcases K2 k hkK l with h | h
      · exact lt_of_le_of_lt hzle h
      · exact lt_of_lt_of_le (h ▸ hlt) (A_mono hv12.le)
  have Cross : ∀ l, y l ≤ z l v1 ↔ y l ≤ z l v2 := by
    intro l
    have := bool_const hv12 (hcs2 l) v2 ⟨hv12.le, le_rfl⟩
    simp only [decide_eq_decide] at this
    exact this.symm
  -- facts about j
  have jK : j ∈ K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l x hx => ?_⟩
    rw [J_A_j hσ hμ₀ hL hR (hI1 x hx) l, J_A_j hσ hμ₀ hL hR (hI1 a1 ⟨le_rfl, hab1.le⟩) l]
  have yj : y j = ENNReal.ofReal μ₀ := by
    apply le_antisymm
    · refine (iInf_le _ j).trans ?_
      simp only [jK, if_true]
      rw [J_A_j hσ hμ₀ hL hR (hI1 a1 ⟨le_rfl, hab1.le⟩) j, distFactor_self, one_mul]
    · refine le_iInf fun k => ?_
      split_ifs
      · exact J_A_ge hσ hμ₀ hL hR (hI1 a1 ⟨le_rfl, hab1.le⟩) k
      · exact le_top
  have zj : ∀ v ∈ Set.Icc a1 b1, ENNReal.ofReal μ₀ ≤ z j v := by
    intro v hv
    refine le_iInf fun k => ?_
    split_ifs
    · exact le_top
    · exact J_A_ge hσ hμ₀ hL hR (hI1 v hv) k
  -- the states that enter the shells
  set Lm : Fin J → Prop := fun l => y l ≤ z l v1 ∧ y l ≠ ⊤ with hLm
  set yr : Fin J → ℝ := fun l => (y l).toReal with hyr
  have yr_nn : ∀ l, 0 ≤ yr l := fun l => ENNReal.toReal_nonneg
  have y_of : ∀ l, Lm l → y l = ENNReal.ofReal (yr l) := fun l h => (ENNReal.ofReal_toReal h.2).symm
  have jL : Lm j := ⟨yj ▸ zj v1 hv1I, by rw [yj]; exact ENNReal.ofReal_ne_top⟩
  have yrj : yr j = μ₀ := by simp only [hyr, yj, ENNReal.toReal_ofReal hμ₀.1.le]
  set c1 : ℝ → Fin J → ℝ := fun h k => if k ∈ K then 1 - h else 1 with hc1
  set c2 : ℝ → Fin J → ℝ := fun h k => if k ∈ K then 1 + h else 1 with hc2
  set Plow := fun h => upperSet G (Msc G β (c1 h) v1) \ upperSet G (frontier_v2 G β v1) with hPlow
  set Pup := fun h => upperSet G (frontier_v2 G β v2) \ upperSet G (Msc G β (c2 h) v2) with hPup
  set Ilow : ℝ → Fin J → ℝ := fun h l =>
    if Lm l then ∫ x in (1 - h) * yr l..yr l, G.g l x else 0 with hIlow
  set Iup : ℝ → Fin J → ℝ := fun h l =>
    if Lm l then ∫ x in yr l..(1 + h) * yr l, G.g l x else 0 with hIup
  have hPlowI : ∀ h, ∀ t ∈ Plow h, t.1 ∈ Set.Icc (0:ℝ) 1 := fun h t ht => ht.1.1
  have hPupI : ∀ h, ∀ t ∈ Pup h, t.1 ∈ Set.Icc (0:ℝ) 1 := fun h t ht => ht.1.1
  have c1pos : ∀ h, h < 1 → ∀ k, 0 < c1 h k := fun h hh k => by
    simp only [hc1]; split_ifs <;> linarith
  have c2pos : ∀ h, 0 ≤ h → ∀ k, 0 < c2 h k := fun h hh k => by
    simp only [hc2]; split_ifs <;> linarith
  -- eventual mass formulas
  have tl : ∀ l, Tendsto (fun h : ℝ => ENNReal.ofReal (1 - h) * y l) (𝓝[>] 0) (𝓝 (y l)) := by
    intro l
    have : Tendsto (fun h : ℝ => ENNReal.ofReal (1 - h)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun h : ℝ => 1 - h) (𝓝 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_id (x := 𝓝 (0:ℝ)))
      simpa using ENNReal.tendsto_ofReal (h1.mono_left nhdsWithin_le_nhds)
    simpa using ENNReal.Tendsto.mul_const this (Or.inl one_ne_zero)
  have tu : ∀ l, Tendsto (fun h : ℝ => ENNReal.ofReal (1 + h) * y l) (𝓝[>] 0) (𝓝 (y l)) := by
    intro l
    have : Tendsto (fun h : ℝ => ENNReal.ofReal (1 + h)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun h : ℝ => 1 + h) (𝓝 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_id (x := 𝓝 (0:ℝ)))
      simpa using ENNReal.tendsto_ofReal (h1.mono_left nhdsWithin_le_nhds)
    simpa using ENNReal.Tendsto.mul_const this (Or.inl one_ne_zero)
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Set.Ioo 0 (1/2) ∧ (1 + h) * μ₀ < 1 := by
    have h1 : Set.Ioo (0:ℝ) (1/2) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
    have h2 : ∀ᶠ h in 𝓝[>] (0:ℝ), (1 + h) * μ₀ < 1 := by
      have : Tendsto (fun h : ℝ => (1 + h) * μ₀) (𝓝[>] 0) (𝓝 μ₀) := by
        have := ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const μ₀
        simpa using this.mono_left nhdsWithin_le_nhds
      exact this.eventually_lt_const hμ₀.2
    filter_upwards [h1, h2] with h hh1 hh2 using ⟨hh1, hh2⟩
  have Elow : ∀ l, ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Set.Ioo 0 (1/2) →
      typeLaw G (Plow h ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * Ilow h l) := by
    intro l
    by_cases hl : Lm l
    · refine Filter.Eventually.of_forall fun h hh => ?_
      have hcp := c1pos h (by linarith [hh.2])
      have e1 : B G β (c1 h) l v1 = ENNReal.ofReal ((1 - h) * yr l) := by
        rw [Bsplit l v1 hv1I (1 - h) (by linarith [hh.2]), y_of l hl,
          ← ENNReal.ofReal_mul (by linarith [hh.2])]
        apply inf_eq_left.mpr
        refine le_trans ?_ (y_of l hl ▸ hl.1)
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (yr_nn l) (by linarith [hh.1]))
      have e2 : B G β (fun _ => 1) l v1 = ENNReal.ofReal (yr l) := by
        rw [B1split l v1 hv1I, inf_eq_left.mpr hl.1, y_of l hl]
      simp only [hIlow, hl, if_true]
      apply slice_mass_enn (Plow h) (hPlowI h) l
        (mul_nonneg (by linarith [hh.2]) (yr_nn l))
        (mul_le_of_le_one_left (yr_nn l) (by linarith [hh.1]))
      · intro μ hμ h1 h2
        exact low_in hcp hμ (e1 ▸ h1) (e2 ▸ h2)
      · intro μ hμ
        rw [← e1, ← e2]; exact low_out hcp hμ
    · simp only [hIlow, hl, if_false]
      by_cases htop : y l = ⊤
      · refine Filter.Eventually.of_forall fun h hh => ?_
        have hcp := c1pos h (by linarith [hh.2])
        apply slice_point_enn (Plow h) (hPlowI h) l (z l v1)
        intro μ hμ
        have := low_out hcp hμ
        rw [Bsplit l v1 hv1I (1 - h) (by linarith [hh.2]), htop,
          ENNReal.mul_top (by simp; linarith [hh.2]), top_inf_eq,
          B1split l v1 hv1I, htop, top_inf_eq] at this
        exact this
      · have hzy : z l v1 < y l := by
          rw [hLm] at hl
          simp only [not_and_or, not_not, htop, or_false, not_le] at hl
          exact hl
        filter_upwards [(tl l).eventually_const_lt hzy] with h hlt hh
        have hcp := c1pos h (by linarith [hh.2])
        apply slice_point_enn (Plow h) (hPlowI h) l (z l v1)
        intro μ hμ
        have := low_out hcp hμ
        rw [Bsplit l v1 hv1I (1 - h) (by linarith [hh.2]), inf_eq_right.mpr hlt.le,
          B1split l v1 hv1I, inf_eq_right.mpr hzy.le] at this
        exact this
  have Eup : ∀ l, ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Set.Ioo 0 (1/2) →
      typeLaw G (Pup h ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * Iup h l) := by
    intro l
    by_cases hl : Lm l
    · have hyz : y l < z l v2 := by
        rcases Zinc l with h | h
        · exact lt_of_le_of_lt hl.1 h
        · have : z l v2 = ⊤ := top_le_iff.mp (h ▸ zmono l hv12.le)
          rw [this]; exact lt_top_iff_ne_top.mpr hl.2
      filter_upwards [(tu l).eventually_lt_const hyz] with h hlt hh
      have hcp := c2pos h hh.1.le
      have e1 : B G β (fun _ => 1) l v2 = ENNReal.ofReal (yr l) := by
        rw [B1split l v2 hv2I, inf_eq_left.mpr hyz.le, y_of l hl]
      have e2 : B G β (c2 h) l v2 = ENNReal.ofReal ((1 + h) * yr l) := by
        rw [Bsplit l v2 hv2I (1 + h) (by linarith [hh.1]), inf_eq_left.mpr hlt.le, y_of l hl,
          ← ENNReal.ofReal_mul (by linarith [hh.1])]
      simp only [hIup, hl, if_true]
      apply slice_mass_enn (Pup h) (hPupI h) l (yr_nn l)
        (le_mul_of_one_le_left (yr_nn l) (by linarith [hh.1]))
      · intro μ hμ h1 h2
        exact up_in hcp hμ (e1 ▸ h1) (e2 ▸ h2)
      · intro μ hμ
        rw [← e1, ← e2]; exact up_out hcp hμ
    · simp only [hIup, hl, if_false]
      refine Filter.Eventually.of_forall fun h hh => ?_
      have hcp := c2pos h hh.1.le
      apply slice_point_enn (Pup h) (hPupI h) l (z l v2)
      intro μ hμ
      have := up_out hcp hμ
      by_cases htop : y l = ⊤
      · rw [Bsplit l v2 hv2I (1 + h) (by linarith [hh.1]), htop,
          ENNReal.mul_top (by simp; linarith [hh.1]), top_inf_eq,
          B1split l v2 hv2I, htop, top_inf_eq] at this
        exact this
      · have hzy : z l v2 < y l := by
          have h1 : ¬ y l ≤ z l v1 := fun h' => hl ⟨h', htop⟩
          rw [Cross l] at h1
          exact not_le.mp h1
        have hge : y l ≤ ENNReal.ofReal (1 + h) * y l :=
          le_mul_of_one_le_left (zero_le) (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hh.1]))
        rw [Bsplit l v2 hv2I (1 + h) (by linarith [hh.1]), inf_eq_right.mpr (hzy.le.trans hge),
          B1split l v2 hv2I, inf_eq_right.mpr hzy.le] at this
        exact this
  have hEall : ∀ᶠ h in 𝓝[>] (0:ℝ), (h ∈ Set.Ioo 0 (1/2) ∧ (1 + h) * μ₀ < 1) ∧
      (∀ l, h ∈ Set.Ioo 0 (1/2) →
        typeLaw G (Plow h ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * Ilow h l)) ∧
      (∀ l, h ∈ Set.Ioo 0 (1/2) →
        typeLaw G (Pup h ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * Iup h l)) := by
    filter_upwards [hsmall, Filter.eventually_all.mpr Elow, Filter.eventually_all.mpr Eup]
      with h h1 h2 h3 using ⟨h1, h2, h3⟩
  have gnn : ∀ l x, 0 ≤ G.g l x := fun l x => G.g_nonneg l x
  have Ilow_nn : ∀ h, h ∈ Set.Ioo (0:ℝ) (1/2) → ∀ l, 0 ≤ Ilow h l := by
    intro h hh l
    simp only [hIlow]; split_ifs
    · exact intervalIntegral.integral_nonneg
        (mul_le_of_le_one_left (yr_nn l) (by linarith [hh.1])) (fun u _ => gnn l u)
    · exact le_rfl
  have Iup_nn : ∀ h, h ∈ Set.Ioo (0:ℝ) (1/2) → ∀ l, 0 ≤ Iup h l := by
    intro h hh l
    simp only [hIup]; split_ifs
    · exact intervalIntegral.integral_nonneg
        (le_mul_of_one_le_left (yr_nn l) (by linarith [hh.1])) (fun u _ => gnn l u)
    · exact le_rfl
  have gpos : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < G.g j x := fun x hx => hreg.2.2 j x hx
  -- the separation inequalities along the shells
  have lowIneq : ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∑ l, G.θ l * (G.prior l * Ilow h l)) / (∑ l, G.prior l * Ilow h l) < v1 := by
    filter_upwards [hEall] with h hE
    obtain ⟨⟨hh, -⟩, hlow, -⟩ := hE
    have hform := pool_formula G (Plow h) (Ilow h) (Ilow_nn h hh) (fun l => hlow l hh)
    have hjpos : 0 < Ilow h j := by
      simp only [hIlow, jL, if_true, yrj]
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (G.g_integrable j).intervalIntegrable
      · intro x hx
        exact gpos x ⟨lt_of_le_of_lt (mul_nonneg (by linarith [hh.2]) hμ₀.1.le) hx.1,
          hx.2.trans hμ₀.2⟩
      · nlinarith [hh.1, hμ₀.1]
    have hsum : 0 < ∑ l, G.prior l * Ilow h l :=
      Finset.sum_pos' (fun l _ => mul_nonneg (G.prior_nonneg l) (Ilow_nn h hh l))
        ⟨j, Finset.mem_univ _, mul_pos (hreg.1 j) hjpos⟩
    have hpos := typeLaw_pos_iff_sum G (Plow h) (Ilow h) (fun l => hlow l hh) hsum (Ilow_nn h hh)
    have := (theorem_4_v2 G hG hreg σ β hσ v1 (Msc G β (c1 h) v1)).2 hpos
    rwa [hform] at this
  have upIneq : ∀ᶠ h in 𝓝[>] (0:ℝ),
      v2 ≤ (∑ l, G.θ l * (G.prior l * Iup h l)) / (∑ l, G.prior l * Iup h l) := by
    filter_upwards [hEall] with h hE
    obtain ⟨⟨hh, hh2⟩, -, hup⟩ := hE
    have hform := pool_formula G (Pup h) (Iup h) (Iup_nn h hh) (fun l => hup l hh)
    have hjpos : 0 < Iup h j := by
      simp only [hIup, jL, if_true, yrj]
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (G.g_integrable j).intervalIntegrable
      · intro x hx
        exact gpos x ⟨hμ₀.1.trans hx.1, hx.2.trans hh2⟩
      · nlinarith [hh.1, hμ₀.1]
    have hsum : 0 < ∑ l, G.prior l * Iup h l :=
      Finset.sum_pos' (fun l _ => mul_nonneg (G.prior_nonneg l) (Iup_nn h hh l))
        ⟨j, Finset.mem_univ _, mul_pos (hreg.1 j) hjpos⟩
    have hpos := typeLaw_pos_iff_sum G (Pup h) (Iup h) (fun l => hup l hh) hsum (Iup_nn h hh)
    have := (theorem_4_v2 G hG hreg σ β hσ v2 (Msc G β (c2 h) v2)).1 hpos
    rwa [hform] at this
  -- limits
  set w : Fin J → ℝ := fun l => if Lm l then yr l * G.g l (yr l) else 0 with hw
  have limLow : ∀ l, Tendsto (fun h => Ilow h l / h) (𝓝[>] 0) (𝓝 (w l)) := by
    intro l
    simp only [hIlow, hw]
    split_ifs
    · have := (shell_lim (fun x => ∫ t in (0:ℝ)..x, G.g l t) (G.g l (yr l)) (yr l) (yr_nn l)
        (fun hy => F_deriv G hG l hy)).1
      refine this.congr' (Filter.Eventually.of_forall fun h => ?_)
      simp only
      rw [int_sub G l ((1 - h) * yr l) (yr l)]
    · simpa using (tendsto_const_nhds (x := (0:ℝ)))
  have limUp : ∀ l, Tendsto (fun h => Iup h l / h) (𝓝[>] 0) (𝓝 (w l)) := by
    intro l
    simp only [hIup, hw]
    split_ifs
    · have := (shell_lim (fun x => ∫ t in (0:ℝ)..x, G.g l t) (G.g l (yr l)) (yr l) (yr_nn l)
        (fun hy => F_deriv G hG l hy)).2
      refine this.congr' (Filter.Eventually.of_forall fun h => ?_)
      simp only
      rw [int_sub G l (yr l) ((1 + h) * yr l)]
    · simpa using (tendsto_const_nhds (x := (0:ℝ)))
  have wnn : ∀ l, 0 ≤ w l := by
    intro l
    simp only [hw]; split_ifs
    · exact mul_nonneg (yr_nn l) (gnn l _)
    · exact le_rfl
  have wj : 0 < G.prior j * w j := by
    simp only [hw, jL, if_true, yrj]
    exact mul_pos (hreg.1 j) (mul_pos hμ₀.1 (gpos μ₀ hμ₀))
  have wpos : 0 < ∑ l, G.prior l * w l :=
    Finset.sum_pos' (fun l _ => mul_nonneg (G.prior_nonneg l) (wnn l)) ⟨j, Finset.mem_univ _, wj⟩
  have ratio : ∀ I : ℝ → Fin J → ℝ, (∀ l, Tendsto (fun h => I h l / h) (𝓝[>] 0) (𝓝 (w l))) →
      Tendsto (fun h => (∑ l, G.θ l * (G.prior l * I h l)) / (∑ l, G.prior l * I h l))
        (𝓝[>] 0) (𝓝 ((∑ l, G.θ l * (G.prior l * w l)) / (∑ l, G.prior l * w l))) := by
    intro I hI
    have hN : Tendsto (fun h => (∑ l, G.θ l * (G.prior l * I h l)) / h) (𝓝[>] 0)
        (𝓝 (∑ l, G.θ l * (G.prior l * w l))) := by
      simp_rw [Finset.sum_div]
      refine tendsto_finset_sum _ fun l _ => ?_
      have := ((hI l).const_mul (G.prior l)).const_mul (G.θ l)
      refine this.congr' (Filter.Eventually.of_forall fun h => ?_)
      simp only; ring
    have hD : Tendsto (fun h => (∑ l, G.prior l * I h l) / h) (𝓝[>] 0)
        (𝓝 (∑ l, G.prior l * w l)) := by
      simp_rw [Finset.sum_div]
      refine tendsto_finset_sum _ fun l _ => ?_
      have := (hI l).const_mul (G.prior l)
      refine this.congr' (Filter.Eventually.of_forall fun h => ?_)
      simp only; ring
    refine (hN.div hD wpos.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hh.ne']
  have l1 := le_of_tendsto (ratio Ilow limLow) (lowIneq.mono fun h hh => hh.le)
  have l2 := ge_of_tendsto (ratio Iup limUp) upIneq
  linarith


/-! ### Continuity -/

/-- A pool contained in one state has the value of that state. -/
lemma pool_state (P : Set (ℝ × Fin J)) (j : Fin J) {x : ℝ} (hx : x ≤ 1)
    (hin : ∀ μ ∈ Set.Icc (0:ℝ) 1, x < μ → μ < 1 → (μ, j) ∈ P)
    (hout : ∀ t ∈ P, t.2 = j ∧ x ≤ t.1 ∧ t.1 ≤ 1) (hpos : 0 < typeLaw G P) :
    poolValue G P = G.θ j := by
  classical
  let I : Fin J → ℝ := fun l => if l = j then ∫ y in x..1, G.g j y else 0
  have hI0 : ∀ l, 0 ≤ I l := by
    intro l; simp only [I]; split_ifs
    · exact intervalIntegral.integral_nonneg hx fun y _ => G.g_nonneg j y
    · exact le_rfl
  have hI : ∀ l, typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * I l) := by
    intro l
    by_cases hl : l = j
    · subst hl
      simp only [I, if_pos rfl]
      exact slice_mass G P l hx hin fun μ hμ => (hout _ hμ).2
    · simp only [I, if_neg hl]
      exact slice_point G P l 0 fun μ hμ => absurd (hout _ hμ).1 hl
  rw [pool_formula G P I hI0 hI]
  have hsum : ∀ (c : Fin J → ℝ), ∑ l, c l * I l = c j * I j := by
    intro c
    rw [Finset.sum_eq_single j]
    · intro l _ hl; simp [I, hl]
    · simp
  have h1 := hsum (fun l => G.θ l * G.prior l)
  have h2 := hsum G.prior
  simp only [mul_assoc] at h1
  rw [h1, h2]
  have hne : G.prior j * I j ≠ 0 := by
    intro h0
    rw [typeLaw_sum G P] at hpos
    simp_rw [hI] at hpos
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (G.prior_nonneg _) (hI0 _)), h2,
      h0] at hpos
    simp at hpos
  rw [mul_div_assoc, div_self hne, mul_one]

section Cont
variable {σ : Kernel (ℝ × Fin J) (D → ℝ)}

lemma left_approx (hG : MainTextData G) (hreg : Regular G) (hσ : IsImitationEq_v2 G σ β)
    (k : Fin J) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) {a : ℝ} (ha : a < uhat G β k x) :
    ∃ y ∈ Set.Ioo 0 x, a < uhat G β k y := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  exact no_jump hG hreg hσ hx ha h
    (fun μ hμ => uhat_mono hσ k hx.1.le hμ.1.le hμ.2.le)

lemma right_approx (hG : MainTextData G) (hreg : Regular G) (hσ : IsImitationEq_v2 G σ β)
    (k : Fin J) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) {b : ℝ} (hb : uhat G β k x < b) :
    ∃ y ∈ Set.Ioo x 1, uhat G β k y < b := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  exact no_jump hG hreg hσ hx hb (fun μ hμ => uhat_mono hσ k hμ.1.le hμ.2.le hx.2.le) h


lemma theta_lt_top (hG : MainTextData G) (hreg : Regular G) (hσ : IsImitationEq_v2 G σ β)
    (j : Fin J) {a : ℝ} (ha : a < uhat G β j 1)
    (h : ∀ y ∈ Set.Ioo (0:ℝ) 1, uhat G β j y ≤ a) : G.θ j < uhat G β j 1 := by
  -- choose `lam < 1` with `lam r_l(j) > 1` for all `l ≠ j`
  have hev : ∀ᶠ lam in 𝓝[<] (1:ℝ), lam ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ l, l ≠ j → 1 < ENNReal.ofReal lam * distFactor G.f l j := by
    have h0 : ∀ᶠ lam in 𝓝[<] (1:ℝ), lam ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
    refine h0.and ?_
    rw [Filter.eventually_all]
    intro l
    by_cases hl : l = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hl h
    · have ht : Tendsto (fun lam : ℝ => ENNReal.ofReal lam * distFactor G.f l j) (𝓝[<] (1:ℝ))
          (𝓝 (ENNReal.ofReal 1 * distFactor G.f l j)) := by
        apply ENNReal.Tendsto.mul_const _ (Or.inl (by simp))
        exact (ENNReal.tendsto_ofReal tendsto_id).mono_left nhdsWithin_le_nhds
      rw [ENNReal.ofReal_one, one_mul] at ht
      exact (ht.eventually (Ioi_mem_nhds (one_lt_distFactor G hreg hl))).mono
        fun _ h _ => h
  obtain ⟨lam, hlam, hlamr⟩ := hev.exists
  set P := upperSet G {dataset G (lam, j)} \ upperSet G (frontier_v2 G β (uhat G β j 1)) with hP
  have hin : ∀ μ ∈ Set.Icc (0:ℝ) 1, lam < μ → μ < 1 → (μ, j) ∈ P := by
    intro μ hμ h1 h2
    refine ⟨⟨hμ, _, rfl, ?_⟩, ?_⟩
    · exact ⟨fun d => mul_nonneg hlam.1.le (G.f_nonneg j d),
        fun d => mul_le_mul_of_nonneg_right h1.le (G.f_nonneg j d)⟩
    · rw [topPay hσ _ _ hμ]
      intro hv
      have := h μ ⟨hlam.1.trans h1, h2⟩
      exact absurd (hv.trans this) (not_le.mpr ha)
  have hout : ∀ t ∈ P, t.2 = j ∧ lam ≤ t.1 ∧ t.1 ≤ 1 := by
    rintro ⟨μ, l⟩ ⟨⟨hμ, m, hm, hcan⟩, -⟩
    rw [Set.mem_singleton_iff] at hm
    subst hm
    have hc := (canSend_iff G l j μ lam hμ.1 hlam.1.le).mp hcan
    by_cases hl : l = j
    · subst hl
      rw [distFactor_self, mul_one, ENNReal.ofReal_le_ofReal_iff hμ.1] at hc
      exact ⟨rfl, hc, hμ.2⟩
    · exfalso
      have := (hlamr l hl).trans_le (hc.trans (ENNReal.ofReal_le_one.mpr hμ.2))
      exact lt_irrefl _ this
  have hpos : 0 < typeLaw G P := by
    refine lt_of_lt_of_le (typeLaw_pos G hreg j hlam.1.le hlam.2 le_rfl) (measure_mono ?_)
    rintro ⟨μ, l⟩ ⟨hl, hμ⟩
    simp only at hl; subst hl
    exact hin μ ⟨hlam.1.le.trans hμ.1.le, hμ.2.le⟩ hμ.1 hμ.2
  have h4 := (theorem_4_v2 G hG hreg σ β hσ (uhat G β j 1) {dataset G (lam, j)}).2 hpos
  rw [← hP, pool_state P j hlam.2.le hin hout hpos] at h4
  exact h4

lemma top_approx (hG : MainTextData G) (hreg : Regular G) (hσ : IsImitationEq_v2 G σ β)
    (j : Fin J) {a : ℝ} (ha : a < uhat G β j 1) :
    ∃ y ∈ Set.Ioo (0:ℝ) 1, a < uhat G β j y := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have hθ := theta_lt_top hG hreg hσ j ha h
  have h1 : ((1:ℝ), j).1 ∈ Set.Ioc (0:ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hne := (hσ.2.2 (1, j) h1).1 hθ
  have := hσ.1.1
  have hae : ∀ᵐ m ∂σ (1, j), m ∈ completeDatasets G ∧ (CanSend (dataset G (1, j)) m ∧
      ∀ m', CanSend (dataset G (1, j)) m' → postMean G β m' ≤ postMean G β m) := by
    refine (ae_iff.mpr ?_).and (hσ.1.2.2.2 (1, j) (Set.Ioc_subset_Icc_self h1))
    exact hσ.2.1 (1, j) (Set.Ioc_subset_Icc_self h1)
  have hfr : ∃ᵐ m ∂σ (1, j), m ≠ dataset G (1, j) := by
    intro hall
    apply hne
    rw [ae_iff] at hall
    convert hall using 2
    ext m; simp
  obtain ⟨m, hm1, ⟨μ, hμ, k, rfl⟩, hcan, hopt⟩ := (hfr.and_eventually hae).exists
  -- the message earns the top outcome
  have hU : uhat G β j 1 ≤ postMean G β (dataset G (μ, k)) := by
    unfold uhat outcomeAt
    refine csSup_le ⟨_, _, hcan, rfl⟩ ?_
    rintro _ ⟨m', hm', rfl⟩
    exact hopt m' hm'
  have hle : ∀ d, μ * G.f k d ≤ G.f j d := fun d => by simpa [dataset] using hcan.2 d
  -- `μ < 1`
  have hμ1 : μ < 1 := by
    rcases hμ.2.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      subst h'
      have heq : G.f k = G.f j := by
        have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
          (fun d _ => by simpa using hle d)).mp (by rw [G.f_sum, G.f_sum])
        funext d; exact this d (Finset.mem_univ d)
      apply hm1
      funext d; simp [dataset, heq]
  rcases hμ.1.eq_or_lt with h0 | h0
  · -- the empty message
    subst h0
    have hc : CanSend (dataset G ((1:ℝ)/2, j)) (dataset G (0, k)) :=
      ⟨fun d => by simp [dataset], fun d => by
        simp only [dataset, zero_mul]; exact mul_nonneg (by norm_num) (G.f_nonneg j d)⟩
    have := postMean_le hσ (t := ((1:ℝ)/2, j)) ⟨by norm_num, by norm_num⟩ hc
    have h2 := h (1/2) ⟨by norm_num, by norm_num⟩
    unfold uhat at h2 ha hU
    linarith
  · have hk : a < uhat G β k μ := by
      have : postMean G β (dataset G (μ, k)) ≤ outcomeAt G β (dataset G (μ, k)) :=
        postMean_le hσ (t := (μ, k)) hμ ⟨fun d => mul_nonneg hμ.1 (G.f_nonneg k d), le_rfl⟩
      unfold uhat at ha hU ⊢
      linarith
    obtain ⟨y, hy, hay⟩ := left_approx hG hreg hσ k ⟨h0, hμ1⟩ hk
    have hyμ : y / μ ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨div_pos hy.1 h0, (div_lt_one h0).mpr hy.2⟩
    have hc : CanSend (dataset G (y / μ, j)) (dataset G (y, k)) := by
      refine ⟨fun d => mul_nonneg hy.1.le (G.f_nonneg k d), fun d => ?_⟩
      simp only [dataset]
      calc y * G.f k d = y / μ * (μ * G.f k d) := by field_simp
        _ ≤ y / μ * G.f j d := mul_le_mul_of_nonneg_left (hle d) hyμ.1.le
    have := uhat_le_of_canSend hσ (s := (y, k)) (t := (y / μ, j))
      ⟨hy.1.le, hy.2.le.trans hμ1.le⟩ ⟨hyμ.1.le, hyμ.2.le⟩ hc
    have h2 := h _ hyμ
    unfold uhat at h2 hay
    linarith

theorem uhat_continuousOn (hG : MainTextData G) (hreg : Regular G)
    (hσ : IsImitationEq_v2 G σ β) (j : Fin J) :
    ContinuousOn (uhat G β j) (Set.Ioc 0 1) := by
  intro x hx
  unfold ContinuousWithinAt
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨y, hy, hay⟩ : ∃ y ∈ Set.Ioo (0:ℝ) 1, y < x ∧ a < uhat G β j y := by
      rcases hx.2.lt_or_eq with h1 | h1
      · obtain ⟨y, hy, hay⟩ := left_approx hG hreg hσ j ⟨hx.1, h1⟩ ha
        exact ⟨y, ⟨hy.1, hy.2.trans h1⟩, hy.2, hay⟩
      · subst h1
        obtain ⟨y, hy, hay⟩ := top_approx hG hreg hσ j ha
        exact ⟨y, hy, hy.2, hay⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hay.1)] with z hz hzy
    exact hay.2.trans_le (uhat_mono hσ j hy.1.le (le_of_lt hzy) hz.2)
  · intro b hb
    rcases hx.2.lt_or_eq with h1 | h1
    · obtain ⟨y, hy, hyb⟩ := right_approx hG hreg hσ j ⟨hx.1, h1⟩ hb
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hy.1)] with z hz hzy
      exact (uhat_mono hσ j hz.1.le (le_of_lt hzy) hy.2.le).trans_lt hyb
    · subst h1
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (uhat_mono hσ j hz.1.le hz.2 le_rfl).trans_lt hb

end Cont

end CNT

open SelDisclosure in
theorem solution {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) (σ : Kernel (ℝ × Fin J) (D → ℝ))
    (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β) (j : Fin J) :
    ContinuousOn (uhat G β j) (Set.Ioc 0 1) :=
  CNT.uhat_continuousOn hG hreg hσ j
