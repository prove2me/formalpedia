-- Prove2me | solution 1 for EthierKurtz.parabolic_calderon_zygmund
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:00:37.551834+00:00
-- url     : https://prove2.me/submissions/7a51436a-414b-45d4-afcf-13ba4b3b9e76

import Mathlib
import Theorems.hex_f0.hex_1a.Thm_DbarRegularity_marcinkiewicz_interpolation

-- ===== PCZBase =====

open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

namespace EthierKurtz.PCZ

/-- closed parabolic box -/
def pbox {d : ℕ} (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {z | |z.1 - w₀.1| ≤ r ^ 2 ∧ ∀ i, |z.2 i - w₀.2 i| ≤ r}

lemma compl_pbox_two {d : ℕ} (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    {z : ℝ × EuclideanSpace ℝ (Fin d) | 4 * r ^ 2 < |z.1 - w₀.1| ∨ ∃ i, 2 * r < |z.2 i - w₀.2 i|}
      = (pbox w₀ (2 * r))ᶜ := by
  ext z
  simp only [pbox, mem_setOf_eq, mem_compl_iff, not_and_or, not_le, not_forall, mul_pow]
  norm_num

lemma isClosed_pbox {d : ℕ} (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsClosed (pbox w₀ r) := by
  have hc : ∀ i : Fin d, Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.2 i) :=
    fun i => (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have : pbox w₀ r = {z : ℝ × EuclideanSpace ℝ (Fin d) | |z.1 - w₀.1| ≤ r ^ 2} ∩
      ⋂ i, {z | |z.2 i - w₀.2 i| ≤ r} := by
    ext z; simp [pbox]
  rw [this]
  apply IsClosed.inter
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_iInter fun i => isClosed_le (((hc i).sub continuous_const).abs) continuous_const

lemma measurableSet_pbox {d : ℕ} (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (pbox w₀ r) := (isClosed_pbox w₀ r).measurableSet

lemma volume_euclid_preimage {d : ℕ} (A : Set (Fin d → ℝ)) (hA : MeasurableSet A) :
    volume ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹' A) = volume A :=
  (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hA.nullMeasurableSet

lemma pbox_eq_prod {d : ℕ} (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    pbox w₀ r = Icc (w₀.1 - r ^ 2) (w₀.1 + r ^ 2) ×ˢ
      ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
        Icc (fun i => w₀.2 i - r) (fun i => w₀.2 i + r)) := by
  ext z
  simp only [pbox, mem_setOf_eq, mem_prod, mem_Icc, mem_preimage, Pi.le_def, abs_sub_le_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨by linarith, by linarith⟩, fun i => ?_, fun i => ?_⟩
    · have := (h3 i).2; linarith
    · have := (h3 i).1; linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨by linarith, by linarith⟩, fun i => ⟨?_, ?_⟩⟩
    · have := h4 i; linarith
    · have := h3 i; linarith

lemma volume_pbox {d : ℕ} (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 ≤ r) :
    volume (pbox w₀ r) = ENNReal.ofReal (2 * r ^ 2) * ENNReal.ofReal (2 * r) ^ d := by
  rw [pbox_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    volume_euclid_preimage _ measurableSet_Icc, Real.volume_Icc_pi]
  congr 1
  · congr 1; ring
  · have : ∀ i : Fin d, ENNReal.ofReal (w₀.2 i + r - (w₀.2 i - r)) = ENNReal.ofReal (2 * r) :=
      fun i => by congr 1; ring
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]


/-! ## Half-open parabolic dyadic boxes -/

/-- time side of generation `n` -/
noncomputable def tau (L : ℝ) (n : ℕ) : ℝ := L ^ 2 / 4 ^ n
/-- space side of generation `n` -/
noncomputable def sig (L : ℝ) (n : ℕ) : ℝ := L / 2 ^ n

lemma tau_eq (L : ℝ) (n : ℕ) : tau L n = sig L n ^ 2 := by
  simp only [tau, sig, div_pow]; congr 1; rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma sig_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < sig L n := by unfold sig; positivity
lemma tau_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < tau L n := by unfold tau; positivity

lemma tau_succ (L : ℝ) (n : ℕ) : tau L n = 4 * tau L (n + 1) := by
  simp only [tau, pow_succ]; field_simp
lemma sig_succ (L : ℝ) (n : ℕ) : sig L n = 2 * sig L (n + 1) := by
  simp only [sig, pow_succ]; field_simp

/-- the index of the generation-`n` box containing `z` -/
noncomputable def key {d : ℕ} (L : ℝ) (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℤ × (Fin d → ℤ) :=
  (⌊z.1 / tau L n⌋, fun i => ⌊z.2 i / sig L n⌋)

/-- the generation-`n` box with index `j` -/
def Qb {d : ℕ} (L : ℝ) (n : ℕ) (j : ℤ × (Fin d → ℤ)) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {z | key L n z = j}

lemma measurable_key {d : ℕ} (L : ℝ) (n : ℕ) :
    Measurable (key (d := d) L n) := by
  unfold key
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_fst.div_const _).floor
  · refine measurable_pi_lambda _ fun i => ?_
    exact ((((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).comp
      measurable_snd).div_const _).floor

lemma measurableSet_Qb {d : ℕ} (L : ℝ) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    MeasurableSet (Qb L n j) :=
  measurable_key L n (measurableSet_singleton j)

/-- parent index -/
def par {d : ℕ} (j : ℤ × (Fin d → ℤ)) : ℤ × (Fin d → ℤ) := (j.1 / 4, fun i => j.2 i / 2)

lemma key_succ {d : ℕ} (L : ℝ) (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    key L n z = par (key L (n + 1) z) := by
  simp only [key, par]
  congr 1
  · have := Int.floor_div_natCast (z.1 / tau L (n + 1)) 4
    rw [tau_succ, show z.1 / (4 * tau L (n + 1)) = z.1 / tau L (n + 1) / ((4 : ℕ) : ℝ) by
      push_cast; ring, this]; norm_num
  · funext i
    have := Int.floor_div_natCast (z.2 i / sig L (n + 1)) 2
    rw [sig_succ, show z.2 i / (2 * sig L (n + 1)) = z.2 i / sig L (n + 1) / ((2 : ℕ) : ℝ) by
      push_cast; ring, this]; norm_num

lemma key_le {d : ℕ} (L : ℝ) {m n : ℕ} (hmn : m ≤ n) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    key L m z = par^[n - m] (key L n z) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [ih, key_succ, show n + 1 - m = (n - m) + 1 by omega, Function.iterate_succ_apply]

lemma mem_Qb_iff {d : ℕ} {L : ℝ} (hL : 0 < L) (n : ℕ) (j : ℤ × (Fin d → ℤ))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    z ∈ Qb L n j ↔ (j.1 * tau L n ≤ z.1 ∧ z.1 < (j.1 + 1) * tau L n) ∧
      ∀ i, j.2 i * sig L n ≤ z.2 i ∧ z.2 i < (j.2 i + 1) * sig L n := by
  have ht := tau_pos hL n
  have hs := sig_pos hL n
  simp only [Qb, key, mem_setOf_eq, Prod.ext_iff, funext_iff, Int.floor_eq_iff,
    le_div_iff₀ ht, div_lt_iff₀ ht, le_div_iff₀ hs, div_lt_iff₀ hs]

lemma Qb_eq_prod {d : ℕ} {L : ℝ} (hL : 0 < L) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    Qb L n j = Ico (j.1 * tau L n) ((j.1 + 1) * tau L n) ×ˢ
      ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
        Set.pi univ (fun i => Ico (j.2 i * sig L n) ((j.2 i + 1) * sig L n))) := by
  ext z
  rw [mem_Qb_iff hL]
  simp [mem_prod, mem_Ico]

lemma volume_Qb {d : ℕ} {L : ℝ} (hL : 0 < L) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    volume (Qb (d := d) L n j) = ENNReal.ofReal (sig L n ^ (d + 2)) := by
  rw [Qb_eq_prod hL, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    volume_euclid_preimage _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico), Real.volume_pi_Ico]
  have h1 : (j.1 + 1) * tau L n - j.1 * tau L n = sig L n ^ 2 := by rw [tau_eq]; ring
  have h2 : ∀ i : Fin d, (j.2 i + 1) * sig L n - j.2 i * sig L n = sig L n := fun i => by ring
  simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs := (sig_pos hL n).le
  rw [← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- the centre of a box -/
noncomputable def ctr {d : ℕ} (L : ℝ) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  ((j.1 + 1 / 2) * tau L n, WithLp.toLp 2 (fun i => (j.2 i + 1 / 2) * sig L n))

lemma Qb_subset_pbox {d : ℕ} {L : ℝ} (hL : 0 < L) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    Qb L n j ⊆ pbox (ctr L n j) (sig L n) := by
  intro z hz
  rw [mem_Qb_iff hL] at hz
  have ht := tau_pos hL n
  have hs := sig_pos hL n
  refine ⟨?_, fun i => ?_⟩
  · simp only [ctr]
    rw [← tau_eq, abs_le]; constructor <;> nlinarith [hz.1.1, hz.1.2]
  · simp only [ctr, PiLp.toLp_apply]
    rw [abs_le]; constructor <;> nlinarith [(hz.2 i).1, (hz.2 i).2]

lemma volume_pbox_two {d : ℕ} {L : ℝ} (hL : 0 < L) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    volume (pbox (ctr L n j) (2 * sig L n)) = 2 ^ (2 * d + 3) * volume (Qb (d := d) L n j) := by
  have hs := (sig_pos hL n).le
  rw [volume_pbox _ _ (by positivity), volume_Qb hL, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show (2 : ℝ≥0∞) ^ (2 * d + 3) = ENNReal.ofReal (2 ^ (2 * d + 3)) by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (2 : ℝ) ^ (2 * d + 3) = 4 ^ d * 8 by rw [pow_add, pow_mul]; norm_num]
  ring

lemma volume_Qb_succ {d : ℕ} {L : ℝ} (hL : 0 < L) (n : ℕ) (j j' : ℤ × (Fin d → ℤ)) :
    volume (Qb (d := d) L n j) = 2 ^ (d + 2) * volume (Qb (d := d) L (n + 1) j') := by
  have hs := (sig_pos hL (n+1)).le
  rw [volume_Qb hL, volume_Qb hL, sig_succ, show (2 : ℝ≥0∞) ^ (d + 2) = ENNReal.ofReal (2 ^ (d + 2)) by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma mem_Qb_key {d : ℕ} (L : ℝ) (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    z ∈ Qb L n (key L n z) := rfl

lemma Qb_subset_Qb {d : ℕ} (L : ℝ) {m n : ℕ} (hmn : m ≤ n) {j : ℤ × (Fin d → ℤ)}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ Qb L n j) : Qb L n j ⊆ Qb L m (key L m z) := by
  intro w hw
  simp only [Qb, mem_setOf_eq] at hz hw ⊢
  rw [key_le L hmn, key_le L hmn, hz, hw]

lemma close_of_mem_Qb {d : ℕ} {L : ℝ} (hL : 0 < L) (n : ℕ) {j : ℤ × (Fin d → ℤ)}
    {z w : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ Qb L n j) (hw : w ∈ Qb L n j) :
    |w.1 - z.1| < tau L n ∧ ∀ i, |w.2 i - z.2 i| < sig L n := by
  rw [mem_Qb_iff hL] at hz hw
  refine ⟨?_, fun i => ?_⟩
  · rw [abs_lt]; constructor <;> nlinarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
  · rw [abs_lt]; constructor <;> nlinarith [(hz.2 i).1, (hz.2 i).2, (hw.2 i).1, (hw.2 i).2]

end EthierKurtz.PCZ

-- ===== PCZSchur =====

open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

namespace EthierKurtz.PCZ

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

lemma schur_one {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {B : ℝ≥0∞}
    (hcol : ∀ w, ∫⁻ z, k z w ∂μ ≤ B) {F : α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, ∫⁻ w, k z w * F w ∂μ ∂μ ≤ B * ∫⁻ w, F w ∂μ := by
  rw [lintegral_lintegral_swap (hk.mul (hF.comp measurable_snd)).aemeasurable]
  calc ∫⁻ w, ∫⁻ z, k z w * F w ∂μ ∂μ = ∫⁻ w, (∫⁻ z, k z w ∂μ) * F w ∂μ := by
        congr 1; funext w
        exact lintegral_mul_const _ (hk.comp (measurable_id.prodMk measurable_const))
    _ ≤ ∫⁻ w, B * F w ∂μ := lintegral_mono fun w => mul_le_mul_left (hcol w) _
    _ = B * ∫⁻ w, F w ∂μ := lintegral_const_mul _ hF

lemma schur_pointwise {k : α → ℝ≥0∞} (hk : Measurable k) {B : ℝ≥0∞}
    (hrow : ∫⁻ w, k w ∂μ ≤ B) {F : α → ℝ≥0∞} (hF : Measurable F) {q : ℝ} (hq : 1 < q) :
    (∫⁻ w, k w * F w ∂μ) ^ q ≤ B ^ (q - 1) * ∫⁻ w, k w * F w ^ q ∂μ := by
  set ν := μ.withDensity k
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have h1 : ∫⁻ w, k w * F w ∂μ = ∫⁻ w, F w * 1 ∂ν := by
    simp only [mul_one, ν]; rw [lintegral_withDensity_eq_lintegral_mul _ hk hF]; rfl
  have h2 : ∫⁻ w, k w * F w ^ q ∂μ = ∫⁻ w, F w ^ q ∂ν := by
    simp only [ν]; rw [lintegral_withDensity_eq_lintegral_mul _ hk (hF.pow_const q)]; rfl
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hF.aemeasurable aemeasurable_const
    (g := fun _ => (1 : ℝ≥0∞))
  simp only [Pi.mul_apply, ENNReal.one_rpow, lintegral_one] at hH
  have hνB : ν univ ≤ B := by
    simp only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hrow
  have hq0 : 0 < q := by linarith
  rw [h1, h2]
  calc (∫⁻ w, F w * 1 ∂ν) ^ q
      ≤ ((∫⁻ w, F w ^ q ∂ν) ^ (1 / q) * ν univ ^ (1 / (q / (q - 1)))) ^ q :=
        ENNReal.rpow_le_rpow hH hq0.le
    _ = (∫⁻ w, F w ^ q ∂ν) * ν univ ^ (q - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 1
        · rw [one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        · congr 1
          have : q - 1 ≠ 0 := by linarith
          field_simp
    _ ≤ (∫⁻ w, F w ^ q ∂ν) * B ^ (q - 1) := by
        gcongr
    _ = B ^ (q - 1) * ∫⁻ w, F w ^ q ∂ν := mul_comm _ _

lemma schur_q {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {B : ℝ≥0∞}
    (hrow : ∀ z, ∫⁻ w, k z w ∂μ ≤ B) (hcol : ∀ w, ∫⁻ z, k z w ∂μ ≤ B)
    {F : α → ℝ≥0∞} (hF : Measurable F) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ z, (∫⁻ w, k z w * F w ∂μ) ^ q ∂μ ≤ B ^ q * ∫⁻ w, F w ^ q ∂μ := by
  rcases hq.eq_or_lt with rfl | hq
  · simp only [ENNReal.rpow_one]; exact schur_one hk hcol hF
  have hkz : ∀ z, Measurable (k z) := fun z => hk.comp (measurable_const.prodMk measurable_id)
  calc ∫⁻ z, (∫⁻ w, k z w * F w ∂μ) ^ q ∂μ
      ≤ ∫⁻ z, B ^ (q - 1) * ∫⁻ w, k z w * F w ^ q ∂μ ∂μ :=
        lintegral_mono fun z => schur_pointwise (hkz z) (hrow z) hF hq
    _ = B ^ (q - 1) * ∫⁻ z, ∫⁻ w, k z w * F w ^ q ∂μ ∂μ := by
        rw [lintegral_const_mul]
        exact (hk.mul ((hF.pow_const q).comp measurable_snd)).lintegral_prod_right'
    _ ≤ B ^ (q - 1) * (B * ∫⁻ w, F w ^ q ∂μ) := by
        gcongr; exact schur_one hk hcol (hF.pow_const q)
    _ = B ^ q * ∫⁻ w, F w ^ q ∂μ := by
        rw [← mul_assoc]; congr 1
        rcases eq_or_ne B 0 with hB | hB
        · subst hB; rw [ENNReal.zero_rpow_of_pos (by linarith), ENNReal.zero_rpow_of_pos (by linarith)]
          simp
        rcases eq_or_ne B ⊤ with hBt | hBt
        · subst hBt; rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_rpow_of_pos (by linarith)]
          simp
        conv_rhs => rw [show q = (q - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ hB hBt, ENNReal.rpow_one]

end EthierKurtz.PCZ

-- ===== PCZCZ =====

open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

namespace EthierKurtz.PCZ

variable {d : ℕ}

local notation "Z" => ℝ × EuclideanSpace ℝ (Fin d)

noncomputable def avgA (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (n : ℕ)
    (j : ℤ × (Fin d → ℤ)) : ℝ :=
  (∫ z in Qb L n j, |f z|) / (volume (Qb (d := d) L n j)).toReal

noncomputable def cvalA (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (n : ℕ)
    (j : ℤ × (Fin d → ℤ)) : ℝ :=
  (∫ z in Qb L n j, f z) / (volume (Qb (d := d) L n j)).toReal

def Sset (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L α : ℝ) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {z | key L n z = j ∧ α < avgA f L n j ∧ ∀ m < n, avgA f L m (key L m z) ≤ α}

def Om (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L α : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {z | ∃ n, α < avgA f L n (key L n z)}

def levP (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L α : ℝ) (n : ℕ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : Prop :=
  α < avgA f L n (key L n z) ∨ ∀ m, avgA f L m (key L m z) ≤ α

lemma levP_ex (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L α : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∃ n, levP f L α n z := by
  by_cases h : ∃ n, α < avgA f L n (key L n z)
  · obtain ⟨n, hn⟩ := h; exact ⟨n, Or.inl hn⟩
  · push_neg at h; exact ⟨0, Or.inr h⟩

open Classical in
noncomputable def lev (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L α : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℕ :=
  Nat.find (levP_ex f L α z)

open Classical in
noncomputable def gfun (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L α : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  if z ∈ Om f L α then cvalA f L (lev f L α z) (key L (lev f L α z) z) else f z

variable {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {L α : ℝ}

lemma measurable_avg_key (n : ℕ) : Measurable (fun z : Z => avgA f L n (key L n z)) :=
  (measurable_of_countable (avgA f L n)).comp (measurable_key L n)

lemma measurable_cval_key (n : ℕ) : Measurable (fun z : Z => cvalA f L n (key L n z)) :=
  (measurable_of_countable (cvalA f L n)).comp (measurable_key L n)

lemma measurableSet_Om : MeasurableSet (Om f L α) := by
  have : Om f L α = ⋃ n, {z : Z | α < avgA f L n (key L n z)} := by ext z; simp [Om]
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (measurable_avg_key n)

lemma measurableSet_Sset (n : ℕ) (j : ℤ × (Fin d → ℤ)) : MeasurableSet (Sset f L α n j) := by
  have : Sset f L α n j = {z : Z | key L n z = j} ∩ {_z : Z | α < avgA f L n j} ∩
      ⋂ m, {z : Z | m < n → avgA f L m (key L m z) ≤ α} := by
    ext z; simp [Sset, and_assoc]
  rw [this]
  refine ((measurable_key L n (measurableSet_singleton j)).inter (MeasurableSet.const _)).inter
    (MeasurableSet.iInter fun m => ?_)
  by_cases hm : m < n
  · simp only [hm, true_implies]
    exact measurableSet_le (measurable_avg_key m) measurable_const
  · simp [hm]

lemma measurable_lev : Measurable (lev f L α) := by
  classical
  refine measurable_find (levP_ex f L α) fun k => ?_
  have : {z : Z | levP f L α k z} = {z | α < avgA f L k (key L k z)} ∪
      ⋂ m, {z | avgA f L m (key L m z) ≤ α} := by ext z; simp [levP]
  rw [this]
  exact (measurableSet_lt measurable_const (measurable_avg_key k)).union
    (MeasurableSet.iInter fun m => measurableSet_le (measurable_avg_key m) measurable_const)

lemma measurable_gfun (hf : Measurable f) : Measurable (gfun f L α) := by
  classical
  unfold gfun
  refine Measurable.ite measurableSet_Om ?_ hf
  exact Measurable.find (p := fun n z => levP f L α n z) (fun n => measurable_cval_key n)
    (fun k => by
      have : {z : Z | levP f L α k z} = {z | α < avgA f L k (key L k z)} ∪
          ⋂ m, {z | avgA f L m (key L m z) ≤ α} := by ext z; simp [levP]
      rw [this]
      exact (measurableSet_lt measurable_const (measurable_avg_key k)).union
        (MeasurableSet.iInter fun m => measurableSet_le (measurable_avg_key m) measurable_const))
    (levP_ex f L α)

lemma Sset_disjoint :
    Pairwise (Function.onFun Disjoint fun i : ℕ × (ℤ × (Fin d → ℤ)) => Sset f L α i.1 i.2) := by
  rintro ⟨n, j⟩ ⟨n', j'⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro z ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  simp only at h1 h2 h3 h1' h2' h3'
  rcases lt_trichotomy n n' with h | rfl | h
  · have := h3' n h; rw [h1] at this; linarith
  · exact hne (by rw [← h1, ← h1'])
  · have := h3 n' h; rw [h1'] at this; linarith

lemma Om_eq_iUnion : Om f L α = ⋃ i : ℕ × (ℤ × (Fin d → ℤ)), Sset f L α i.1 i.2 := by
  classical
  ext z
  simp only [Om, mem_setOf_eq, mem_iUnion]
  constructor
  · intro h
    refine ⟨(Nat.find h, key L (Nat.find h) z), rfl, Nat.find_spec h, fun m hm => ?_⟩
    exact not_lt.1 (Nat.find_min h hm)
  · rintro ⟨⟨n, j⟩, h1, h2, _⟩
    exact ⟨n, by simp only at h1; rw [h1]; exact h2⟩

lemma Sset_eq_Qb {n : ℕ} {j : ℤ × (Fin d → ℤ)} {z : Z} (hz : z ∈ Sset f L α n j) :
    Sset f L α n j = Qb L n j := by
  ext w
  constructor
  · exact fun hw => hw.1
  · intro hw
    have hzQ : z ∈ Qb L n j := hz.1
    refine ⟨hw, hz.2.1, fun m hm => ?_⟩
    have hsub := Qb_subset_Qb L hm.le hzQ hw
    simp only [Qb, mem_setOf_eq] at hsub
    rw [hsub]; exact hz.2.2 m hm

lemma mem_Om_of_mem_Sset {n : ℕ} {j : ℤ × (Fin d → ℤ)} {z : Z} (hz : z ∈ Sset f L α n j) :
    z ∈ Om f L α := by
  rw [Om_eq_iUnion]; exact mem_iUnion.2 ⟨(n, j), hz⟩

lemma lev_of_mem_Sset {n : ℕ} {j : ℤ × (Fin d → ℤ)} {z : Z} (hz : z ∈ Sset f L α n j) :
    lev f L α z = n := by
  classical
  unfold lev
  rw [Nat.find_eq_iff]
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨Or.inl (by rw [h1]; exact h2), fun m hm => ?_⟩
  rintro (h | h)
  · linarith [h3 m hm]
  · have := h n; rw [h1] at this; linarith

lemma gfun_of_mem_Sset {n : ℕ} {j : ℤ × (Fin d → ℤ)} {z : Z} (hz : z ∈ Sset f L α n j) :
    gfun f L α z = cvalA f L n j := by
  classical
  unfold gfun
  rw [if_pos (mem_Om_of_mem_Sset hz), lev_of_mem_Sset hz, hz.1]

lemma gfun_of_not_mem {z : Z} (hz : z ∉ Om f L α) : gfun f L α z = f z := by
  classical
  unfold gfun; rw [if_neg hz]

lemma vol_Qb_toReal (hL : 0 < L) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    (volume (Qb (d := d) L n j)).toReal = sig L n ^ (d + 2) := by
  rw [volume_Qb hL, ENNReal.toReal_ofReal (by have := sig_pos hL n; positivity)]

lemma avg0_le (hL : 0 < L) (hfi : Integrable f) (hLα : ∫ z, |f z| ≤ α * L ^ (d + 2))
    (j : ℤ × (Fin d → ℤ)) : avgA f L 0 j ≤ α := by
  unfold avgA
  rw [vol_Qb_toReal hL, div_le_iff₀ (by have := sig_pos hL 0; positivity)]
  have hs : sig L 0 = L := by simp [sig]
  rw [hs]
  exact (setIntegral_le_integral hfi.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans hLα

lemma avg_Sset_le (hL : 0 < L) (hfi : Integrable f) (hLα : ∫ z, |f z| ≤ α * L ^ (d + 2))
    {n : ℕ} {j : ℤ × (Fin d → ℤ)} {z : Z} (hz : z ∈ Sset f L α n j) :
    avgA f L n j ≤ 2 ^ (d + 2) * α := by
  rcases n with _ | m
  · exact absurd (avg0_le hL hfi hLα j) (not_le.2 hz.2.1)
  have hpar := hz.2.2 m (Nat.lt_succ_self m)
  have hzQ : z ∈ Qb L (m + 1) j := hz.1
  have hsub := Qb_subset_Qb L (Nat.le_succ m) hzQ
  have hI : (∫ w in Qb L (m + 1) j, |f w|) ≤ ∫ w in Qb L m (key L m z), |f w| :=
    setIntegral_mono_set hfi.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)
  unfold avgA at hpar ⊢
  have h0 := sig_pos hL (m + 1)
  have h0' := sig_pos hL m
  rw [vol_Qb_toReal hL] at hpar ⊢
  rw [div_le_iff₀ (pow_pos h0' _)] at hpar
  rw [div_le_iff₀ (pow_pos h0 _)]
  rw [sig_succ, mul_pow] at hpar
  have : (2 : ℝ) ^ (d + 2) * α * sig L (m + 1) ^ (d + 2) =
      α * (2 ^ (d + 2) * sig L (m + 1) ^ (d + 2)) := by ring
  rw [this]; linarith

lemma abs_cval_le (hL : 0 < L) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    |cvalA f L n j| ≤ avgA f L n j := by
  unfold cvalA avgA
  have hp := pow_pos (sig_pos hL n) (d + 2)
  rw [vol_Qb_toReal hL, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs hp.le

lemma tendsto_sig (L : ℝ) : Tendsto (sig L) atTop (𝓝 0) := by
  unfold sig
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

lemma dist_lt_of_close {z w : Z} {σ δ : ℝ} (hσ : 0 < σ) (h1 : |w.1 - z.1| < σ ^ 2)
    (h2 : ∀ i, |w.2 i - z.2 i| < σ) (hσ1 : σ < 1) (hδ : (d + 1) * σ < δ) : dist w z < δ := by
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · rw [Real.dist_eq]
    have : σ ^ 2 < σ := by nlinarith
    have : σ ≤ (d + 1) * σ := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    linarith
  · rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i, dist (w.2 i) (z.2 i) ^ 2 ≤ ((d + 1) * σ) ^ 2 := by
      calc ∑ i, dist (w.2 i) (z.2 i) ^ 2 ≤ ∑ _i : Fin d, σ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.dist_eq]
            have := h2 i
            have h0 := abs_nonneg (w.2 i - z.2 i)
            nlinarith
        _ = d * σ ^ 2 := by simp
        _ ≤ ((d + 1) * σ) ^ 2 := by
            have : (d : ℝ) ≤ (d + 1) ^ 2 := by nlinarith
            nlinarith [sq_nonneg σ]
    calc Real.sqrt (∑ i, dist (w.2 i) (z.2 i) ^ 2) ≤ Real.sqrt (((d + 1) * σ) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = (d + 1) * σ := Real.sqrt_sq (by positivity)
      _ < δ := hδ

lemma abs_le_of_not_mem_Om (hL : 0 < L) (hfc : Continuous f) (hfi : Integrable f) {z : Z}
    (hz : z ∉ Om f L α) : |f z| ≤ α := by
  by_contra hcon
  push_neg at hcon
  set ε := (|f z| - α) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hca : ContinuousAt (fun w => |f w|) z := (continuous_abs.comp hfc).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hca.eventually (lt_mem_nhds (show |f z| - ε < |f z| by linarith)))
  have hη : 0 < min 1 (δ / (2 * (d + 1))) := lt_min one_pos (by positivity)
  obtain ⟨n, hn⟩ := ((tendsto_sig L).eventually (gt_mem_nhds hη)).exists
  have hs := sig_pos hL n
  have hn1 : sig L n < 1 := lt_of_lt_of_le hn (min_le_left _ _)
  have hn2 : (d + 1) * sig L n < δ := by
    have := lt_of_lt_of_le hn (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  set Q := Qb (d := d) L n (key L n z)
  have hlow : ∀ w ∈ Q, |f z| - ε ≤ |f w| := by
    intro w hw
    obtain ⟨h1, h2⟩ := close_of_mem_Qb hL n (mem_Qb_key L n z) hw
    rw [tau_eq] at h1
    exact (hball (dist_lt_of_close hs h1 h2 hn1 hn2)).le
  have hint : (|f z| - ε) * sig L n ^ (d + 2) ≤ ∫ w in Q, |f w| := by
    have hQfin : volume Q < ⊤ := by rw [volume_Qb hL]; exact ENNReal.ofReal_lt_top
    have := setIntegral_mono_on (integrableOn_const hQfin.ne) hfi.abs.integrableOn
      (measurableSet_Qb L n _) hlow
    rw [setIntegral_const, smul_eq_mul, measureReal_def, vol_Qb_toReal hL] at this
    linarith
  have hav : avgA f L n (key L n z) ≤ α := by
    by_contra h; exact hz ⟨n, not_le.1 h⟩
  unfold avgA at hav
  rw [vol_Qb_toReal hL, div_le_iff₀ (pow_pos hs _)] at hav
  have : α < |f z| - ε := by rw [hε]; linarith
  nlinarith [pow_pos hs (d + 2)]

lemma abs_gfun_le (hL : 0 < L) (hα : 0 < α) (hfc : Continuous f) (hfi : Integrable f)
    (hLα : ∫ z, |f z| ≤ α * L ^ (d + 2)) (z : Z) : |gfun f L α z| ≤ 2 ^ (d + 2) * α := by
  by_cases hz : z ∈ Om f L α
  · rw [Om_eq_iUnion, mem_iUnion] at hz
    obtain ⟨⟨n, j⟩, hz⟩ := hz
    rw [gfun_of_mem_Sset hz]
    exact (abs_cval_le hL n j).trans (avg_Sset_le hL hfi hLα hz)
  · rw [gfun_of_not_mem hz]
    have := abs_le_of_not_mem_Om hL hfc hfi hz
    have h1 : (1 : ℝ) ≤ 2 ^ (d + 2) := one_le_pow₀ (by norm_num)
    nlinarith

lemma vol_Sset_le (hL : 0 < L) (hα : 0 < α) (hfi : Integrable f) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    ENNReal.ofReal α * volume (Sset f L α n j) ≤ ∫⁻ w in Sset f L α n j, ‖f w‖ₑ := by
  rcases (Sset f L α n j).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  have hS := Sset_eq_Qb hz
  have hav := hz.2.1
  have hp := pow_pos (sig_pos hL n) (d + 2)
  unfold avgA at hav
  rw [vol_Qb_toReal hL, lt_div_iff₀ hp] at hav
  rw [hS, volume_Qb hL, ← ENNReal.ofReal_mul hα.le,
    ← ofReal_integral_norm_eq_lintegral_enorm hfi.integrableOn]
  apply ENNReal.ofReal_le_ofReal
  simp only [Real.norm_eq_abs]
  exact hav.le

lemma setLIntegral_gfun_Sset_le (hL : 0 < L) (hfi : Integrable f) (n : ℕ)
    (j : ℤ × (Fin d → ℤ)) :
    ∫⁻ w in Sset f L α n j, ‖gfun f L α w‖ₑ ≤ ∫⁻ w in Sset f L α n j, ‖f w‖ₑ := by
  rcases (Sset f L α n j).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  have hS := Sset_eq_Qb hz
  have hcongr : ∫⁻ w in Sset f L α n j, ‖gfun f L α w‖ₑ =
      ∫⁻ _w in Sset f L α n j, ‖cvalA f L n j‖ₑ :=
    setLIntegral_congr_fun (measurableSet_Sset n j) fun w hw => by rw [gfun_of_mem_Sset hw]
  rw [hcongr, setLIntegral_const, hS, volume_Qb hL,
    ← ofReal_integral_norm_eq_lintegral_enorm hfi.integrableOn]
  have hp := pow_pos (sig_pos hL n) (d + 2)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Real.norm_eq_abs]
  unfold cvalA
  rw [vol_Qb_toReal hL, abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']
  exact abs_integral_le_integral_abs

lemma lintegral_gfun_le (hL : 0 < L) (hf : Measurable f) (hfi : Integrable f) :
    ∫⁻ w, ‖gfun f L α w‖ₑ ≤ ∫⁻ w, ‖f w‖ₑ := by
  have hOm : MeasurableSet (Om f L α) := measurableSet_Om
  have hdis := Sset_disjoint (f := f) (L := L) (α := α)
  have hms : ∀ i : ℕ × (ℤ × (Fin d → ℤ)), MeasurableSet (Sset f L α i.1 i.2) :=
    fun i => measurableSet_Sset i.1 i.2
  have e1 := lintegral_add_compl (μ := volume) (fun w => ‖gfun f L α w‖ₑ) hOm
  have e2 := lintegral_add_compl (μ := volume) (fun w => ‖f w‖ₑ) hOm
  have h1 : ∫⁻ w in Om f L α, ‖gfun f L α w‖ₑ ≤ ∫⁻ w in Om f L α, ‖f w‖ₑ := by
    rw [Om_eq_iUnion, lintegral_iUnion hms hdis, lintegral_iUnion hms hdis]
    exact ENNReal.tsum_le_tsum fun i => setLIntegral_gfun_Sset_le hL hfi i.1 i.2
  have h2 : ∫⁻ w in (Om f L α)ᶜ, ‖gfun f L α w‖ₑ = ∫⁻ w in (Om f L α)ᶜ, ‖f w‖ₑ :=
    setLIntegral_congr_fun hOm.compl fun w hw => by rw [gfun_of_not_mem hw]
  rw [← e1, ← e2, h2]
  exact add_le_add_left h1 _

lemma integral_sub_gfun_Sset (hL : 0 < L) (hfi : Integrable f) (n : ℕ) (j : ℤ × (Fin d → ℤ)) :
    ∫ w in Sset f L α n j, (f w - gfun f L α w) = 0 := by
  rcases (Sset f L α n j).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  have hcongr : ∫ w in Sset f L α n j, (f w - gfun f L α w) =
      ∫ w in Sset f L α n j, (f w - cvalA f L n j) :=
    setIntegral_congr_fun (measurableSet_Sset n j) fun w hw => by rw [gfun_of_mem_Sset hw]
  have hS := Sset_eq_Qb hz
  have hQfin : volume (Qb (d := d) L n j) < ⊤ := by rw [volume_Qb hL]; exact ENNReal.ofReal_lt_top
  rw [hcongr, hS, integral_sub hfi.integrableOn (integrableOn_const hQfin.ne), setIntegral_const,
    smul_eq_mul, measureReal_def]
  unfold cvalA
  have hp := pow_pos (sig_pos hL n) (d + 2)
  rw [vol_Qb_toReal hL, mul_div_cancel₀ _ hp.ne', sub_self]

lemma tsum_vol_Sset_le (hL : 0 < L) (hα : 0 < α) (hfi : Integrable f) :
    ENNReal.ofReal α * ∑' i : ℕ × (ℤ × (Fin d → ℤ)), volume (Sset f L α i.1 i.2) ≤
      ∫⁻ w, ‖f w‖ₑ := by
  have hms : ∀ i : ℕ × (ℤ × (Fin d → ℤ)), MeasurableSet (Sset f L α i.1 i.2) :=
    fun i => measurableSet_Sset i.1 i.2
  have hdis := Sset_disjoint (f := f) (L := L) (α := α)
  have h1 : ∫⁻ w in ⋃ i : ℕ × (ℤ × (Fin d → ℤ)), Sset f L α i.1 i.2, ‖f w‖ₑ =
      ∑' i : ℕ × (ℤ × (Fin d → ℤ)), ∫⁻ w in Sset f L α i.1 i.2, ‖f w‖ₑ :=
    lintegral_iUnion hms hdis _
  have h2 : ∫⁻ w in ⋃ i : ℕ × (ℤ × (Fin d → ℤ)), Sset f L α i.1 i.2, ‖f w‖ₑ ≤ ∫⁻ w, ‖f w‖ₑ :=
    setLIntegral_le_lintegral _ _
  have h3 : ∀ i : ℕ × (ℤ × (Fin d → ℤ)), ENNReal.ofReal α * volume (Sset f L α i.1 i.2) ≤
      ∫⁻ w in Sset f L α i.1 i.2, ‖f w‖ₑ := fun i => vol_Sset_le hL hα hfi i.1 i.2
  have h4 := ENNReal.tsum_le_tsum h3
  rw [ENNReal.tsum_mul_left] at h4
  rw [← h1] at h4
  exact h4.trans h2

end EthierKurtz.PCZ

-- ===== PCZWeak =====

open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

namespace EthierKurtz.PCZ

variable {d : ℕ}

local notation "Z" => ℝ × EuclideanSpace ℝ (Fin d)

lemma measurable_T {K : Z → Z → ℝ} (hK : Measurable (Function.uncurry K)) {h : Z → ℝ}
    (hh : Measurable h) : Measurable (fun z => ∫ w, K z w * h w) := by
  have : Measurable (fun p : Z × Z => K p.1 p.2 * h p.2) := hK.mul (hh.comp measurable_snd)
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma ae_integrable_mul {K : Z → Z → ℝ} (hK : Measurable (Function.uncurry K)) {B₀ : ℝ≥0∞}
    (hB₀ : B₀ ≠ ⊤) (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) {h : Z → ℝ} (hh : Measurable h)
    (hi : Integrable h) : ∀ᵐ z, Integrable (fun w => K z w * h w) := by
  have hk : Measurable (Function.uncurry fun z w => ‖K z w‖ₑ) := hK.enorm
  have hS := schur_one (μ := volume) hk hcol hh.enorm
  have hfin : ∫⁻ z, ∫⁻ w, ‖K z w‖ₑ * ‖h w‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hB₀ hi.2.ne) hS
  have hmeas : Measurable (fun z => ∫⁻ w, ‖K z w‖ₑ * ‖h w‖ₑ) :=
    (hk.mul (hh.enorm.comp measurable_snd)).lintegral_prod_right'
  filter_upwards [ae_lt_top hmeas hfin] with z hz
  refine ⟨(hK.comp (measurable_const.prodMk measurable_id) |>.mul hh).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simpa [enorm_mul] using hz

/-- the good-part estimate -/
lemma good_part {K : Z → Z → ℝ} (hK : Measurable (Function.uncurry K)) {B₂ : ℝ≥0}
    (hL2 : ∀ f : Z → ℝ, MemLp f 2 volume →
      eLpNorm (fun z => ∫ w, K z w * f w) 2 volume ≤ B₂ * eLpNorm f 2 volume)
    {g : Z → ℝ} (hg : Measurable g) {β : ℝ} (hβ : 0 ≤ β) (hgb : ∀ z, |g z| ≤ β)
    (hgi : Integrable g) {α : ℝ} (hα : 0 < α) :
    ENNReal.ofReal α * volume {z | ENNReal.ofReal (α / 2) < ‖∫ w, K z w * g w‖ₑ} ≤
      ENNReal.ofReal (4 * β / α) * (B₂ : ℝ≥0∞) ^ 2 * ∫⁻ z, ‖g z‖ₑ := by
  have hsq : ∀ z, ‖g z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal β * ‖g z‖ₑ := by
    intro z
    rw [ENNReal.rpow_two, sq, Real.enorm_eq_ofReal_abs]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hgb z)) (zero_le)
  have hg2 : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
    refine Integrable.mono' (hgi.abs.const_mul β) (hg.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (hgb z) (abs_nonneg _)
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hcheb := mul_meas_ge_le_pow_eLpNorm' (μ := volume) h2 h2t
    (measurable_T hK hg).aestronglyMeasurable (ENNReal.ofReal (α / 2))
  have hL := hL2 g hg2
  have hnorm : eLpNorm g 2 volume ^ (2 : ℝ) = ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm h2 h2t, ← ENNReal.rpow_mul]
    norm_num
  have hpow : eLpNorm (fun z => ∫ w, K z w * g w) 2 volume ^ (2 : ℝ) ≤
      (B₂ : ℝ≥0∞) ^ 2 * (ENNReal.ofReal β * ∫⁻ z, ‖g z‖ₑ) := by
    calc eLpNorm (fun z => ∫ w, K z w * g w) 2 volume ^ (2 : ℝ)
        ≤ ((B₂ : ℝ≥0∞) * eLpNorm g 2 volume) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hL (by norm_num)
      _ = (B₂ : ℝ≥0∞) ^ 2 * ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hnorm, ENNReal.rpow_two]
      _ ≤ (B₂ : ℝ≥0∞) ^ 2 * (ENNReal.ofReal β * ∫⁻ z, ‖g z‖ₑ) := by
          gcongr
          calc ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ≤ ∫⁻ z, ENNReal.ofReal β * ‖g z‖ₑ := lintegral_mono hsq
            _ = ENNReal.ofReal β * ∫⁻ z, ‖g z‖ₑ := lintegral_const_mul _ hg.enorm
  simp only [ENNReal.toReal_ofNat] at hcheb
  have hsub : {z | ENNReal.ofReal (α / 2) < ‖∫ w, K z w * g w‖ₑ} ⊆
      {z | ENNReal.ofReal (α / 2) ≤ ‖∫ w, K z w * g w‖ₑ} := by
    intro z hz; simp only [mem_setOf_eq] at hz ⊢; exact hz.le
  have hα' : ENNReal.ofReal α = ENNReal.ofReal (4 / α) * ENNReal.ofReal (α / 2) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  calc ENNReal.ofReal α * volume {z | ENNReal.ofReal (α / 2) < ‖∫ w, K z w * g w‖ₑ}
      ≤ ENNReal.ofReal (4 / α) * (ENNReal.ofReal (α / 2) ^ (2 : ℝ) *
          volume {z | ENNReal.ofReal (α / 2) ≤ ‖∫ w, K z w * g w‖ₑ}) := by
        rw [hα', mul_assoc]; gcongr
    _ ≤ ENNReal.ofReal (4 / α) * ((B₂ : ℝ≥0∞) ^ 2 * (ENNReal.ofReal β * ∫⁻ z, ‖g z‖ₑ)) := by
        exact mul_le_mul_of_nonneg_left (hcheb.trans hpow) zero_le
    _ = ENNReal.ofReal (4 * β / α) * (B₂ : ℝ≥0∞) ^ 2 * ∫⁻ z, ‖g z‖ₑ := by
        rw [show 4 * β / α = 4 / α * β by ring, ENNReal.ofReal_mul (by positivity)]
        ring


variable {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {L α : ℝ}

/-- the enlarged boxes -/
def Pst (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L α : ℝ) (i : ℕ × (ℤ × (Fin d → ℤ))) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {z | (Sset f L α i.1 i.2).Nonempty ∧ z ∈ pbox (ctr L i.1 i.2) (2 * sig L i.1)}

def Ostar (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (L α : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) := ⋃ i, Pst f L α i

lemma measurableSet_Pst (i : ℕ × (ℤ × (Fin d → ℤ))) : MeasurableSet (Pst f L α i) := by
  by_cases h : (Sset f L α i.1 i.2).Nonempty
  · have : Pst f L α i = pbox (ctr L i.1 i.2) (2 * sig L i.1) := by ext z; simp [Pst, h]
    rw [this]; exact measurableSet_pbox _ _
  · have : Pst f L α i = ∅ := by ext z; simp [Pst, h]
    rw [this]; exact MeasurableSet.empty

lemma measurableSet_Ostar : MeasurableSet (Ostar f L α) :=
  MeasurableSet.iUnion fun i => measurableSet_Pst i

lemma vol_Pst_le (hL : 0 < L) (i : ℕ × (ℤ × (Fin d → ℤ))) :
    volume (Pst f L α i) ≤ 2 ^ (2 * d + 3) * volume (Sset f L α i.1 i.2) := by
  by_cases h : (Sset f L α i.1 i.2).Nonempty
  · have : Pst f L α i = pbox (ctr L i.1 i.2) (2 * sig L i.1) := by ext z; simp [Pst, h]
    obtain ⟨z, hz⟩ := h
    rw [this, Sset_eq_Qb hz, volume_pbox_two hL]
  · have : Pst f L α i = ∅ := by ext z; simp [Pst, h]
    rw [this]; simp

lemma vol_Ostar_le (hL : 0 < L) (hα : 0 < α) (hfi : Integrable f) :
    ENNReal.ofReal α * volume (Ostar f L α) ≤ 2 ^ (2 * d + 3) * ∫⁻ w, ‖f w‖ₑ := by
  calc ENNReal.ofReal α * volume (Ostar f L α)
      ≤ ENNReal.ofReal α * ∑' i, volume (Pst f L α i) := by
        gcongr; exact measure_iUnion_le _
    _ ≤ ENNReal.ofReal α * ∑' i : ℕ × (ℤ × (Fin d → ℤ)),
          2 ^ (2 * d + 3) * volume (Sset f L α i.1 i.2) := by
        exact mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum fun i => vol_Pst_le hL i) zero_le
    _ = 2 ^ (2 * d + 3) * (ENNReal.ofReal α *
          ∑' i : ℕ × (ℤ × (Fin d → ℤ)), volume (Sset f L α i.1 i.2)) := by
        rw [ENNReal.tsum_mul_left]; ring
    _ ≤ 2 ^ (2 * d + 3) * ∫⁻ w, ‖f w‖ₑ := by
        gcongr; exact tsum_vol_Sset_le hL hα hfi

lemma integrable_gfun (hL : 0 < L) (hf : Measurable f) (hfi : Integrable f) :
    Integrable (gfun f L α) :=
  ⟨(measurable_gfun hf).aestronglyMeasurable,
    (lintegral_gfun_le hL hf hfi).trans_lt hfi.2⟩

lemma bad_pointwise {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 < L) (hf : Measurable f) (hfi : Integrable f)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) (hz : Integrable (fun w => K z w * (f w - gfun f L α w))) :
    ‖∫ w, K z w * (f w - gfun f L α w)‖ₑ ≤
      ∑' i : ℕ × (ℤ × (Fin d → ℤ)), ∫⁻ w in Sset f L α i.1 i.2,
        ‖K z w - K z (ctr L i.1 i.2)‖ₑ * ‖f w - gfun f L α w‖ₑ := by
  set b := fun w => f w - gfun f L α w with hb
  have hbi : Integrable b := hfi.sub (integrable_gfun hL hf hfi)
  have hms : ∀ i : ℕ × (ℤ × (Fin d → ℤ)), MeasurableSet (Sset f L α i.1 i.2) :=
    fun i => measurableSet_Sset i.1 i.2
  have hdis := Sset_disjoint (f := f) (L := L) (α := α)
  have hzero : ∀ w ∉ Om f L α, K z w * b w = 0 := by
    intro w hw; simp [hb, gfun_of_not_mem hw]
  have h1 : ∫ w, K z w * b w = ∫ w in Om f L α, K z w * b w :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have h2 : ∫ w in Om f L α, K z w * b w =
      ∑' i : ℕ × (ℤ × (Fin d → ℤ)), ∫ w in Sset f L α i.1 i.2, K z w * b w := by
    rw [Om_eq_iUnion]
    exact integral_iUnion hms hdis hz.integrableOn
  have h3 : ∀ i : ℕ × (ℤ × (Fin d → ℤ)), ∫ w in Sset f L α i.1 i.2, K z w * b w =
      ∫ w in Sset f L α i.1 i.2, (K z w - K z (ctr L i.1 i.2)) * b w := by
    intro i
    have hc : ∫ w in Sset f L α i.1 i.2, K z (ctr L i.1 i.2) * b w = 0 := by
      rw [integral_const_mul, integral_sub_gfun_Sset hL hfi, mul_zero]
    simp_rw [sub_mul]
    rw [integral_sub hz.integrableOn (hbi.const_mul _).integrableOn, hc, sub_zero]
  rw [h1, h2]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i => ?_)
  rw [h3 i]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1; funext w; rw [enorm_mul]


lemma bad_integral {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K)) {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ⊤)
    (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) {B₁ : ℝ≥0}
    (hH : ∀ (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → ∀ w ∈ pbox w₀ r,
      ∫⁻ z in (pbox w₀ (2 * r))ᶜ, ‖K z w - K z w₀‖ₑ ≤ B₁)
    (hL : 0 < L) (hf : Measurable f) (hfi : Integrable f) :
    ∫⁻ z in (Ostar f L α)ᶜ, ‖∫ w, K z w * (f w - gfun f L α w)‖ₑ ≤
      B₁ * ∫⁻ w, ‖f w - gfun f L α w‖ₑ := by
  set b := fun w => f w - gfun f L α w with hb
  have hbm : Measurable b := hf.sub (measurable_gfun hf)
  have hbi : Integrable b := hfi.sub (integrable_gfun hL hf hfi)
  have hms : ∀ i : ℕ × (ℤ × (Fin d → ℤ)), MeasurableSet (Sset f L α i.1 i.2) :=
    fun i => measurableSet_Sset i.1 i.2
  have hdis := Sset_disjoint (f := f) (L := L) (α := α)
  set G : ℕ × (ℤ × (Fin d → ℤ)) → ℝ × EuclideanSpace ℝ (Fin d) →
      ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun i z w => ‖K z w - K z (ctr L i.1 i.2)‖ₑ * ‖b w‖ₑ with hG
  have hGm : ∀ i, Measurable (Function.uncurry (G i)) := by
    intro i
    have h1 : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) =>
        K p.1 (ctr L i.1 i.2)) := hK.comp (measurable_fst.prodMk measurable_const)
    exact ((hK.sub h1).enorm).mul (hbm.enorm.comp measurable_snd)
  have step1 : ∫⁻ z in (Ostar f L α)ᶜ, ‖∫ w, K z w * b w‖ₑ ≤
      ∫⁻ z in (Ostar f L α)ᶜ, ∑' i, ∫⁻ w in Sset f L α i.1 i.2, G i z w := by
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_integrable_mul hK hB₀ hcol hbm hbi] with z hz
    exact bad_pointwise hL hf hfi z hz
  have step2 : ∫⁻ z in (Ostar f L α)ᶜ, ∑' i, ∫⁻ w in Sset f L α i.1 i.2, G i z w =
      ∑' i, ∫⁻ z in (Ostar f L α)ᶜ, ∫⁻ w in Sset f L α i.1 i.2, G i z w :=
    lintegral_tsum fun i => ((hGm i).lintegral_prod_right'
      (ν := volume.restrict (Sset f L α i.1 i.2))).aemeasurable
  have step3 : ∀ i : ℕ × (ℤ × (Fin d → ℤ)),
      ∫⁻ z in (Ostar f L α)ᶜ, ∫⁻ w in Sset f L α i.1 i.2, G i z w ≤
        B₁ * ∫⁻ w in Sset f L α i.1 i.2, ‖b w‖ₑ := by
    intro i
    rw [lintegral_lintegral_swap (hGm i).aemeasurable]
    have hin : ∀ w, ∫⁻ z in (Ostar f L α)ᶜ, G i z w =
        (∫⁻ z in (Ostar f L α)ᶜ, ‖K z w - K z (ctr L i.1 i.2)‖ₑ) * ‖b w‖ₑ := by
      intro w
      exact lintegral_mul_const _ ((hK.comp (measurable_id.prodMk measurable_const)).sub
        (hK.comp (measurable_id.prodMk measurable_const))).enorm
    simp_rw [hin]
    rw [← lintegral_const_mul _ hbm.enorm]
    refine setLIntegral_mono' (hms i) fun w hw => ?_
    obtain hS := Sset_eq_Qb hw
    have hwp : w ∈ pbox (ctr L i.1 i.2) (sig L i.1) := by
      have : w ∈ Qb L i.1 i.2 := hS ▸ hw
      exact Qb_subset_pbox hL i.1 i.2 this
    have hsub : (Ostar f L α)ᶜ ⊆ (pbox (ctr L i.1 i.2) (2 * sig L i.1))ᶜ := by
      intro z hz hzp
      exact hz (mem_iUnion.2 ⟨i, ⟨⟨w, hw⟩, hzp⟩⟩)
    gcongr
    exact (lintegral_mono_set hsub).trans (hH _ _ (sig_pos hL i.1) w hwp)
  have h1 := lintegral_iUnion (μ := volume) hms hdis (fun w => ‖b w‖ₑ)
  have h2 := setLIntegral_le_lintegral (μ := volume)
    (⋃ i : ℕ × (ℤ × (Fin d → ℤ)), Sset f L α i.1 i.2) (fun w => ‖b w‖ₑ)
  rw [h1] at h2
  calc ∫⁻ z in (Ostar f L α)ᶜ, ‖∫ w, K z w * b w‖ₑ
      ≤ ∑' i, ∫⁻ z in (Ostar f L α)ᶜ, ∫⁻ w in Sset f L α i.1 i.2, G i z w := step1.trans_eq step2
    _ ≤ ∑' i : ℕ × (ℤ × (Fin d → ℤ)), B₁ * ∫⁻ w in Sset f L α i.1 i.2, ‖b w‖ₑ :=
        ENNReal.tsum_le_tsum step3
    _ = B₁ * ∑' i : ℕ × (ℤ × (Fin d → ℤ)), ∫⁻ w in Sset f L α i.1 i.2, ‖b w‖ₑ :=
        ENNReal.tsum_mul_left
    _ ≤ B₁ * ∫⁻ w, ‖b w‖ₑ := mul_le_mul_of_nonneg_left h2 zero_le


/-- weak type (1,1) for continuous compactly supported functions -/
theorem weak_cc {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K)) {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ⊤)
    (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) {B₁ B₂ : ℝ≥0}
    (hH : ∀ (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → ∀ w ∈ pbox w₀ r,
      ∫⁻ z in (pbox w₀ (2 * r))ᶜ, ‖K z w - K z w₀‖ₑ ≤ B₁)
    (hL2 : ∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
      eLpNorm (fun z => ∫ w, K z w * f w) 2 volume ≤ B₂ * eLpNorm f 2 volume)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (α : ℝ) (hα : 0 < α) :
    ENNReal.ofReal α * volume {z | ENNReal.ofReal α < ‖∫ w, K z w * f w‖ₑ} ≤
      (ENNReal.ofReal (4 * 2 ^ (d + 2)) * (B₂ : ℝ≥0∞) ^ 2 + 2 ^ (2 * d + 3) + 4 * B₁) *
        ∫⁻ w, ‖f w‖ₑ := by
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hfs
  have hf : Measurable f := hfc.measurable
  set I := ∫⁻ w, ‖f w‖ₑ with hI
  set A := ∫ z, |f z| with hA
  set L := max 1 (A / α) with hLdef
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := by linarith
  have hLα : A ≤ α * L ^ (d + 2) := by
    have h1 : A / α ≤ L := le_max_right _ _
    have h2 : L ≤ L ^ (d + 2) := le_self_pow₀ hL1 (by omega)
    rw [div_le_iff₀ hα] at h1
    nlinarith
  set g := gfun f L α with hg
  set b := fun w => f w - g w with hb
  have hgm : Measurable g := measurable_gfun hf
  have hgi : Integrable g := integrable_gfun hL hf hfi
  have hbm : Measurable b := hf.sub hgm
  have hbi : Integrable b := hfi.sub hgi
  set β := (2 : ℝ) ^ (d + 2) * α with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hgb : ∀ z, |g z| ≤ β := abs_gfun_le hL hα hfc hfi hLα
  have hgI : ∫⁻ w, ‖g w‖ₑ ≤ I := lintegral_gfun_le hL hf hfi
  have hbI : ∫⁻ w, ‖b w‖ₑ ≤ 2 * I := by
    calc ∫⁻ w, ‖b w‖ₑ ≤ ∫⁻ w, (‖f w‖ₑ + ‖g w‖ₑ) := lintegral_mono fun w => enorm_sub_le
      _ = I + ∫⁻ w, ‖g w‖ₑ := lintegral_add_left hf.enorm _
      _ ≤ I + I := by gcongr
      _ = 2 * I := by ring
  -- splitting
  set E1 := {z | ENNReal.ofReal (α / 2) < ‖∫ w, K z w * g w‖ₑ}
  set E2 := {z | ENNReal.ofReal (α / 2) ≤ ‖∫ w, K z w * b w‖ₑ}
  set O := Ostar f L α
  have hsplit : ∀ᵐ z ∂volume, z ∈ {z | ENNReal.ofReal α < ‖∫ w, K z w * f w‖ₑ} →
      z ∈ (E1 ∪ O ∪ (E2 ∩ Oᶜ) : Set (ℝ × EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [ae_integrable_mul hK hB₀ hcol hgm hgi, ae_integrable_mul hK hB₀ hcol hbm hbi]
      with z hzg hzb hz
    have heq : ∫ w, K z w * f w = (∫ w, K z w * g w) + ∫ w, K z w * b w := by
      have hfun : (fun w => K z w * f w) = fun w => K z w * g w + K z w * b w := by
        funext w; simp only [hb]; ring
      rw [hfun]; exact integral_add hzg hzb
    have hz' : ENNReal.ofReal α < ‖∫ w, K z w * f w‖ₑ := hz
    rw [heq] at hz'
    by_contra hcon
    simp only [mem_union, mem_inter_iff, mem_compl_iff, not_or, not_and, not_not, E1, E2,
      mem_setOf_eq, not_lt, not_le] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have h4 : ‖∫ w, K z w * b w‖ₑ ≤ ENNReal.ofReal (α / 2) := by
      by_contra h; exact h2 (h3 (not_le.1 h).le)
    have : ‖(∫ w, K z w * g w) + ∫ w, K z w * b w‖ₑ ≤ ENNReal.ofReal α := by
      calc _ ≤ ‖∫ w, K z w * g w‖ₑ + ‖∫ w, K z w * b w‖ₑ := enorm_add_le _ _
        _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add h1 h4
        _ = ENNReal.ofReal α := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    exact absurd hz' (not_lt.2 this)
  -- the three estimates
  have hE1 : ENNReal.ofReal α * volume E1 ≤ ENNReal.ofReal (4 * 2 ^ (d + 2)) * (B₂ : ℝ≥0∞) ^ 2 * I := by
    have := good_part hK hL2 hgm hβ0 hgb hgi hα
    refine this.trans ?_
    have hβα : 4 * β / α = 4 * 2 ^ (d + 2) := by rw [hβ]; field_simp
    rw [hβα]; gcongr
  have hO : ENNReal.ofReal α * volume O ≤ 2 ^ (2 * d + 3) * I := vol_Ostar_le hL hα hfi
  have hE2 : ENNReal.ofReal α * volume (E2 ∩ Oᶜ) ≤ 4 * B₁ * I := by
    have hmeasO : MeasurableSet Oᶜ := measurableSet_Ostar.compl
    have hTbm : Measurable (fun z => ‖∫ w, K z w * b w‖ₑ) := (measurable_T hK hbm).enorm
    have hM := mul_meas_ge_le_lintegral₀ (μ := volume.restrict Oᶜ) hTbm.aemeasurable
      (ENNReal.ofReal (α / 2))
    rw [Measure.restrict_apply' hmeasO] at hM
    have hbad := bad_integral (L := L) (α := α) hK hB₀ hcol hH hL hf hfi
    have hα2 : ENNReal.ofReal α = 2 * ENNReal.ofReal (α / 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    calc ENNReal.ofReal α * volume (E2 ∩ Oᶜ)
        = 2 * (ENNReal.ofReal (α / 2) * volume (E2 ∩ Oᶜ)) := by rw [hα2]; ring
      _ ≤ 2 * ∫⁻ z in Oᶜ, ‖∫ w, K z w * b w‖ₑ := by gcongr
      _ ≤ 2 * (B₁ * ∫⁻ w, ‖b w‖ₑ) := by gcongr
      _ ≤ 2 * (B₁ * (2 * I)) := by gcongr
      _ = 4 * B₁ * I := by ring
  calc ENNReal.ofReal α * volume {z | ENNReal.ofReal α < ‖∫ w, K z w * f w‖ₑ}
      ≤ ENNReal.ofReal α * volume (E1 ∪ O ∪ (E2 ∩ Oᶜ)) := by
        refine mul_le_mul_of_nonneg_left (measure_mono_ae ?_) zero_le
        filter_upwards [hsplit] with z hz
        exact hz
    _ ≤ ENNReal.ofReal α * (volume E1 + volume O + volume (E2 ∩ Oᶜ)) := by
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ = ENNReal.ofReal α * volume E1 + ENNReal.ofReal α * volume O +
          ENNReal.ofReal α * volume (E2 ∩ Oᶜ) := by ring
    _ ≤ ENNReal.ofReal (4 * 2 ^ (d + 2)) * (B₂ : ℝ≥0∞) ^ 2 * I + 2 ^ (2 * d + 3) * I +
          4 * B₁ * I := by gcongr
    _ = _ := by ring

end EthierKurtz.PCZ

-- ===== PCZL1 =====

open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

namespace EthierKurtz.PCZ

variable {d : ℕ}


lemma lintegral_T_le {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K)) {B₀ : ℝ≥0∞}
    (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : Measurable h) : ∫⁻ z, ‖∫ w, K z w * h w‖ₑ ≤ B₀ * ∫⁻ w, ‖h w‖ₑ := by
  calc ∫⁻ z, ‖∫ w, K z w * h w‖ₑ ≤ ∫⁻ z, ∫⁻ w, ‖K z w‖ₑ * ‖h w‖ₑ := by
        refine lintegral_mono fun z => (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        congr 1; funext w; rw [enorm_mul]
    _ ≤ B₀ * ∫⁻ w, ‖h w‖ₑ := schur_one (μ := volume) (k := fun z w => ‖K z w‖ₑ) hK.enorm hcol
        hh.enorm


/-- weak type (1,1) on `L¹`, real valued -/
theorem weak_L1 {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K)) {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ⊤)
    (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) {B₁ B₂ : ℝ≥0}
    (hH : ∀ (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → ∀ w ∈ pbox w₀ r,
      ∫⁻ z in (pbox w₀ (2 * r))ᶜ, ‖K z w - K z w₀‖ₑ ≤ B₁)
    (hL2 : ∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
      eLpNorm (fun z => ∫ w, K z w * f w) 2 volume ≤ B₂ * eLpNorm f 2 volume)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hf : Measurable f) (hfi : Integrable f)
    (α : ℝ) (hα : 0 < α) :
    ENNReal.ofReal α * volume {z | ENNReal.ofReal α < ‖∫ w, K z w * f w‖ₑ} ≤
      2 * (ENNReal.ofReal (4 * 2 ^ (d + 2)) * (B₂ : ℝ≥0∞) ^ 2 + 2 ^ (2 * d + 3) + 4 * B₁) *
        ∫⁻ w, ‖f w‖ₑ := by
  set Cw : ℝ≥0∞ := ENNReal.ofReal (4 * 2 ^ (d + 2)) * (B₂ : ℝ≥0∞) ^ 2 + 2 ^ (2 * d + 3) + 4 * B₁
  set I := ∫⁻ w, ‖f w‖ₑ
  have hI : I ≠ ⊤ := hfi.2.ne
  have hCw : Cw ≠ ⊤ := by
    simp only [Cw]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.coe_ne_top), ENNReal.pow_ne_top (by norm_num)⟩,
      ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top⟩
  have key : ∀ η : ℝ≥0∞, η ≠ 0 →
      ENNReal.ofReal α * volume {z | ENNReal.ofReal α < ‖∫ w, K z w * f w‖ₑ} ≤
        2 * Cw * (I + η) + 2 * B₀ * η := by
    intro η hη
    obtain ⟨φ, hφs, hφη, hφc, hφi⟩ := hfi.exists_hasCompactSupport_lintegral_sub_le hη
    have hφm : Measurable φ := hφc.measurable
    have hgm : Measurable (fun w => f w - φ w) := hf.sub hφm
    have hgi : Integrable (fun w => f w - φ w) := hfi.sub hφi
    have hsplit : ∀ᵐ z ∂volume, z ∈ {z | ENNReal.ofReal α < ‖∫ w, K z w * f w‖ₑ} →
        z ∈ ({z | ENNReal.ofReal (α / 2) < ‖∫ w, K z w * φ w‖ₑ} ∪
          {z | ENNReal.ofReal (α / 2) ≤ ‖∫ w, K z w * (f w - φ w)‖ₑ} :
            Set (ℝ × EuclideanSpace ℝ (Fin d))) := by
      filter_upwards [ae_integrable_mul hK hB₀ hcol hφm hφi,
        ae_integrable_mul hK hB₀ hcol hgm hgi] with z h1 h2 hz
      have heq : ∫ w, K z w * f w = (∫ w, K z w * φ w) + ∫ w, K z w * (f w - φ w) := by
        have hfun : (fun w => K z w * f w) = fun w => K z w * φ w + K z w * (f w - φ w) := by
          funext w; ring
        rw [hfun]; exact integral_add h1 h2
      have hz' : ENNReal.ofReal α < ‖∫ w, K z w * f w‖ₑ := hz
      rw [heq] at hz'
      by_contra hcon
      simp only [mem_union, mem_setOf_eq, not_or, not_lt, not_le] at hcon
      have : ‖(∫ w, K z w * φ w) + ∫ w, K z w * (f w - φ w)‖ₑ ≤ ENNReal.ofReal α := by
        calc _ ≤ ‖∫ w, K z w * φ w‖ₑ + ‖∫ w, K z w * (f w - φ w)‖ₑ := enorm_add_le _ _
          _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add hcon.1 hcon.2.le
          _ = ENNReal.ofReal α := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      exact absurd hz' (not_lt.2 this)
    have hA := weak_cc hK hB₀ hcol hH hL2 φ hφc hφs (α / 2) (by positivity)
    have hTm : Measurable (fun z => ‖∫ w, K z w * (f w - φ w)‖ₑ) := (measurable_T hK hgm).enorm
    have hB := mul_meas_ge_le_lintegral₀ (μ := volume) hTm.aemeasurable (ENNReal.ofReal (α / 2))
    have hS := lintegral_T_le hK hcol hgm
    have hφI : ∫⁻ w, ‖φ w‖ₑ ≤ I + η := by
      calc ∫⁻ w, ‖φ w‖ₑ ≤ ∫⁻ w, (‖f w‖ₑ + ‖f w - φ w‖ₑ) := by
            refine lintegral_mono fun w => ?_
            calc ‖φ w‖ₑ = ‖f w - (f w - φ w)‖ₑ := by ring_nf
              _ ≤ ‖f w‖ₑ + ‖f w - φ w‖ₑ := enorm_sub_le
        _ = I + ∫⁻ w, ‖f w - φ w‖ₑ := lintegral_add_left hf.enorm _
        _ ≤ I + η := by gcongr
    have hα2 : ENNReal.ofReal α = 2 * ENNReal.ofReal (α / 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    calc ENNReal.ofReal α * volume {z | ENNReal.ofReal α < ‖∫ w, K z w * f w‖ₑ}
        ≤ ENNReal.ofReal α * (volume {z | ENNReal.ofReal (α / 2) < ‖∫ w, K z w * φ w‖ₑ} +
            volume {z | ENNReal.ofReal (α / 2) ≤ ‖∫ w, K z w * (f w - φ w)‖ₑ}) := by
          refine mul_le_mul_of_nonneg_left ((measure_mono_ae ?_).trans (measure_union_le _ _)) zero_le
          filter_upwards [hsplit] with z hz; exact hz
      _ = 2 * (ENNReal.ofReal (α / 2) * volume {z | ENNReal.ofReal (α / 2) < ‖∫ w, K z w * φ w‖ₑ}) +
          2 * (ENNReal.ofReal (α / 2) *
            volume {z | ENNReal.ofReal (α / 2) ≤ ‖∫ w, K z w * (f w - φ w)‖ₑ}) := by
          rw [hα2]; ring
      _ ≤ 2 * (Cw * ∫⁻ w, ‖φ w‖ₑ) + 2 * (B₀ * ∫⁻ w, ‖f w - φ w‖ₑ) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hA zero_le)
            (mul_le_mul_of_nonneg_left (hB.trans hS) zero_le)
      _ ≤ 2 * (Cw * (I + η)) + 2 * (B₀ * η) := by gcongr
      _ = 2 * Cw * (I + η) + 2 * B₀ * η := by ring
  -- let η → 0
  have hlim : Tendsto (fun n : ℕ => 2 * Cw * (I + (n + 1 : ℝ≥0∞)⁻¹) + 2 * B₀ * (n + 1 : ℝ≥0∞)⁻¹)
      atTop (𝓝 (2 * Cw * (I + 0) + 2 * B₀ * 0)) := by
    have h0 : Tendsto (fun n : ℕ => (n + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero
      exact this.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by simp
    refine Tendsto.add ?_ ?_
    · exact ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h0)
        (Or.inr (ENNReal.mul_ne_top (by norm_num) hCw))
    · exact ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.mul_ne_top (by norm_num) hB₀))
  simp only [add_zero, mul_zero] at hlim
  exact ge_of_tendsto' hlim fun n => key _ (by simp)

end EthierKurtz.PCZ

-- ===== PCZMarc =====

open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

namespace EthierKurtz.PCZ

variable {d : ℕ}

section Zlemmas

variable {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hK : Measurable (Function.uncurry K)) {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ⊤)

include hK in
lemma T_congr {g g' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : g =ᵐ[volume] g') (z) :
    ∫ w, K z w * g w = ∫ w, K z w * g' w :=
  integral_congr_ae (h.mono fun w hw => by simp only [hw])

include hK in
lemma aesm_T {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun z => ∫ w, K z w * g w) volume := by
  have : (fun z => ∫ w, K z w * g w) = fun z => ∫ w, K z w * hg.mk g w := by
    funext z; exact T_congr hK hg.ae_eq_mk z
  rw [this]
  exact (measurable_T hK hg.measurable_mk).aestronglyMeasurable

include hK hB₀ in
lemma ae_integrable_L1 (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g) : ∀ᵐ z, Integrable (fun w => K z w * g w) := by
  have hm := hg.aestronglyMeasurable
  filter_upwards [ae_integrable_mul hK hB₀ hcol hm.measurable_mk
    (hg.congr hm.ae_eq_mk)] with z hz
  exact hz.congr (hm.ae_eq_mk.mono fun w hw => by simp only [hw])

include hK hB₀ in
lemma ae_integrable_L2 (hrow : ∀ z, ∫⁻ w, ‖K z w‖ₑ ≤ B₀) (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    ∀ᵐ z, Integrable (fun w => K z w * g w) := by
  set g' := hg.1.mk g
  have hg'm : Measurable g' := hg.1.measurable_mk
  have hk : Measurable (Function.uncurry fun z w => ‖K z w‖ₑ) := hK.enorm
  have hS := schur_q (μ := volume) hk hrow hcol hg'm.enorm (q := 2) (by norm_num)
  have hfin2 : ∫⁻ w, ‖g' w‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have h2 := (hg.ae_eq hg.1.ae_eq_mk).2
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at h2
    simp only [ENNReal.toReal_ofNat] at h2
    intro htop; rw [htop] at h2; simp at h2
  have hfin : ∫⁻ z, (∫⁻ w, ‖K z w‖ₑ * ‖g' w‖ₑ) ^ (2 : ℝ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB₀)
      hfin2) hS
  have hmeas : Measurable (fun z => (∫⁻ w, ‖K z w‖ₑ * ‖g' w‖ₑ) ^ (2 : ℝ)) :=
    ((hk.mul (hg'm.enorm.comp measurable_snd)).lintegral_prod_right').pow_const _
  filter_upwards [ae_lt_top hmeas hfin] with z hz
  have hz' : ∫⁻ w, ‖K z w‖ₑ * ‖g' w‖ₑ < ⊤ := by
    by_contra h; rw [not_lt, top_le_iff] at h; rw [h] at hz; simp at hz
  refine ⟨(hK.comp (measurable_const.prodMk measurable_id) |>.aestronglyMeasurable.mul hg.1), ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ w, ‖K z w * g w‖ₑ = ∫⁻ w, ‖K z w‖ₑ * ‖g' w‖ₑ := by
        refine lintegral_congr_ae (hg.1.ae_eq_mk.mono fun w hw => ?_)
        simp only [enorm_mul, hw]; rfl
    _ < ⊤ := hz'

end Zlemmas

noncomputable def eqv (d : ℕ) : EuclideanSpace ℝ (Fin (d+1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin d) :=
  (MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ))))

lemma eqv_mp (d : ℕ) : MeasurePreserving (eqv d) := by
  unfold eqv
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).symm

lemma enorm_ofReal_C (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
  simp [enorm_eq_nnnorm, Complex.nnnorm_real]

lemma enorm_re_le (z : ℂ) : ‖z.re‖ₑ ≤ ‖z‖ₑ := by
  simp only [enorm_eq_nnnorm]
  exact_mod_cast (show ‖z.re‖₊ ≤ ‖z‖₊ from Complex.abs_re_le_norm z)

section transport

/-- pulled back real part -/
noncomputable def gF (F : EuclideanSpace ℝ (Fin (d+1)) → ℂ) :
    ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun w => (F ((eqv d).symm w)).re

lemma gF_add (F G : EuclideanSpace ℝ (Fin (d+1)) → ℂ) : gF (F + G) = gF F + gF G := by
  funext w; simp [gF]

lemma aesm_gF {F : EuclideanSpace ℝ (Fin (d+1)) → ℂ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (gF F) volume :=
  Complex.continuous_re.comp_aestronglyMeasurable
    (hF.comp_measurePreserving (eqv_mp d).symm)

lemma memLp_gF {F : EuclideanSpace ℝ (Fin (d+1)) → ℂ} {q : ℝ≥0∞} (hF : MemLp F q volume) :
    MemLp (gF F) q volume :=
  (hF.comp_measurePreserving (eqv_mp d).symm).of_le (aesm_gF hF.1)
    (Eventually.of_forall fun w => by
      simp only [gF, Function.comp_apply, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)

lemma eLpNorm_gF_le {F : EuclideanSpace ℝ (Fin (d+1)) → ℂ} {q : ℝ≥0∞}
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm (gF F) q volume ≤ eLpNorm F q volume := by
  calc eLpNorm (gF F) q volume ≤ eLpNorm (F ∘ (eqv d).symm) q volume :=
        eLpNorm_mono_enorm fun w => enorm_re_le _
    _ = eLpNorm F q volume := eLpNorm_comp_measurePreserving hF (eqv_mp d).symm

variable {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}

/-- transported operator -/
noncomputable def Tp (K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin (d+1)) → ℂ) : EuclideanSpace ℝ (Fin (d+1)) → ℂ :=
  fun x => ((∫ w, K (eqv d x) w * gF F w : ℝ) : ℂ)

lemma set_Tp (F : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (a : ℝ≥0∞) :
    volume {x | a < ‖Tp K F x‖ₑ} = volume {z | a < ‖∫ w, K z w * gF F w‖ₑ} := by
  have : {x | a < ‖Tp K F x‖ₑ} = (eqv d) ⁻¹' {z | a < ‖∫ w, K z w * gF F w‖ₑ} := by
    ext x; simp [Tp, enorm_ofReal_C]
  rw [this, (eqv_mp d).measure_preimage_equiv]

end transport

/-- `L^p` bound for `1 < p < 2` via Marcinkiewicz. -/
theorem lp_small (d : ℕ) (p : ℝ) (hp : 1 < p) (hp2 : p < 2) (B₁ B₂ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry K) → ∀ B₀ : ℝ≥0∞, B₀ ≠ ⊤ →
      (∀ z, ∫⁻ w, ‖K z w‖ₑ ≤ B₀) → (∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) →
      (∀ (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → ∀ w ∈ pbox w₀ r,
        ∫⁻ z in (pbox w₀ (2 * r))ᶜ, ‖K z w - K z w₀‖ₑ ≤ B₁) →
      (∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
        eLpNorm (fun z => ∫ w, K z w * f w) 2 volume ≤ B₂ * eLpNorm f 2 volume) →
      ∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (fun z => ∫ w, K z w * f w) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  set Cw : ℝ≥0∞ := 2 * (ENNReal.ofReal (4 * 2 ^ (d + 2)) * (B₂ : ℝ≥0∞) ^ 2 + 2 ^ (2 * d + 3)
    + 4 * B₁) with hCwdef
  have hCw : Cw ≠ ⊤ := by
    simp only [Cw]
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top),
        ENNReal.pow_ne_top (by norm_num)⟩, ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top⟩)
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hp
  have hp2' : ENNReal.ofReal p < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hp2
  obtain ⟨A, hA⟩ := DbarRegularity.marcinkiewicz_interpolation 2 (ENNReal.ofReal p)
    (by norm_num) hp1 hp2' Cw.toNNReal B₂
  refine ⟨A, fun K hK B₀ hB₀ hrow hcol hH hL2 f hf => ?_⟩
  have he := eqv_mp d
  -- decomposable functions
  have hdec : ∀ F : EuclideanSpace ℝ (Fin (d+1)) → ℂ,
      (∃ f₁ f₂, MemLp f₁ 1 volume ∧ MemLp f₂ 2 volume ∧ F = f₁ + f₂) →
      AEStronglyMeasurable F volume ∧ ∀ᵐ z, Integrable (fun w => K z w * gF F w) := by
    rintro F ⟨f₁, f₂, h1, h2, rfl⟩
    refine ⟨h1.1.add h2.1, ?_⟩
    have i1 := ae_integrable_L1 hK hB₀ hcol (memLp_one_iff_integrable.1 (memLp_gF h1))
    have i2 := ae_integrable_L2 hK hB₀ hrow hcol (memLp_gF h2)
    filter_upwards [i1, i2] with z hz1 hz2
    have : (fun w => K z w * gF (f₁ + f₂) w) =
        (fun w => K z w * gF f₁ w) + (fun w => K z w * gF f₂ w) := by
      funext w; simp only [gF_add, Pi.add_apply]; ring
    rw [this]; exact hz1.add hz2
  have hmeas : ∀ F : EuclideanSpace ℝ (Fin (d+1)) → ℂ, AEStronglyMeasurable F volume →
      AEStronglyMeasurable (Tp K F) volume := fun F hF =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((aesm_T hK (aesm_gF hF)).comp_measurePreserving he)
  have key := hA (d + 1) (Tp K)
    (fun F hF => hmeas F (hdec F hF).1)
    (fun F G hF hG => by
      have hFG : ∀ᵐ z, (∫ w, K z w * gF (F + G) w) =
          (∫ w, K z w * gF F w) + ∫ w, K z w * gF G w := by
        filter_upwards [(hdec F hF).2, (hdec G hG).2] with z h1 h2
        rw [← integral_add h1 h2]
        congr 1; funext w; simp only [gF_add, Pi.add_apply]; ring
      filter_upwards [he.quasiMeasurePreserving.ae hFG] with x hx
      simp only [Tp, hx, Complex.ofReal_add]
      exact norm_add_le _ _)
    (fun F hF α hα => by
      rw [set_Tp]
      have hg := memLp_one_iff_integrable.1 (memLp_gF hF)
      set g' := hg.1.mk (gF F)
      have hg'm : Measurable g' := hg.1.measurable_mk
      have hg'i : Integrable g' := hg.congr hg.1.ae_eq_mk
      have hα' : (0 : ℝ) < (α : ℝ) := hα
      have hw := weak_L1 hK hB₀ hcol hH hL2 g' hg'm hg'i α hα'
      have hset : {z | (α : ℝ≥0∞) < ‖∫ w, K z w * gF F w‖ₑ} =
          {z | ENNReal.ofReal α < ‖∫ w, K z w * g' w‖ₑ} := by
        ext z; simp only [mem_setOf_eq, ENNReal.ofReal_coe_nnreal, T_congr hK hg.1.ae_eq_mk z]; rfl
      rw [hset]
      have hI : ∫⁻ w, ‖g' w‖ₑ ≤ eLpNorm F 1 volume := by
        have heq : ∫⁻ w, ‖g' w‖ₑ = ∫⁻ w, ‖gF F w‖ₑ :=
          lintegral_congr_ae (hg.1.ae_eq_mk.mono fun w hw => by simp only []; rw [hw])
        rw [heq, ← eLpNorm_one_eq_lintegral_enorm]
        exact eLpNorm_gF_le hF.1
      have hpos : (α : ℝ≥0∞) ≠ 0 := by simpa using hα.ne'
      rw [ENNReal.coe_toNNReal hCw, ENNReal.div_eq_inv_mul, mul_assoc]
      rw [ENNReal.ofReal_coe_nnreal] at hw ⊢
      set V := volume {z | (α : ℝ≥0∞) < ‖∫ w, K z w * g' w‖ₑ}
      calc V = (α : ℝ≥0∞)⁻¹ * ((α : ℝ≥0∞) * V) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.coe_ne_top, one_mul]
        _ ≤ (α : ℝ≥0∞)⁻¹ * (Cw * eLpNorm F 1 volume) := by
            exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hI zero_le)) zero_le
)
    (fun _ F hF α hα => by
      rw [set_Tp]
      have hg := memLp_gF hF
      have hT := hL2 _ hg
      have hpos : (α : ℝ≥0∞) ≠ 0 := by simpa using hα.ne'
      simp only [ENNReal.toReal_ofNat]
      calc volume {z | (α : ℝ≥0∞) < ‖∫ w, K z w * gF F w‖ₑ}
          ≤ volume {z | (α : ℝ≥0∞) ≤ ‖∫ w, K z w * gF F w‖ₑ} :=
            measure_mono fun z hz => by simp only [mem_setOf_eq] at hz ⊢; exact le_of_lt hz
        _ ≤ (α : ℝ≥0∞)⁻¹ ^ (2 : ℝ) * eLpNorm (fun z => ∫ w, K z w * gF F w) 2 volume ^ (2 : ℝ) := by
            have := meas_ge_le_mul_pow_eLpNorm_enorm volume (p := 2) two_ne_zero
              ENNReal.ofNat_ne_top (aesm_T hK hg.1) hpos (fun h => absurd h ENNReal.coe_ne_top)
            simpa using this
        _ ≤ (α : ℝ≥0∞)⁻¹ ^ (2 : ℝ) * ((B₂ : ℝ≥0∞) * eLpNorm F 2 volume) ^ (2 : ℝ) := by
            gcongr
            exact hT.trans (mul_le_mul_of_nonneg_left (eLpNorm_gF_le hF.1) zero_le)
        _ = ((B₂ : ℝ≥0∞) / α * eLpNorm F 2 volume) ^ (2 : ℝ) := by
            rw [ENNReal.div_eq_inv_mul]; simp only [ENNReal.rpow_two]; ring)
    (fun h => absurd h (by norm_num))
    (fun x => (f (eqv d x) : ℂ))
    ((hf.comp_measurePreserving he).of_le
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hf.1.comp_measurePreserving he))
      (Eventually.of_forall fun x => by simp))
  have hgF : gF (fun x => (f (eqv d x) : ℂ)) = f := by
    funext w; simp [gF]
  have h1 : eLpNorm (Tp K (fun x => (f (eqv d x) : ℂ))) (ENNReal.ofReal p) volume =
      eLpNorm (fun z => ∫ w, K z w * f w) (ENNReal.ofReal p) volume := by
    rw [← eLpNorm_comp_measurePreserving (aesm_T hK hf.1) he]
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun x => ?_)
    simp [Tp, hgF]
  have h2 : eLpNorm (fun x => (f (eqv d x) : ℂ)) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal p) volume := by
    rw [← eLpNorm_comp_measurePreserving hf.1 he]
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun x => ?_)
    simp
  rw [← h1, ← h2]
  exact key

end EthierKurtz.PCZ

-- ===== PCZDual =====

open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

namespace EthierKurtz.PCZ

variable {d : ℕ}

lemma phi_mul (x p : ℝ) (hp : 1 < p) : x * (x * |x| ^ (p - 2)) = |x| ^ p := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have ha : 0 < |x| := abs_pos.2 hx
  rw [← mul_assoc, ← abs_mul_abs_self x]
  rw [show ((|x| * |x|) : ℝ) = |x| ^ (2 : ℝ) by rw [Real.rpow_two, sq]]
  rw [← Real.rpow_add ha]; ring_nf

lemma phi_abs (x p q : ℝ) (hpq : p.HolderConjugate q) :
    |x * |x| ^ (p - 2)| ^ q = |x| ^ p := by
  have hp := hpq.lt
  have hq := hpq.symm.lt
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (by linarith : q ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
  have ha : 0 < |x| := abs_pos.2 hx
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ha.le _)]
  rw [show |x| * |x| ^ (p - 2) = |x| ^ (p - 1) by
    rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ha, Real.rpow_one]]
  rw [← Real.rpow_mul ha.le, hpq.sub_one_mul_conj]


/-- Duality: an `L^q` bound for the adjoint gives an `L^p` bound for the operator. -/
theorem dual_bound {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable (Function.uncurry K)) {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ⊤)
    (hrow : ∀ z, ∫⁻ w, ‖K z w‖ₑ ≤ B₀) (hcol : ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀)
    {p q : ℝ} (hpq : p.HolderConjugate q) (C : ℝ≥0)
    (hadj : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp φ (ENNReal.ofReal q) volume →
      eLpNorm (fun w => ∫ z, K z w * φ z) (ENNReal.ofReal q) volume ≤
        C * eLpNorm φ (ENNReal.ofReal q) volume)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (fun z => ∫ w, K z w * f w) (ENNReal.ofReal p) volume ≤
      C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp := hpq.lt
  have hq := hpq.symm.lt
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  wlog hfm : Measurable f generalizing f
  · obtain ⟨g, hgs, hfg⟩ := hf.1
    have h := this g (hf.ae_eq hfg) hgs.measurable
    have e1 : (fun z => ∫ w, K z w * f w) = fun z => ∫ w, K z w * g w :=
      funext fun z => T_congr hK hfg z
    rw [e1, eLpNorm_congr_ae hfg]; exact h
  have hp0' : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hq0' : ENNReal.ofReal q ≠ 0 := by simp; linarith
  have hnorm : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      eLpNorm g (ENNReal.ofReal p) volume = (∫⁻ z, ‖g z‖ₑ ^ p) ^ (1 / p) := fun g => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
  have hnormq : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      eLpNorm g (ENNReal.ofReal q) volume = (∫⁻ z, ‖g z‖ₑ ^ q) ^ (1 / q) := fun g => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le]
  set u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => ∫ w, K z w * f w with hu_def
  have hum : Measurable u := measurable_T hK hfm
  set Iu := ∫⁻ z, ‖u z‖ₑ ^ p with hIu_def
  set S : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z => ∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ
  have hk : Measurable (Function.uncurry fun z w => ‖K z w‖ₑ) := hK.enorm
  have hSm : Measurable S := (hk.mul (hfm.enorm.comp measurable_snd)).lintegral_prod_right'
  have hS_le : ∀ z, ‖u z‖ₑ ≤ S z := fun z =>
    (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (by congr 1; funext w; rw [enorm_mul]))
  have hSp : ∫⁻ z, S z ^ p ≤ B₀ ^ p * ∫⁻ w, ‖f w‖ₑ ^ p :=
    schur_q (μ := volume) (k := fun z w => ‖K z w‖ₑ) hk hrow hcol hfm.enorm hp.le
  have hfin_f : ∫⁻ w, ‖f w‖ₑ ^ p ≠ ⊤ := by
    have h := hf.2.ne
    rw [hnorm] at h
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h; exact h rfl
  have hSfin : ∫⁻ z, S z ^ p ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hB₀) hfin_f) hSp
  have hIu_le : Iu ≤ ∫⁻ z, S z ^ p :=
    lintegral_mono fun z => ENNReal.rpow_le_rpow (hS_le z) hp0.le
  have hIu : Iu ≠ ⊤ := ne_top_of_le_ne_top hSfin hIu_le
  set φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => u z * |u z| ^ (p - 2) with hφ_def
  have hφm : Measurable φ := hum.mul (hum.abs.pow_const _)
  have hφq : ∀ z, ‖φ z‖ₑ ^ q = ‖u z‖ₑ ^ p := fun z => by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, phi_abs _ _ _ hpq]
  have hIφ : ∫⁻ z, ‖φ z‖ₑ ^ q = Iu := lintegral_congr fun z => hφq z
  have hφnorm : eLpNorm φ (ENNReal.ofReal q) volume = Iu ^ (1 / q) := by rw [hnormq, hIφ]
  have hφLp : MemLp φ (ENNReal.ofReal q) volume :=
    ⟨hφm.aestronglyMeasurable, by
      rw [hφnorm]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hIu⟩
  -- Fubini
  have hGm : Measurable (Function.uncurry fun z w => K z w * f w * φ z) :=
    (hK.mul (hfm.comp measurable_snd)).mul (hφm.comp measurable_fst)
  have hGi : Integrable (Function.uncurry fun z w => K z w * f w * φ z) (volume.prod volume) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hGm.enorm.aemeasurable]
    calc ∫⁻ z, ∫⁻ w, ‖Function.uncurry (fun z w => K z w * f w * φ z) (z, w)‖ₑ
        = ∫⁻ z, S z * ‖φ z‖ₑ := lintegral_congr fun z => by
          simp only [Function.uncurry_apply_pair, enorm_mul]
          exact lintegral_mul_const' _ _ enorm_ne_top
      _ ≤ (∫⁻ z, S z ^ p) ^ (1 / p) * (∫⁻ z, ‖φ z‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq (f := S) (g := fun z => ‖φ z‖ₑ)
            hSm.aemeasurable hφm.enorm.aemeasurable
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hSfin)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) (hIφ ▸ hIu))
  have hint_u : ∫ z, u z * φ z = ∫ w, f w * ∫ z, K z w * φ z := by
    calc ∫ z, u z * φ z = ∫ z, ∫ w, K z w * f w * φ z := by
          congr 1; funext z; simp only [u]; rw [integral_mul_const]
      _ = ∫ w, ∫ z, K z w * f w * φ z := integral_integral_swap hGi
      _ = ∫ w, f w * ∫ z, K z w * φ z := by
          congr 1; funext w; rw [← integral_const_mul]; congr 1; funext z; ring
  have hupos : ∀ z, u z * φ z = |u z| ^ p := fun z => phi_mul _ _ hp
  have hupw : ∀ z, ENNReal.ofReal (u z * φ z) = ‖u z‖ₑ ^ p := fun z => by
    rw [hupos, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.enorm_eq_ofReal_abs]
  have hupi : Integrable (fun z => u z * φ z) := by
    refine ⟨(hum.mul hφm).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ z, ‖u z * φ z‖ₑ = Iu := lintegral_congr fun z => by
          rw [← hupw, Real.enorm_eq_ofReal_abs, abs_of_nonneg]
          rw [hupos]; positivity
      _ < ⊤ := hIu.lt_top
  have hIu_eq : ENNReal.ofReal (∫ z, u z * φ z) = Iu := by
    rw [ofReal_integral_eq_lintegral_ofReal hupi
      (Eventually.of_forall fun z => by simp only [Pi.zero_apply]; rw [hupos]; positivity)]
    exact lintegral_congr hupw
  set ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun w => ∫ z, K z w * φ z with hψ_def
  have hψm : Measurable ψ :=
    measurable_T (K := fun w z => K z w) (hK.comp measurable_swap) hφm
  have hbound : Iu ≤ eLpNorm f (ENNReal.ofReal p) volume * (C * Iu ^ (1 / q)) := by
    calc Iu = ENNReal.ofReal (∫ w, f w * ψ w) := by rw [← hIu_eq, hint_u]
      _ ≤ ‖∫ w, f w * ψ w‖ₑ := by
          rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ ∫⁻ w, ‖f w * ψ w‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ w, ‖f w‖ₑ * ‖ψ w‖ₑ := lintegral_congr fun w => enorm_mul _ _
      _ ≤ (∫⁻ w, ‖f w‖ₑ ^ p) ^ (1 / p) * (∫⁻ w, ‖ψ w‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq (f := fun w => ‖f w‖ₑ)
            (g := fun w => ‖ψ w‖ₑ) hfm.enorm.aemeasurable hψm.enorm.aemeasurable
      _ = eLpNorm f (ENNReal.ofReal p) volume * eLpNorm ψ (ENNReal.ofReal q) volume := by
          rw [hnorm, hnormq]
      _ ≤ eLpNorm f (ENNReal.ofReal p) volume * (C * Iu ^ (1 / q)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← hφnorm]; exact hadj φ hφLp
  rw [hnorm u, ← hIu_def]
  rcases eq_or_ne Iu 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
  have hsplit : Iu = Iu ^ (1 / p) * Iu ^ (1 / q) := by
    rw [← ENNReal.rpow_add _ _ h0 hIu, hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
  have hq_pos : Iu ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hIu).ne'
  have hq_top : Iu ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hIu
  have hfin : Iu ^ (1 / p) * Iu ^ (1 / q) ≤ C * eLpNorm f (ENNReal.ofReal p) volume * Iu ^ (1 / q) := by
    calc Iu ^ (1 / p) * Iu ^ (1 / q) = Iu := hsplit.symm
      _ ≤ eLpNorm f (ENNReal.ofReal p) volume * (C * Iu ^ (1 / q)) := hbound
      _ = C * eLpNorm f (ENNReal.ofReal p) volume * Iu ^ (1 / q) := by ring
  exact (ENNReal.mul_le_mul_iff_left hq_pos hq_top).1 hfin

end EthierKurtz.PCZ

-- ===== PCZFinal =====

open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

open EthierKurtz.PCZ in
theorem solution (d : ℕ) (p : ℝ) (hp : 1 < p) (B₁ B₂ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry K) →
      (∃ B₀ : ℝ≥0∞, B₀ ≠ ∞ ∧ (∀ z, ∫⁻ w, ‖K z w‖ₑ ≤ B₀) ∧ ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) →
      (∀ (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
        ∀ w : ℝ × EuclideanSpace ℝ (Fin d),
          |w.1 - w₀.1| ≤ r ^ 2 → (∀ i, |w.2 i - w₀.2 i| ≤ r) →
          ∫⁻ z in {z : ℝ × EuclideanSpace ℝ (Fin d) |
              4 * r ^ 2 < |z.1 - w₀.1| ∨ ∃ i, 2 * r < |z.2 i - w₀.2 i|},
            ‖K z w - K z w₀‖ₑ ≤ B₁) →
      (∀ (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
        ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          |z.1 - z₀.1| ≤ r ^ 2 → (∀ i, |z.2 i - z₀.2 i| ≤ r) →
          ∫⁻ w in {w : ℝ × EuclideanSpace ℝ (Fin d) |
              4 * r ^ 2 < |w.1 - z₀.1| ∨ ∃ i, 2 * r < |w.2 i - z₀.2 i|},
            ‖K z w - K z₀ w‖ₑ ≤ B₁) →
      (∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
        eLpNorm (fun z => ∫ w, K z w * f w) 2 volume ≤ B₂ * eLpNorm f 2 volume) →
      ∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (fun z => ∫ w, K z w * f w) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · obtain ⟨C, hC⟩ := lp_small d p hp hp2 B₁ B₂
    refine ⟨C, fun K hK ⟨B₀, hB₀, hrow, hcol⟩ hH1 _ hL2 f hf => ?_⟩
    refine hC K hK B₀ hB₀ hrow hcol (fun w₀ r hr w hw => ?_) hL2 f hf
    rw [← compl_pbox_two]; exact hH1 w₀ r hr w hw.1 hw.2
  · refine ⟨B₂, fun K _ _ _ _ hL2 f hf => ?_⟩
    rw [ENNReal.ofReal_ofNat] at hf ⊢
    exact hL2 f hf
  · have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
    set q := p.conjExponent with hq_def
    have hq1 : 1 < q := hpq.symm.lt
    have hq2 : q < 2 := by
      rw [hq_def, Real.conjExponent, div_lt_iff₀ (by linarith)]; linarith
    obtain ⟨C, hC⟩ := lp_small d q hq1 hq2 B₁ B₂
    refine ⟨C, fun K hK ⟨B₀, hB₀, hrow, hcol⟩ _ hH2 hL2 f hf => ?_⟩
    have hK' : Measurable (Function.uncurry fun z w => K w z) := hK.comp measurable_swap
    -- L² bound for the adjoint, by duality
    have hL2' : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp g 2 volume →
        eLpNorm (fun z => ∫ w, K w z * g w) 2 volume ≤ B₂ * eLpNorm g 2 volume := by
      intro g hg
      have h := dual_bound (K := fun z w => K w z) hK' hB₀ hcol hrow Real.HolderConjugate.two_two B₂
        (fun φ hφ => by rw [ENNReal.ofReal_ofNat] at hφ ⊢; exact hL2 φ hφ) g
        (by rw [ENNReal.ofReal_ofNat]; exact hg)
      rwa [ENNReal.ofReal_ofNat] at h
    refine dual_bound hK hB₀ hrow hcol hpq C (fun φ hφ => ?_) f hf
    refine hC (fun z w => K w z) hK' B₀ hB₀ hcol hrow (fun w₀ r hr w hw => ?_) hL2' φ hφ
    rw [← compl_pbox_two]; exact hH2 w₀ r hr w hw.1 hw.2
