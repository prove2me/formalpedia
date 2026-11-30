-- Prove2me | solution 1 for QStateSearch.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:50:49.989132+00:00
-- url     : https://prove2.me/submissions/ab2ebbba-53a3-486e-9075-7e33957184b4

import Mathlib
import Theorems.hex_06.hex_81.Thm_QStateSearch_lemma_3
import Theorems.hex_c1.hex_1f.Thm_QStateSearch_measurable_maximizer
import Theorems.hex_fa.hex_fa.Thm_QStateSearch_val_comparison
import Theorems.hex_30.hex_ee.Thm_QStateSearch_QS4_hybrid_pointwise
import Theorems.hex_95.hex_97.Thm_QStateSearch_QS4_sup_regular
import Theorems.hex_56.hex_f9.Thm_QStateSearch_QS4_fid_test
import Theorems.hex_e9.hex_ff.Thm_QStateSearch_QS4_uniformSphere_facts

open MeasureTheory OptimalSpectrum.Entangled

namespace QStateSearch.QS4.Main

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem bitsBefore_le_sum (l : List (Step D W)) (t : ℕ) :
    bitsBefore l t ≤ (l.map fun s => match s with
      | .pmsg b _ => b
      | _ => 0).sum := by
  induction l generalizing t with
  | nil => simp [bitsBefore]
  | cons st rest ih =>
    cases st with
    | unitary U => simpa [bitsBefore] using ih t
    | query =>
      cases t with
      | zero => simp [bitsBefore]
      | succ t => simpa [bitsBefore] using ih t
    | vmsg m K => simpa [bitsBefore] using ih t
    | pmsg b U => simpa [bitsBefore] using ih t

theorem bitsBefore_le (V : Verifier D W) (t : ℕ) : bitsBefore V.steps t ≤ proverBits V :=
  bitsBefore_le_sum V.steps t

/-- Jensen for the square root on a probability measure. -/
theorem integral_sqrt_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Integrable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Integrable (fun x => Real.sqrt (f x)) μ ∧
      ∫ x, Real.sqrt (f x) ∂μ ≤ Real.sqrt (∫ x, f x ∂μ) := by
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (f x)) μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  have hint : Integrable (fun x => Real.sqrt (f x)) μ := by
    refine Integrable.mono' ((hf.add (integrable_const (1 : ℝ)))) hmeas ?_
    filter_upwards [hf0] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := Real.sqrt_le_sqrt (show f x ≤ (f x + 1) ^ 2 by nlinarith)
    rw [Real.sqrt_sq (by linarith)] at this
    simp only [Pi.add_apply]
    linarith
  refine ⟨hint, ?_⟩
  set I := ∫ x, f x ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg_of_ae hf0
  rcases hI0.lt_or_eq with hpos | hzero
  · -- sqrt y ≤ (y / c + c) / 2 with c = sqrt I
    set c := Real.sqrt I with hc
    have hcpos : 0 < c := Real.sqrt_pos.2 hpos
    have hbound : ∀ᵐ x ∂μ, Real.sqrt (f x) ≤ (f x / c + c) / 2 := by
      filter_upwards [hf0] with x hx
      have h1 : 0 ≤ (Real.sqrt (f x) - c) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hx
      rw [div_add' _ _ _ hcpos.ne', div_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hint2 : Integrable (fun x => (f x / c + c) / 2) μ :=
      ((hf.div_const c).add (integrable_const c)).div_const 2
    calc ∫ x, Real.sqrt (f x) ∂μ ≤ ∫ x, (f x / c + c) / 2 ∂μ := integral_mono_ae hint hint2 hbound
      _ = (I / c + c) / 2 := by
        rw [integral_div, integral_add (hf.div_const c) (integrable_const c), integral_div,
          integral_const]
        simp [hI]
      _ = c := by
        have : I = c ^ 2 := (Real.sq_sqrt hI0).symm
        rw [this]; field_simp; ring
  · have hae : f =ᵐ[μ] 0 := by
      have := (integral_eq_zero_iff_of_nonneg_ae hf0 hf).1 hzero.symm
      exact this
    have : ∫ x, Real.sqrt (f x) ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      filter_upwards [hae] with x hx
      simp [hx]
    rw [this]; exact Real.sqrt_nonneg _

/-- The identity-prefix overlap integrand. -/
noncomputable def U (V : Verifier D W) (P : EuclideanSpace ℂ (Fin D) → Prover) (s : ℕ)
    (ψ : EuclideanSpace ℂ (Fin D)) : ℝ :=
  ∑ h ∈ prefixTranscripts V.steps s [],
    if consistent (P ψ) V.steps [] h then overlap ψ (prefixBranch V.steps s V.init [] h) else 0

theorem U_nonneg (V : Verifier D W) (P : EuclideanSpace ℂ (Fin D) → Prover) (s : ℕ)
    (ψ : EuclideanSpace ℂ (Fin D)) : 0 ≤ U V P s ψ := by
  unfold U
  refine Finset.sum_nonneg fun h _ => ?_
  split_ifs
  · unfold overlap; positivity
  · exact le_rfl

/-- Part (a) of Theorem 4. -/
theorem part_a (V : Verifier D W) (q B : ℕ) (hq : numQueries V ≤ q) (hB : proverBits V ≤ B) :
    Integrable (fun ψ => ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P|) (uniformSphere D) ∧
      ∫ ψ, (⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P|) ∂(uniformSphere D)
        ≤ 2 * q * Real.sqrt ((1 + B * Real.log 2) / D) := by
  obtain ⟨hcont, -, hbd⟩ := sup_regular V
  obtain ⟨hsph, hfin, hprob⟩ := uniformSphere_facts D
  set g := fun ψ : EuclideanSpace ℂ (Fin D) => ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P| with hg
  have gint : Integrable g (uniformSphere D) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable ?_
    filter_upwards [hsph] with ψ hψ
    obtain ⟨h0, h1⟩ := hbd ψ hψ
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  refine ⟨gint, ?_⟩
  have hRHS0 : 0 ≤ 2 * (q : ℝ) * Real.sqrt ((1 + B * Real.log 2) / D) := by positivity
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    have : uniformSphere 0 = 0 := by
      have h := hsph
      rw [Filter.Eventually, mem_ae_iff] at h
      have hempty : {x : EuclideanSpace ℂ (Fin 0) | ‖x‖ = 1}ᶜ = Set.univ := by
        ext x; simp [Subsingleton.elim x 0]
      rw [hempty] at h
      exact Measure.measure_univ_eq_zero.1 h
    rw [this]; simp
  have := hprob hD
  obtain ⟨-, Pm, hPm, hmax⟩ := measurable_maximizer V
  -- pointwise hybrid bound with the measurable maximizer
  have hpt : ∀ᵐ ψ ∂(uniformSphere D), g ψ ≤
      ∑ s ∈ Finset.range (numQueries V), 2 * Real.sqrt (U V Pm s ψ) := by
    filter_upwards [hsph] with ψ hψ
    rw [hg]; dsimp only
    rw [← hmax ψ]
    exact hybrid_pointwise V (Pm ψ) ψ hψ
  have hL3 : ∀ s ∈ Finset.range (numQueries V),
      Integrable (U V Pm s) (uniformSphere D) ∧
        ∫ ψ, U V Pm s ψ ∂(uniformSphere D) ≤ (1 + bitsBefore V.steps s * Real.log 2) / D := by
    intro s hs
    exact lemma_3 V s (Finset.mem_range.1 hs) Pm hPm
  have hsq : ∀ s ∈ Finset.range (numQueries V),
      Integrable (fun ψ => Real.sqrt (U V Pm s ψ)) (uniformSphere D) ∧
        ∫ ψ, Real.sqrt (U V Pm s ψ) ∂(uniformSphere D) ≤ Real.sqrt ((1 + B * Real.log 2) / D) := by
    intro s hs
    obtain ⟨hi, hb⟩ := hL3 s hs
    obtain ⟨hi2, hb2⟩ := integral_sqrt_le (uniformSphere D) (U V Pm s) hi
      (Filter.Eventually.of_forall fun ψ => U_nonneg V Pm s ψ)
    refine ⟨hi2, hb2.trans (Real.sqrt_le_sqrt (hb.trans ?_))⟩
    have : (bitsBefore V.steps s : ℝ) ≤ B := by exact_mod_cast (bitsBefore_le V s).trans hB
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    gcongr
  have hsumint : Integrable (fun ψ => ∑ s ∈ Finset.range (numQueries V),
      2 * Real.sqrt (U V Pm s ψ)) (uniformSphere D) :=
    integrable_finsetSum _ fun s hs => (hsq s hs).1.const_mul 2
  calc ∫ ψ, g ψ ∂(uniformSphere D)
      ≤ ∫ ψ, (∑ s ∈ Finset.range (numQueries V), 2 * Real.sqrt (U V Pm s ψ)) ∂(uniformSphere D) :=
        integral_mono_ae gint hsumint hpt
    _ = ∑ s ∈ Finset.range (numQueries V), 2 * ∫ ψ, Real.sqrt (U V Pm s ψ) ∂(uniformSphere D) := by
        rw [integral_finsetSum _ fun s hs => (hsq s hs).1.const_mul 2]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_const_mul]
    _ ≤ ∑ s ∈ Finset.range (numQueries V), 2 * Real.sqrt ((1 + B * Real.log 2) / D) :=
        Finset.sum_le_sum fun s hs => by
          have := (hsq s hs).2
          linarith
    _ = numQueries V * (2 * Real.sqrt ((1 + B * Real.log 2) / D)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ q * (2 * Real.sqrt ((1 + B * Real.log 2) / D)) := by
        gcongr
    _ = 2 * q * Real.sqrt ((1 + B * Real.log 2) / D) := by ring

/-- Part (b) of Theorem 4. -/
theorem part_b (V : Verifier D W) (q B : ℕ) (hq : numQueries V ≤ q) (hB : proverBits V ≤ B) :
    Integrable (fun ψ => |val V (refl ψ) - val V 1|) (uniformSphere D) ∧
      ∫ ψ, |val V (refl ψ) - val V 1| ∂(uniformSphere D)
        ≤ 2 * q * Real.sqrt ((1 + B * Real.log 2) / D) := by
  obtain ⟨gint, gbd⟩ := part_a V q B hq hB
  obtain ⟨-, hvcont, -⟩ := sup_regular V
  have hmeas : AEStronglyMeasurable (fun ψ => |val V (refl ψ) - val V 1|) (uniformSphere D) :=
    ((hvcont.sub continuous_const).abs).aestronglyMeasurable
  have hle : ∀ ψ : EuclideanSpace ℂ (Fin D), |val V (refl ψ) - val V 1| ≤
      ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P| := fun ψ =>
    val_comparison V (refl ψ) 1
  have hint : Integrable (fun ψ => |val V (refl ψ) - val V 1|) (uniformSphere D) := by
    refine Integrable.mono' gint hmeas (Filter.Eventually.of_forall fun ψ => ?_)
    rw [Real.norm_eq_abs, abs_abs]; exact hle ψ
  refine ⟨hint, le_trans (integral_mono hint gint hle) gbd⟩

/-- Part (c) of Theorem 4 (Theorem 1). -/
theorem part_c (c : ℝ) (hc : 0 < c) : ∃ κ : ℝ, 0 < κ ∧
    ∀ (D : ℕ) (W : Type) [Fintype W] [DecidableEq W] (V : Verifier D W) (q B : ℕ),
      numQueries V ≤ q → proverBits V ≤ B →
      c ≤ ∫ ψ, (⨆ P : Prover, fid V P ψ) ∂(uniformSphere D) →
      κ * D ≤ ((q : ℝ) + 1) ^ 2 * ((B : ℝ) + 1) := by
  refine ⟨c ^ 2 / 4, by positivity, ?_⟩
  intro D W _ _ V q B hq hB hfid
  obtain ⟨V', hq', hB', hacc⟩ := fid_test V
  obtain ⟨hsph, -, -⟩ := uniformSphere_facts D
  have hfid0 : ∀ P ψ, 0 ≤ fid V P ψ := by
    intro P ψ
    unfold fid
    refine Finset.sum_nonneg fun h _ => ?_
    unfold overlap; positivity
  have heq : (fun ψ => ⨆ P : Prover, fid V P ψ) =ᵐ[uniformSphere D]
      (fun ψ => ⨆ P : Prover, |AccW V' (refl ψ) P - AccW V' 1 P|) := by
    filter_upwards [hsph] with ψ hψ
    congr 1; funext P
    obtain ⟨h1, h2⟩ := hacc P ψ hψ
    rw [h1, h2, sub_zero, abs_of_nonneg (hfid0 P ψ)]
  obtain ⟨-, hbound⟩ := part_a V' (q + 1) B (by rw [hq']; omega) (by rw [hB']; exact hB)
  rw [integral_congr_ae heq] at hfid
  have hcle := hfid.trans hbound
  push_cast at hcle
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD; simp; positivity
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set X := (1 + (B : ℝ) * Real.log 2) / D with hX
  have hX0 : 0 ≤ X := by positivity
  have hsq : c ^ 2 ≤ 4 * ((q : ℝ) + 1) ^ 2 * X := by
    have h0 : 0 ≤ c := hc.le
    have := pow_le_pow_left₀ h0 hcle 2
    calc c ^ 2 ≤ (2 * ((q : ℝ) + 1) * Real.sqrt X) ^ 2 := this
      _ = 4 * ((q : ℝ) + 1) ^ 2 * X := by rw [mul_pow, Real.sq_sqrt hX0]; ring
  have hXD : X * D = 1 + (B : ℝ) * Real.log 2 := by
    rw [hX]; field_simp
  have : c ^ 2 / 4 * D ≤ ((q : ℝ) + 1) ^ 2 * (1 + (B : ℝ) * Real.log 2) := by
    have := mul_le_mul_of_nonneg_right hsq hDpos.le
    nlinarith
  calc c ^ 2 / 4 * D ≤ ((q : ℝ) + 1) ^ 2 * (1 + (B : ℝ) * Real.log 2) := this
    _ ≤ ((q : ℝ) + 1) ^ 2 * ((B : ℝ) + 1) := by
        have hb := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
        have : 1 + (B : ℝ) * Real.log 2 ≤ (B : ℝ) + 1 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)

end QStateSearch.QS4.Main

open QStateSearch QStateSearch.QS4.Main in
theorem solution :
    (∀ (D : ℕ) (W : Type) [Fintype W] [DecidableEq W] (V : Verifier D W) (q B : ℕ),
      numQueries V ≤ q → proverBits V ≤ B →
      Integrable (fun ψ => ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P|) (uniformSphere D) ∧
      ∫ ψ, (⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P|) ∂(uniformSphere D)
        ≤ 2 * q * Real.sqrt ((1 + B * Real.log 2) / D)) ∧
    (∀ (D : ℕ) (W : Type) [Fintype W] [DecidableEq W] (V : Verifier D W) (q B : ℕ),
      numQueries V ≤ q → proverBits V ≤ B →
      Integrable (fun ψ => |val V (refl ψ) - val V 1|) (uniformSphere D) ∧
      ∫ ψ, |val V (refl ψ) - val V 1| ∂(uniformSphere D)
        ≤ 2 * q * Real.sqrt ((1 + B * Real.log 2) / D)) ∧
    (∀ c : ℝ, 0 < c → ∃ κ : ℝ, 0 < κ ∧
      ∀ (D : ℕ) (W : Type) [Fintype W] [DecidableEq W] (V : Verifier D W) (q B : ℕ),
        numQueries V ≤ q → proverBits V ≤ B →
        c ≤ ∫ ψ, (⨆ P : Prover, fid V P ψ) ∂(uniformSphere D) →
        κ * D ≤ ((q : ℝ) + 1) ^ 2 * ((B : ℝ) + 1)) :=
  ⟨fun D W _ _ V q B hq hB => part_a V q B hq hB,
   fun D W _ _ V q B hq hB => part_b V q B hq hB,
   part_c⟩
