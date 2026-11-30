-- Prove2me | solution 1 for MinimaxAltRegret.Main.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:33:02.057552+00:00
-- url     : https://prove2.me/submissions/78eb0608-dc5b-4e4a-8920-18d9c9a68f2b

import Mathlib
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section
open MeasureTheory
open scoped BigOperators



namespace MinimaxAltRegret.Main.AltBC

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- Integral of a list-indexed polynomial combination of moments. -/
lemma integral_list (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ) (L : List (ℝ × ℕ × ℕ)) :
    Integrable (fun x => (L.map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum) μ ∧
    ∫ x, (L.map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum ∂μ =
      (L.map (fun t => t.1 * ∫ x, q x * h x ^ t.2.1 * l x ^ t.2.2 ∂μ)).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : Integrable (fun x => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2)) μ :=
      (hI t.2.1 t.2.2).const_mul t.1
    refine ⟨h1.add ih.1, ?_⟩
    rw [integral_add h1 ih.1, integral_const_mul, ih.2]


/-- the weight path -/
def Wt (η : ℝ) (R h : S → ℝ) (θ : ℝ) (x : S) : ℝ := Real.exp (η * (R x - θ * h x))

def Nf (η : ℝ) (R h ℓ : S → ℝ) (μ : Measure S) (j k : ℕ) (θ : ℝ) : ℝ :=
  ∫ x, Wt η R h θ x * h x ^ j * (ℓ x - θ * h x) ^ k ∂μ

lemma aesm_integrand (η : ℝ) (R h ℓ : S → ℝ) (hR : AEStronglyMeasurable R μ)
    (hh : AEStronglyMeasurable h μ) (hℓ : AEStronglyMeasurable ℓ μ) (j k : ℕ) (θ : ℝ) :
    AEStronglyMeasurable (fun x => Wt η R h θ x * h x ^ j * (ℓ x - θ * h x) ^ k) μ := by
  have hR' := hR.aemeasurable; have hh' := hh.aemeasurable; have hℓ' := hℓ.aemeasurable
  unfold Wt
  apply AEMeasurable.aestronglyMeasurable
  fun_prop

lemma gexp_ba (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ) (c e : ℝ) :
    Integrable (fun x => q x * ((h x - c) * (l x - e))) μ ∧
    ∫ x, q x * ((h x - c) * (l x - e)) ∂μ = (1) * ∫ x, q x * h x ^ 1 * l x ^ 1 ∂μ + (-e) * ∫ x, q x * h x ^ 1 * l x ^ 0 ∂μ + (-c) * ∫ x, q x * h x ^ 0 * l x ^ 1 ∂μ + (c*e) * ∫ x, q x * h x ^ 0 * l x ^ 0 ∂μ := by
  have key : ∀ x, q x * ((h x - c) * (l x - e)) =
      (([((1), 1, 1), ((-e), 1, 0), ((-c), 0, 1), ((c*e), 0, 0)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 1, 1), ((-e), 1, 0), ((-c), 0, 1), ((c*e), 0, 0)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_ba2 (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ) (c e : ℝ) :
    Integrable (fun x => q x * ((h x - c) * (l x - e)^2)) μ ∧
    ∫ x, q x * ((h x - c) * (l x - e)^2) ∂μ = (1) * ∫ x, q x * h x ^ 1 * l x ^ 2 ∂μ + (-2*e) * ∫ x, q x * h x ^ 1 * l x ^ 1 ∂μ + (e^2) * ∫ x, q x * h x ^ 1 * l x ^ 0 ∂μ + (-c) * ∫ x, q x * h x ^ 0 * l x ^ 2 ∂μ + (2*c*e) * ∫ x, q x * h x ^ 0 * l x ^ 1 ∂μ + (-c*e^2) * ∫ x, q x * h x ^ 0 * l x ^ 0 ∂μ := by
  have key : ∀ x, q x * ((h x - c) * (l x - e)^2) =
      (([((1), 1, 2), ((-2*e), 1, 1), ((e^2), 1, 0), ((-c), 0, 2), ((2*c*e), 0, 1), ((-c*e^2), 0, 0)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 1, 2), ((-2*e), 1, 1), ((e^2), 1, 0), ((-c), 0, 2), ((2*c*e), 0, 1), ((-c*e^2), 0, 0)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_b2 (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ) (c : ℝ) :
    Integrable (fun x => q x * ((h x - c)^2)) μ ∧
    ∫ x, q x * ((h x - c)^2) ∂μ = (1) * ∫ x, q x * h x ^ 2 * l x ^ 0 ∂μ + (-2*c) * ∫ x, q x * h x ^ 1 * l x ^ 0 ∂μ + (c^2) * ∫ x, q x * h x ^ 0 * l x ^ 0 ∂μ := by
  have key : ∀ x, q x * ((h x - c)^2) =
      (([((1), 2, 0), ((-2*c), 1, 0), ((c^2), 0, 0)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 2, 0), ((-2*c), 1, 0), ((c^2), 0, 0)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_b2a (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ) (c e : ℝ) :
    Integrable (fun x => q x * ((h x - c)^2 * (l x - e))) μ ∧
    ∫ x, q x * ((h x - c)^2 * (l x - e)) ∂μ = (1) * ∫ x, q x * h x ^ 2 * l x ^ 1 ∂μ + (-e) * ∫ x, q x * h x ^ 2 * l x ^ 0 ∂μ + (-2*c) * ∫ x, q x * h x ^ 1 * l x ^ 1 ∂μ + (2*c*e) * ∫ x, q x * h x ^ 1 * l x ^ 0 ∂μ + (c^2) * ∫ x, q x * h x ^ 0 * l x ^ 1 ∂μ + (-c^2*e) * ∫ x, q x * h x ^ 0 * l x ^ 0 ∂μ := by
  have key : ∀ x, q x * ((h x - c)^2 * (l x - e)) =
      (([((1), 2, 1), ((-e), 2, 0), ((-2*c), 1, 1), ((2*c*e), 1, 0), ((c^2), 0, 1), ((-c^2*e), 0, 0)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 2, 1), ((-e), 2, 0), ((-2*c), 1, 1), ((2*c*e), 1, 0), ((c^2), 0, 1), ((-c^2*e), 0, 0)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_b2a2 (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ) (c e : ℝ) :
    Integrable (fun x => q x * ((h x - c)^2 * (l x - e)^2)) μ ∧
    ∫ x, q x * ((h x - c)^2 * (l x - e)^2) ∂μ = (1) * ∫ x, q x * h x ^ 2 * l x ^ 2 ∂μ + (-2*e) * ∫ x, q x * h x ^ 2 * l x ^ 1 ∂μ + (e^2) * ∫ x, q x * h x ^ 2 * l x ^ 0 ∂μ + (-2*c) * ∫ x, q x * h x ^ 1 * l x ^ 2 ∂μ + (4*c*e) * ∫ x, q x * h x ^ 1 * l x ^ 1 ∂μ + (-2*c*e^2) * ∫ x, q x * h x ^ 1 * l x ^ 0 ∂μ + (c^2) * ∫ x, q x * h x ^ 0 * l x ^ 2 ∂μ + (-2*c^2*e) * ∫ x, q x * h x ^ 0 * l x ^ 1 ∂μ + (c^2*e^2) * ∫ x, q x * h x ^ 0 * l x ^ 0 ∂μ := by
  have key : ∀ x, q x * ((h x - c)^2 * (l x - e)^2) =
      (([((1), 2, 2), ((-2*e), 2, 1), ((e^2), 2, 0), ((-2*c), 1, 2), ((4*c*e), 1, 1), ((-2*c*e^2), 1, 0), ((c^2), 0, 2), ((-2*c^2*e), 0, 1), ((c^2*e^2), 0, 0)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 2, 2), ((-2*e), 2, 1), ((e^2), 2, 0), ((-2*c), 1, 2), ((4*c*e), 1, 1), ((-2*c*e^2), 1, 0), ((c^2), 0, 2), ((-2*c^2*e), 0, 1), ((c^2*e^2), 0, 0)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_a2 (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ) (e : ℝ) :
    Integrable (fun x => q x * ((l x - e)^2)) μ ∧
    ∫ x, q x * ((l x - e)^2) ∂μ = (1) * ∫ x, q x * h x ^ 0 * l x ^ 2 ∂μ + (-2*e) * ∫ x, q x * h x ^ 0 * l x ^ 1 ∂μ + (e^2) * ∫ x, q x * h x ^ 0 * l x ^ 0 ∂μ := by
  have key : ∀ x, q x * ((l x - e)^2) =
      (([((1), 0, 2), ((-2*e), 0, 1), ((e^2), 0, 0)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 0, 2), ((-2*e), 0, 1), ((e^2), 0, 0)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_cs (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ) (c e t : ℝ) :
    Integrable (fun x => q x * (((h x - c) - t * (l x - e))^2)) μ ∧
    ∫ x, q x * (((h x - c) - t * (l x - e))^2) ∂μ = (1) * ∫ x, q x * h x ^ 2 * l x ^ 0 ∂μ + (-2*t) * ∫ x, q x * h x ^ 1 * l x ^ 1 ∂μ + (-2*c + 2*e*t) * ∫ x, q x * h x ^ 1 * l x ^ 0 ∂μ + (t^2) * ∫ x, q x * h x ^ 0 * l x ^ 2 ∂μ + (2*c*t - 2*e*t^2) * ∫ x, q x * h x ^ 0 * l x ^ 1 ∂μ + (c^2 - 2*c*e*t + e^2*t^2) * ∫ x, q x * h x ^ 0 * l x ^ 0 ∂μ := by
  have key : ∀ x, q x * (((h x - c) - t * (l x - e))^2) =
      (([((1), 2, 0), ((-2*t), 1, 1), ((-2*c + 2*e*t), 1, 0), ((t^2), 0, 2), ((2*c*t - 2*e*t^2), 0, 1), ((c^2 - 2*c*e*t + e^2*t^2), 0, 0)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 2, 0), ((-2*t), 1, 1), ((-2*c + 2*e*t), 1, 0), ((t^2), 0, 2), ((2*c*t - 2*e*t^2), 0, 1), ((c^2 - 2*c*e*t + e^2*t^2), 0, 0)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_corr (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ) (η e H : ℝ) :
    Integrable (fun x => q x * ((1 - 4*η*(l x - e) - 2*η^2*((l x - e)^2 - H)) * h x)) μ ∧
    ∫ x, q x * ((1 - 4*η*(l x - e) - 2*η^2*((l x - e)^2 - H)) * h x) ∂μ = (-2*η^2) * ∫ x, q x * h x ^ 1 * l x ^ 2 ∂μ + (4*e*η^2 - 4*η) * ∫ x, q x * h x ^ 1 * l x ^ 1 ∂μ + (2*H*η^2 - 2*e^2*η^2 + 4*e*η + 1) * ∫ x, q x * h x ^ 1 * l x ^ 0 ∂μ := by
  have key : ∀ x, q x * ((1 - 4*η*(l x - e) - 2*η^2*((l x - e)^2 - H)) * h x) =
      (([((-2*η^2), 1, 2), ((4*e*η^2 - 4*η), 1, 1), ((2*H*η^2 - 2*e^2*η^2 + 4*e*η + 1), 1, 0)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((-2*η^2), 1, 2), ((4*e*η^2 - 4*η), 1, 1), ((2*H*η^2 - 2*e^2*η^2 + 4*e*η + 1), 1, 0)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_one (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ)  :
    Integrable (fun x => q x * 1) μ ∧
    ∫ x, q x * 1 ∂μ = (1) * ∫ x, q x * h x ^ 0 * l x ^ 0 ∂μ := by
  have key : ∀ x, q x * 1 =
      (([((1), 0, 0)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 0, 0)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_l2 (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ)  :
    Integrable (fun x => q x * (l x ^ 2)) μ ∧
    ∫ x, q x * (l x ^ 2) ∂μ = (1) * ∫ x, q x * h x ^ 0 * l x ^ 2 ∂μ := by
  have key : ∀ x, q x * (l x ^ 2) =
      (([((1), 0, 2)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 0, 2)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma gexp_l1 (q h l : S → ℝ)
    (hI : ∀ j k : ℕ, Integrable (fun x => q x * h x ^ j * l x ^ k) μ)  :
    Integrable (fun x => q x * (l x)) μ ∧
    ∫ x, q x * (l x) ∂μ = (1) * ∫ x, q x * h x ^ 0 * l x ^ 1 ∂μ := by
  have key : ∀ x, q x * (l x) =
      (([((1), 0, 1)] : List (ℝ × ℕ × ℕ)).map (fun t => t.1 * (q x * h x ^ t.2.1 * l x ^ t.2.2))).sum := by
    intro x; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hL := integral_list (μ := μ) q h l hI [((1), 0, 1)]
  refine ⟨hL.1.congr (ae_of_all _ fun x => (key x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ key), hL.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

variable [IsFiniteMeasure μ]

lemma abs_integrand_le (η B K : ℝ) (r w v θ : ℝ) (hr : |r| ≤ B) (hw : |w| ≤ 2) (hv : |v| ≤ 1)
    (hθ : |θ| ≤ K) (j k : ℕ) :
    |Real.exp (η * (r - θ * w)) * w ^ j * (v - θ * w) ^ k| ≤
      Real.exp (|η| * (B + 2 * K)) * 2 ^ j * (1 + 2 * K) ^ k := by
  have hK : 0 ≤ K := (abs_nonneg θ).trans hθ
  have h1 : |θ * w| ≤ 2 * K := by
    rw [abs_mul]; nlinarith [abs_nonneg θ, abs_nonneg w]
  have he : Real.exp (η * (r - θ * w)) ≤ Real.exp (|η| * (B + 2 * K)) := by
    apply Real.exp_le_exp.mpr
    calc η * (r - θ * w) ≤ |η * (r - θ * w)| := le_abs_self _
      _ = |η| * |r - θ * w| := abs_mul _ _
      _ ≤ |η| * (B + 2 * K) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          calc |r - θ * w| ≤ |r| + |θ * w| := abs_sub _ _
            _ ≤ _ := by linarith
  have hvw : |v - θ * w| ≤ 1 + 2 * K := (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hw2 : |w| ^ j ≤ 2 ^ j := pow_le_pow_left₀ (abs_nonneg _) hw j
  have hv2 : |v - θ * w| ^ k ≤ (1 + 2 * K) ^ k := pow_le_pow_left₀ (abs_nonneg _) hvw k
  have p1 : 0 ≤ |w| ^ j := by positivity
  have p2 : 0 ≤ |v - θ * w| ^ k := by positivity
  calc Real.exp (η * (r - θ * w)) * |w| ^ j * |v - θ * w| ^ k
      ≤ Real.exp (|η| * (B + 2 * K)) * 2 ^ j * |v - θ * w| ^ k := by gcongr
    _ ≤ _ := by gcongr

lemma hasDerivAt_Nf (η : ℝ) (R h ℓ : S → ℝ) (B : ℝ) (hR : AEStronglyMeasurable R μ)
    (hh : AEStronglyMeasurable h μ) (hℓ : AEStronglyMeasurable ℓ μ)
    (hb : ∀ᵐ x ∂μ, |R x| ≤ B ∧ |h x| ≤ 2 ∧ |ℓ x| ≤ 1) (j k : ℕ) (θ₀ : ℝ) :
    HasDerivAt (Nf η R h ℓ μ j k)
      (-η * Nf η R h ℓ μ (j+1) k θ₀ - (k:ℝ) * Nf η R h ℓ μ (j+1) (k-1) θ₀) θ₀ := by
  set K := |θ₀| + 1
  let F : ℝ → S → ℝ := fun θ x => Wt η R h θ x * h x ^ j * (ℓ x - θ * h x) ^ k
  let F' : ℝ → S → ℝ := fun θ x =>
    Wt η R h θ x * (η * (0 - 1 * h x)) * h x ^ j * (ℓ x - θ * h x) ^ k +
      Wt η R h θ x * h x ^ j * ((k:ℝ) * (ℓ x - θ * h x) ^ (k-1) * (0 - 1 * h x))
  have hF'eq : ∀ θ x, F' θ x = -η * (Wt η R h θ x * h x ^ (j+1) * (ℓ x - θ * h x) ^ k) -
      (k:ℝ) * (Wt η R h θ x * h x ^ (j+1) * (ℓ x - θ * h x) ^ (k-1)) := by
    intro θ x; simp only [F', pow_succ]; ring
  have hball : ∀ θ ∈ Metric.ball θ₀ 1, |θ| ≤ K := by
    intro θ hθ
    rw [Metric.mem_ball, Real.dist_eq] at hθ
    calc |θ| = |(θ - θ₀) + θ₀| := by ring_nf
      _ ≤ |θ - θ₀| + |θ₀| := abs_add_le _ _
      _ ≤ K := by simp only [K]; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := θ₀) (bound := fun _ => |η| * (Real.exp (|η| * (B + 2 * K)) * 2 ^ (j+1) * (1 + 2 * K) ^ k) +
      (k:ℝ) * (Real.exp (|η| * (B + 2 * K)) * 2 ^ (j+1) * (1 + 2 * K) ^ (k-1)))
    (Metric.ball_mem_nhds θ₀ one_pos)
    (Filter.Eventually.of_forall fun θ => aesm_integrand η R h ℓ hR hh hℓ j k θ)
    (Integrable.of_bound (aesm_integrand η R h ℓ hR hh hℓ j k θ₀) _
      (hb.mono fun x hx => by
        simp only [Real.norm_eq_abs]
        exact abs_integrand_le η B K _ _ _ θ₀ hx.1 hx.2.1 hx.2.2 (le_of_lt (by simp [K])) j k))
    (by
      have e : F' θ₀ = fun x => -η * (Wt η R h θ₀ x * h x ^ (j+1) * (ℓ x - θ₀ * h x) ^ k) -
          (k:ℝ) * (Wt η R h θ₀ x * h x ^ (j+1) * (ℓ x - θ₀ * h x) ^ (k-1)) := funext (hF'eq θ₀)
      rw [e]
      exact ((aesm_integrand η R h ℓ hR hh hℓ (j+1) k θ₀).const_mul _).sub
        ((aesm_integrand η R h ℓ hR hh hℓ (j+1) (k-1) θ₀).const_mul _))
    (hb.mono fun x hx θ hθ => by
      rw [hF'eq, Real.norm_eq_abs]
      have hθK := hball θ hθ
      have a1 := abs_integrand_le η B K _ _ _ θ hx.1 hx.2.1 hx.2.2 hθK (j+1) k
      have a2 := abs_integrand_le η B K _ _ _ θ hx.1 hx.2.1 hx.2.2 hθK (j+1) (k-1)
      simp only [Wt] at a1 a2 ⊢
      calc _ ≤ |-η * (Real.exp (η * (R x - θ * h x)) * h x ^ (j + 1) * (ℓ x - θ * h x) ^ k)| +
            |(k:ℝ) * (Real.exp (η * (R x - θ * h x)) * h x ^ (j + 1) * (ℓ x - θ * h x) ^ (k - 1))| :=
            abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul (-η), abs_neg, abs_mul ((k:ℝ)), Nat.abs_cast]
          gcongr)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x θ _ => by
      have h1 : HasDerivAt (fun θ => η * (R x - θ * h x)) (η * (0 - 1 * h x)) θ :=
        ((hasDerivAt_const θ (R x)).sub ((hasDerivAt_id θ).mul_const (h x))).const_mul η
      have h2 : HasDerivAt (fun θ => ℓ x - θ * h x) (0 - 1 * h x) θ :=
        (hasDerivAt_const θ (ℓ x)).sub ((hasDerivAt_id θ).mul_const (h x))
      exact (h1.exp.mul_const (h x ^ j)).mul (h2.pow k))
  have hN : Nf η R h ℓ μ j k = fun θ => ∫ x, F θ x ∂μ := rfl
  rw [hN]
  refine key.2.congr_deriv ?_
  simp only [hF'eq]
  rw [integral_sub, integral_const_mul, integral_const_mul]
  · rfl
  · exact (Integrable.of_bound (aesm_integrand η R h ℓ hR hh hℓ (j+1) k θ₀) _
      (hb.mono fun x hx => by
        simp only [Real.norm_eq_abs]
        exact abs_integrand_le η B K _ _ _ θ₀ hx.1 hx.2.1 hx.2.2 (le_of_lt (by simp [K])) _ k)).const_mul _
  · exact (Integrable.of_bound (aesm_integrand η R h ℓ hR hh hℓ (j+1) (k-1) θ₀) _
      (hb.mono fun x hx => by
        simp only [Real.norm_eq_abs]
        exact abs_integrand_le η B K _ _ _ θ₀ hx.1 hx.2.1 hx.2.2 (le_of_lt (by simp [K])) _ _)).const_mul _

section Moments
variable [NeZero μ] (η : ℝ) (R h ℓ : S → ℝ) (B : ℝ) (hR : AEStronglyMeasurable R μ)
    (hh : AEStronglyMeasurable h μ) (hℓ : AEStronglyMeasurable ℓ μ)
    (hb : ∀ᵐ x ∂μ, |R x| ≤ B ∧ |h x| ≤ 2 ∧ |ℓ x| ≤ 1)
include hR hh hℓ hb

lemma integrable_integrand (j k : ℕ) (θ : ℝ) :
    Integrable (fun x => Wt η R h θ x * h x ^ j * (ℓ x - θ * h x) ^ k) μ :=
  Integrable.of_bound (aesm_integrand η R h ℓ hR hh hℓ j k θ) _
      (hb.mono fun x hx => by
        simp only [Real.norm_eq_abs]
        exact abs_integrand_le η B |θ| _ _ _ θ hx.1 hx.2.1 hx.2.2 (le_refl _) j k)

lemma Nf00_pos (θ : ℝ) : 0 < Nf η R h ℓ μ 0 0 θ := by
  have := integrable_integrand η R h ℓ B hR hh hℓ hb 0 0 θ
  simp only [pow_zero, mul_one, Wt] at this
  unfold Nf Wt; simp only [pow_zero, mul_one]
  exact integral_exp_pos this

omit hR hh hℓ hb in
def Mf (j k : ℕ) (θ : ℝ) : ℝ :=
  ∫ x, (Wt η R h θ x / Nf η R h ℓ μ 0 0 θ) * h x ^ j * (ℓ x - θ * h x) ^ k ∂μ

omit hR hh hℓ hb in
lemma Mf_eq (j k : ℕ) (θ : ℝ) :
    Mf (μ := μ) η R h ℓ j k θ = Nf η R h ℓ μ j k θ / Nf η R h ℓ μ 0 0 θ := by
  unfold Mf Nf
  rw [← integral_div]
  congr 1; funext x; ring

lemma hasDerivAt_Mf (j k : ℕ) (θ : ℝ) :
    HasDerivAt (Mf (μ := μ) η R h ℓ j k)
      (-η * Mf (μ := μ) η R h ℓ (j+1) k θ - (k:ℝ) * Mf (μ := μ) η R h ℓ (j+1) (k-1) θ +
        η * Mf (μ := μ) η R h ℓ j k θ * Mf (μ := μ) η R h ℓ 1 0 θ) θ := by
  have hfun : Mf (μ := μ) η R h ℓ j k = fun θ => Nf η R h ℓ μ j k θ / Nf η R h ℓ μ 0 0 θ := by
    funext θ; exact Mf_eq η R h ℓ j k θ
  rw [hfun]
  have hZ := Nf00_pos η R h ℓ B hR hh hℓ hb θ
  have hd := (hasDerivAt_Nf η R h ℓ B hR hh hℓ hb j k θ).div
    (hasDerivAt_Nf η R h ℓ B hR hh hℓ hb 0 0 θ) hZ.ne'
  refine hd.congr_deriv ?_
  simp only [Mf_eq, Nat.cast_zero, zero_mul, sub_zero, zero_add]
  field_simp
  ring

lemma hasDerivAt_Ff (hη : η ≠ 0) (c : ℝ) (hc : 0 < c) (θ : ℝ) :
    HasDerivAt (fun θ => Real.log (Nf η R h ℓ μ 0 0 θ / c) / η)
      (-Mf (μ := μ) η R h ℓ 1 0 θ) θ := by
  have hZ := Nf00_pos η R h ℓ B hR hh hℓ hb θ
  have hd := (((hasDerivAt_Nf η R h ℓ B hR hh hℓ hb 0 0 θ).div_const c).log
    (div_pos hZ hc).ne').div_const η
  refine hd.congr_deriv ?_
  rw [Mf_eq]
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  field_simp

end Moments

theorem altCore_deriv (α η : ℝ) (m : ℕ → ℕ → ℝ → ℝ) (Fp : ℝ → ℝ)
    (hm : ∀ j k θ, HasDerivAt (m j k)
      (-η * m (j+1) k θ - (k:ℝ) * m (j+1) (k-1) θ + η * m j k θ * m 1 0 θ) θ)
    (hF : ∀ θ, HasDerivAt Fp (-m 1 0 θ) θ) (θ : ℝ) :
    HasDerivAt (fun θ => Fp θ - α*η*(m 0 2 θ - (m 0 1 θ)^2))
      (-(m 1 0 θ) + 2*α*η*(-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ)) +
        α*η^2*(2*(m 0 1 θ)^2*(m 1 0 θ) - 2*(m 0 1 θ)*(m 1 1 θ) - (m 0 2 θ)*(m 1 0 θ) + (m 1 2 θ))) θ ∧
    HasDerivAt (fun θ => -(m 1 0 θ) + 2*α*η*(-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ)) +
        α*η^2*(2*(m 0 1 θ)^2*(m 1 0 θ) - 2*(m 0 1 θ)*(m 1 1 θ) - (m 0 2 θ)*(m 1 0 θ) + (m 1 2 θ)))
      ((1-2*α)*η*(-(m 1 0 θ)^2 + (m 2 0 θ))
        - 4*α*η^2*(2*(m 0 1 θ)*(m 1 0 θ)^2 - (m 0 1 θ)*(m 2 0 θ) - 2*(m 1 0 θ)*(m 1 1 θ) + (m 2 1 θ))
        - α*η^3*(-3*(m 0 1 θ)^2*(m 1 0 θ)^2 + (m 0 1 θ)^2*(m 2 0 θ) + 4*(m 0 1 θ)*(m 1 0 θ)*(m 1 1 θ)
            - 2*(m 0 1 θ)*(m 2 1 θ) + (m 0 2 θ)*(m 1 0 θ)^2 - 2*(m 1 0 θ)*(m 1 2 θ) + (m 2 2 θ))
        + α*η^3*(-(m 1 0 θ)^2 + (m 2 0 θ))*(-(m 0 1 θ)^2 + (m 0 2 θ))
        + 2*α*η^3*(-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ))^2) θ := by
  have h10 := hm 1 0 θ; have h01 := hm 0 1 θ; have h02 := hm 0 2 θ
  have h11 := hm 1 1 θ; have h12 := hm 1 2 θ
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub, zero_mul, sub_zero] at h10 h01 h02 h11 h12
  constructor
  · have h := (hF θ).sub ((h02.sub (h01.pow 2)).const_mul (α*η))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat]; norm_num; ring
    · simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  · have h := ((h10.neg.add ((((h01.neg).mul h10).add h11).const_mul (2*α*η))).add
      (((((((h01.pow 2).const_mul 2).mul h10).sub ((h01.const_mul 2).mul h11)).sub (h02.mul h10)).add h12).const_mul (α*η^2)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat]; norm_num; ring
    · simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]


section Generic
variable (μ)

def gEW (η : ℝ) (R : S → ℝ) (x : S) : ℝ := Real.exp (η * R x) / ∫ y, Real.exp (η * R y) ∂μ
def gMean (q f : S → ℝ) : ℝ := ∫ x, q x * f x ∂μ
def gVar (q f : S → ℝ) : ℝ := gMean μ q (fun x => (f x - gMean μ q f)^2)
def gF (η : ℝ) (R : S → ℝ) : ℝ := Real.log ((∫ x, Real.exp (η*R x) ∂μ) / μ.real Set.univ) / η
def gU (η : ℝ) (R f : S → ℝ) : ℝ := gF μ η R - 2*η*gVar μ (gEW μ η R) f
def gGamma (η : ℝ) (R f : S → ℝ) (x : S) : ℝ :=
  let q := gEW μ η R
  let a := f x - gMean μ q f
  1 - 4*η*a - 2*η^2*(a^2 - gVar μ q f)
def gCorr (η : ℝ) (R f : S → ℝ) (x : S) : ℝ := gEW μ η R x * gGamma μ η R f x

variable {μ}

lemma gVar_neg (q f : S → ℝ) : gVar μ q (fun x => -f x) = gVar μ q f := by
  unfold gVar gMean
  congr 1; funext x
  have : ∫ x, q x * -f x ∂μ = -∫ x, q x * f x ∂μ := by
    rw [← integral_neg]; congr 1; funext y; ring
  rw [this]; ring

end Generic

theorem gen_one_step [IsFiniteMeasure μ] [NeZero μ] (R ℓ ℓ' : S → ℝ) (B : ℝ)
    (hR : AEStronglyMeasurable R μ) (hℓ : AEStronglyMeasurable ℓ μ)
    (hℓ' : AEStronglyMeasurable ℓ' μ)
    (hb : ∀ᵐ x ∂μ, |R x| ≤ B ∧ |ℓ x| ≤ 1 ∧ |ℓ' x| ≤ 1) :
    ∫ x, gCorr μ (1/10) R ℓ x * (ℓ x + ℓ' x) ∂μ ≤
      gU μ (1/10) R ℓ - gU μ (1/10) (fun x => R x - (ℓ x + ℓ' x)) ℓ' := by
  set η : ℝ := 1/10 with hηdef
  set h : S → ℝ := fun x => ℓ x + ℓ' x with hhdef
  have hh : AEStronglyMeasurable h μ := hℓ.add hℓ'
  have hb2 : ∀ᵐ x ∂μ, |R x| ≤ B ∧ |h x| ≤ 2 ∧ |ℓ x| ≤ 1 := hb.mono fun x hx =>
    ⟨hx.1, (abs_add_le _ _).trans (by linarith [hx.2.1, hx.2.2]), hx.2.1⟩
  set m := Mf (μ := μ) η R h ℓ with hmdef
  have hm : ∀ j k θ, HasDerivAt (m j k)
      (-η * m (j+1) k θ - (k:ℝ) * m (j+1) (k-1) θ + η * m j k θ * m 1 0 θ) θ :=
    fun j k θ => hasDerivAt_Mf η R h ℓ B hR hh hℓ hb2 j k θ
  have hc : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) (measure_ne_top _ _)
  have hF := fun θ => hasDerivAt_Ff η R h ℓ B hR hh hℓ hb2 (by norm_num [hηdef]) _ hc θ
  have core := fun θ => altCore_deriv 2 η m _ hm hF θ
  -- bridge between generic weights and moments
  have bridge : ∀ θ j k, ∫ x, gEW μ η (fun x => R x - θ*h x) x * h x^j * (ℓ x - θ*h x)^k ∂μ =
      m j k θ := by
    intro θ j k; simp only [hmdef, Mf, gEW, Nf, Wt, pow_zero, mul_one]
  have hI : ∀ θ j k, Integrable
      (fun x => gEW μ η (fun x => R x - θ*h x) x * h x^j * (ℓ x - θ*h x)^k) μ := by
    intro θ j k
    have := (integrable_integrand η R h ℓ B hR hh hℓ hb2 j k θ).div_const (Nf η R h ℓ μ 0 0 θ)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [gEW, Wt, Nf, pow_zero, mul_one]; ring
  have h00 : ∀ θ, m 0 0 θ = 1 := fun θ => by
    rw [hmdef, Mf_eq]; exact div_self (Nf00_pos η R h ℓ B hR hh hℓ hb2 θ).ne'
  have hNf : ∀ θ, ∫ x, Real.exp (η * (R x - θ * h x)) ∂μ = Nf η R h ℓ μ 0 0 θ := by
    intro θ; simp [Nf, Wt]
  have hmean : ∀ θ, gMean μ (gEW μ η (fun x => R x - θ*h x)) (fun x => ℓ x - θ*h x) = m 0 1 θ := by
    intro θ; rw [← bridge θ 0 1]; simp [gMean]
  have hG : (fun θ => gU μ η (fun x => R x - θ*h x) (fun x => ℓ x - θ*h x)) =
      fun θ => Real.log (Nf η R h ℓ μ 0 0 θ / μ.real Set.univ) / η - 2*η*(m 0 2 θ - (m 0 1 θ)^2) := by
    funext θ
    have hv := (gexp_a2 (μ := μ) _ h (fun x => ℓ x - θ*h x) (hI θ) (m 0 1 θ)).2
    simp only [bridge, h00] at hv
    unfold gU gF gVar
    rw [hNf θ, hmean θ]
    unfold gMean
    rw [hv]; ring
  set G := fun θ => gU μ η (fun x => R x - θ*h x) (fun x => ℓ x - θ*h x) with hGdef
  have hGd : ∀ θ, HasDerivAt G (-(m 1 0 θ) + 2*2*η*(-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ)) + 2*η^2*(2*(m 0 1 θ)^2*(m 1 0 θ) - 2*(m 0 1 θ)*(m 1 1 θ) - (m 0 2 θ)*(m 1 0 θ) + (m 1 2 θ))) θ := fun θ => by rw [hG]; exact (core θ).1
  have hdG : deriv G = fun θ => (-(m 1 0 θ) + 2*2*η*(-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ)) + 2*η^2*(2*(m 0 1 θ)^2*(m 1 0 θ) - 2*(m 0 1 θ)*(m 1 1 θ) - (m 0 2 θ)*(m 1 0 θ) + (m 1 2 θ))) := funext fun θ => (hGd θ).deriv
  have hq0 : ∀ θ x, 0 ≤ gEW μ η (fun x => R x - θ*h x) x := by
    intro θ x; unfold gEW; rw [hNf θ]
    exact div_nonneg (Real.exp_pos _).le (Nf00_pos η R h ℓ B hR hh hℓ hb2 θ).le
  -- curvature
  have hP2 : ∀ θ ∈ Set.Icc (0:ℝ) 1, deriv (deriv G) θ ≤ 0 := by
    intro θ hθ
    rw [hdG, (core θ).2.deriv]
    have hI' := hI θ
    have hb' := bridge θ
    have hq0' := hq0 θ
    set q := gEW μ η (fun x => R x - θ*h x) with hqdef
    set l : S → ℝ := fun x => ℓ x - θ*h x with hldef
    replace hb' : ∀ j k, ∫ x, q x * h x ^ j * l x ^ k ∂μ = m j k θ := hb'
    have hl : ∀ᵐ x ∂μ, |l x| ≤ 1 := hb.mono fun x hx => by
      obtain ⟨t0, t1⟩ := hθ
      have e : l x = (1 - θ) * ℓ x - θ * ℓ' x := by simp only [hldef, hhdef]; ring
      rw [e]
      calc |(1 - θ) * ℓ x - θ * ℓ' x| ≤ |(1 - θ) * ℓ x| + |θ * ℓ' x| := abs_sub _ _
        _ = (1 - θ) * |ℓ x| + θ * |ℓ' x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - θ), abs_of_nonneg t0]
        _ ≤ (1 - θ) * 1 + θ * 1 := by
            have a1 := hx.2.1; have a2 := hx.2.2
            nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - θ) (by linarith : (0:ℝ) ≤ 1 - |ℓ x|),
              mul_nonneg t0 (by linarith : (0:ℝ) ≤ 1 - |ℓ' x|)]
        _ = 1 := by ring
    have h00' := h00 θ
    -- mean of l in [-1,1], second moment ≤ 1
    have hm01 : m 0 1 θ ≤ 1 := by
      rw [← hb' 0 1, ← h00', ← hb' 0 0]
      refine integral_mono_ae (hI' 0 1) (hI' 0 0) (hl.mono fun x hx => ?_)
      simp only [pow_zero, pow_one, mul_one]
      exact mul_le_of_le_one_right (hq0 θ x) (abs_le.mp hx).2
    have hm01' : -1 ≤ m 0 1 θ := by
      have := integral_mono_ae ((hI' 0 0).neg) (hI' 0 1) (hl.mono fun x hx => by
        simp only [pow_zero, pow_one, mul_one, Pi.neg_apply]
        have := (abs_le.mp hx).1
        nlinarith [hq0 θ x])
      simp only [Pi.neg_apply] at this
      rw [integral_neg, hb', hb', h00'] at this; linarith
    have hm02 : m 0 2 θ ≤ 1 := by
      rw [← h00', ← hb' 0 2, ← hb' 0 0]
      refine integral_mono_ae (hI' 0 2) (hI' 0 0) (hl.mono fun x hx => ?_)
      simp only [pow_zero, mul_one]
      apply mul_le_of_le_one_right (hq0 θ x)
      have := abs_le.mp hx; nlinarith
    set c := m 1 0 θ
    set e := m 0 1 θ
    have EV := gexp_b2 (μ := μ) q h l hI' c
    have EX := gexp_b2a (μ := μ) q h l hI' c e
    have EY := gexp_b2a2 (μ := μ) q h l hI' c e
    have EZ := gexp_ba (μ := μ) q h l hI' c e
    simp only [hb', h00'] at EV EX EY EZ
    have hV0 : 0 ≤ -(m 1 0 θ)^2 + (m 2 0 θ) := by
      have : 0 ≤ ∫ x, q x * ((h x - c)^2) ∂μ :=
        integral_nonneg fun x => mul_nonneg (hq0 θ x) (sq_nonneg _)
      rw [EV.2] at this; linarith
    have hY0 : 0 ≤ -3*(m 0 1 θ)^2*(m 1 0 θ)^2 + (m 0 1 θ)^2*(m 2 0 θ) + 4*(m 0 1 θ)*(m 1 0 θ)*(m 1 1 θ)
            - 2*(m 0 1 θ)*(m 2 1 θ) + (m 0 2 θ)*(m 1 0 θ)^2 - 2*(m 1 0 θ)*(m 1 2 θ) + (m 2 2 θ) := by
      have : 0 ≤ ∫ x, q x * ((h x - c)^2 * (l x - e)^2) ∂μ :=
        integral_nonneg fun x => mul_nonneg (hq0 θ x) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [EY.2] at this; linarith
    have hX : -2 * (-(m 1 0 θ)^2 + (m 2 0 θ)) ≤
        2*(m 0 1 θ)*(m 1 0 θ)^2 - (m 0 1 θ)*(m 2 0 θ) - 2*(m 1 0 θ)*(m 1 1 θ) + (m 2 1 θ) := by
      have := integral_mono_ae (EV.1.const_mul (-2)) EX.1 (hl.mono fun x hx => by
        have h1 := abs_le.mp hx
        have h2 : 0 ≤ q x * (h x - c)^2 := mul_nonneg (hq0 θ x) (sq_nonneg _)
        have : -2 ≤ l x - e := by linarith
        nlinarith)
      rw [integral_const_mul, EV.2, EX.2] at this; linarith
    have hCS : (-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ))^2 ≤
        (-(m 1 0 θ)^2 + (m 2 0 θ)) * (-(m 0 1 θ)^2 + (m 0 2 θ)) := by
      have hq : ∀ t : ℝ, 0 ≤ (-(m 0 1 θ)^2 + (m 0 2 θ)) * (t * t) +
          (-2 * (-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ))) * t + (-(m 1 0 θ)^2 + (m 2 0 θ)) := by
        intro t
        have E := gexp_cs (μ := μ) q h l hI' c e t
        simp only [hb', h00'] at E
        have : 0 ≤ ∫ x, q x * (((h x - c) - t * (l x - e))^2) ∂μ :=
          integral_nonneg fun x => mul_nonneg (hq0 θ x) (sq_nonneg _)
        rw [E.2] at this; linarith
      have := discrim_le_zero hq
      unfold discrim at this; nlinarith
    have hW1 : -(m 0 1 θ)^2 + (m 0 2 θ) ≤ 1 := by nlinarith
    have hW0 : 0 ≤ -(m 0 1 θ)^2 + (m 0 2 θ) := by
      have E := gexp_a2 (μ := μ) q h l hI' e
      simp only [hb', h00'] at E
      have : 0 ≤ ∫ x, q x * ((l x - e)^2) ∂μ :=
        integral_nonneg fun x => mul_nonneg (hq0 θ x) (sq_nonneg _)
      rw [E.2] at this; linarith
    have k3 : 0 ≤ (-(m 1 0 θ)^2 + (m 2 0 θ)) * (1 - (-(m 0 1 θ)^2 + (m 0 2 θ))) :=
      mul_nonneg hV0 (by linarith)
    have hηv : η = 1/10 := hηdef
    rw [hηv]
    nlinarith [hV0, hY0, hX, hCS, k3]
  have hconc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) G := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc 0 1)
    · exact fun θ _ => (hGd θ).differentiableAt.differentiableWithinAt
    · rw [hdG]; exact fun θ _ => (core θ).2.differentiableAt.differentiableWithinAt
    · intro θ hθ; exact hP2 θ hθ
  have hslope := hconc.neg.le_slope_of_hasDerivAt (x := 0) (y := 1) ⟨le_refl _, zero_le_one⟩
    ⟨zero_le_one, le_refl _⟩ zero_lt_one (hGd 0).neg
  simp only [slope_def_field, Pi.neg_apply, sub_zero, div_one] at hslope
  -- endpoints
  have hR0 : (fun x => R x - 0 * h x) = R := by funext x; simp
  have hL0 : (fun x => ℓ x - 0 * h x) = ℓ := by funext x; simp
  have hG0 : G 0 = gU μ η R ℓ := by simp only [hGdef, hR0, hL0]
  have hG1 : G 1 = gU μ η (fun x => R x - (ℓ x + ℓ' x)) ℓ' := by
    have hR1 : (fun x => R x - 1 * h x) = fun x => R x - (ℓ x + ℓ' x) := by funext x; simp [hhdef]
    have hL1 : (fun x => ℓ x - 1 * h x) = fun x => -ℓ' x := by funext x; simp only [hhdef]; ring
    simp only [hGdef, hR1, hL1, gU, gVar_neg]
  -- the derivative at 0 is minus the corrected-density average
  have hP10 : (-(m 1 0 0) + 2*2*η*(-(m 0 1 0)*(m 1 0 0) + (m 1 1 0)) + 2*η^2*(2*(m 0 1 0)^2*(m 1 0 0) - 2*(m 0 1 0)*(m 1 1 0) - (m 0 2 0)*(m 1 0 0) + (m 1 2 0))) =
      -∫ x, gCorr μ η R ℓ x * (ℓ x + ℓ' x) ∂μ := by
    have hb0 := bridge 0
    have hI0 := hI 0
    rw [hR0] at hb0 hI0
    simp only [zero_mul, sub_zero] at hb0 hI0
    have he0 : gMean μ (gEW μ η R) ℓ = m 0 1 0 := by
      have := hmean 0; rw [hR0, hL0] at this; exact this
    have hH0 : gVar μ (gEW μ η R) ℓ = -(m 0 1 0)^2 + m 0 2 0 := by
      have E := gexp_a2 (μ := μ) _ h ℓ hI0 (m 0 1 0)
      simp only [hb0, h00 0] at E
      unfold gVar; rw [he0]; unfold gMean; rw [E.2]; ring
    have E := gexp_corr (μ := μ) (gEW μ η R) h ℓ hI0 η (m 0 1 0) (-(m 0 1 0)^2 + m 0 2 0)
    simp only [hb0, h00 0] at E
    have hint : (fun x => gCorr μ η R ℓ x * (ℓ x + ℓ' x)) = fun x => gEW μ η R x *
        ((1 - 4*η*(ℓ x - m 0 1 0) - 2*η^2*((ℓ x - m 0 1 0)^2 - (-(m 0 1 0)^2 + m 0 2 0))) * h x) := by
      funext x; simp only [gCorr, gGamma, he0, hH0, hhdef]; ring
    rw [hint, E.2]; ring
  rw [hG0, hG1] at hslope
  rw [hP10] at hslope
  linarith

end MinimaxAltRegret.Main.AltBC

namespace MinimaxAltRegret.Main.AltBC2
open MinimaxAltRegret.Main

variable {d : ℕ}

lemma convex_aesm (X : Set (Point d)) (hX : convexBody X) (g : Point d → ℝ)
    (hg : ConvexOn ℝ X g) : AEStronglyMeasurable g (bodyMeasure X) := by
  have hset : interior X =ᵐ[volume] X := by
    refine (ae_eq_set.mpr ⟨?_, ?_⟩)
    · simp [Set.sdiff_eq_empty.mpr interior_subset]
    · exact measure_mono_null (fun x hx => (show x ∈ closure X \ interior X from ⟨subset_closure hx.1, hx.2⟩))
        (hX.2.1.addHaar_frontier volume)
  have : bodyMeasure X = volume.restrict (interior X) := by
    unfold bodyMeasure; exact (Measure.restrict_congr_set hset).symm
  rw [this]
  exact hg.continuousOn_interior.aestronglyMeasurable isOpen_interior.measurableSet

lemma padded_props (X : Set (Point d)) (hX : convexBody X) (T : ℕ) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) (t : ℕ) :
    AEStronglyMeasurable (continuousPadded T f t) (bodyMeasure X) ∧
      ∀ x ∈ X, |continuousPadded T f t x| ≤ 1 := by
  by_cases ht : t < T
  · simp only [continuousPadded, ht, if_true]
    refine ⟨convex_aesm X hX _ (hf t ht).1, fun x hx => ?_⟩
    have := (hf t ht).2 x hx
    exact abs_le.mpr ⟨this.1, this.2⟩
  · simp only [continuousPadded, ht, if_false]
    exact ⟨aestronglyMeasurable_const, fun x _ => by simp⟩

lemma previous_props (X : Set (Point d)) (hX : convexBody X) (T : ℕ) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) (t : ℕ) :
    AEStronglyMeasurable (continuousPrevious T f t) (bodyMeasure X) ∧
      ∀ x ∈ X, |continuousPrevious T f t x| ≤ 1 := by
  cases t with
  | zero => exact ⟨aestronglyMeasurable_const, fun x _ => by simp [continuousPrevious]⟩
  | succ t => exact padded_props X hX T f hf t

lemma score_props (X : Set (Point d)) (hX : convexBody X) (T : ℕ) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) (t : ℕ) :
    AEStronglyMeasurable (continuousScore T f t) (bodyMeasure X) ∧
      ∀ x ∈ X, |continuousScore T f t x| ≤ 2 * t := by
  constructor
  · have : continuousScore T f t = fun x =>
        -∑ s ∈ Finset.range t, (continuousPrevious T f s x + continuousPadded T f s x) := rfl
    rw [this]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun s _ =>
      (previous_props X hX T f hf s).1.add (padded_props X hX T f hf s).1).neg
  · intro x hx
    simp only [continuousScore, abs_neg]
    calc |∑ s ∈ Finset.range t, (continuousPrevious T f s x + continuousPadded T f s x)|
        ≤ ∑ s ∈ Finset.range t, |continuousPrevious T f s x + continuousPadded T f s x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.range t, (2:ℝ) := Finset.sum_le_sum fun s _ =>
          (abs_add_le _ _).trans (by linarith [(previous_props X hX T f hf s).2 x hx,
            (padded_props X hX T f hf s).2 x hx])
      _ = 2 * t := by simp; ring

lemma score_succ (T : ℕ) (f : ℕ → Point d → ℝ) (t : ℕ) :
    continuousScore T f (t+1) = fun x => continuousScore T f t x -
      (continuousPrevious T f t x + continuousPadded T f t x) := by
  funext x; simp only [continuousScore, Finset.sum_range_succ]; ring

lemma U_eq (X : Set (Point d)) (η : ℝ) (R g : Point d → ℝ) :
    continuousU X η R g = AltBC.gU (bodyMeasure X) η R g := by
  unfold continuousU AltBC.gU continuousF AltBC.gF
  rw [measureReal_def, bodyMeasure, Measure.restrict_apply_univ]
  rfl

theorem l44 (d T : ℕ) (hd : 0 < d) (hT : 0 < T)
    (X : Set (Point d)) (hX : convexBody X) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) :
    ∀ t ≤ T,
      (∫ x, continuousDensity X T f t x *
        (continuousPrevious T f t x + continuousPadded T f t x) ∂bodyMeasure X) ≤
      continuousU X (1/10) (continuousScore T f t) (continuousPrevious T f t) -
      continuousU X (1/10) (continuousScore T f (t+1)) (continuousPadded T f t) := by
  intro t _
  have hXm : MeasurableSet X := hX.1.isClosed.measurableSet
  haveI : IsFiniteMeasure (bodyMeasure X) := by
    unfold bodyMeasure; exact isFiniteMeasure_restrict.mpr hX.1.measure_lt_top.ne
  haveI : NeZero (bodyMeasure X) := by
    refine ⟨fun h0 => ?_⟩
    unfold bodyMeasure at h0
    rw [Measure.restrict_eq_zero] at h0
    exact (Measure.measure_pos_of_nonempty_interior volume hX.2.2).ne' h0
  have hmem : ∀ᵐ x ∂bodyMeasure X, x ∈ X := ae_restrict_mem hXm
  have hb : ∀ᵐ x ∂bodyMeasure X, |continuousScore T f t x| ≤ 2 * t ∧
      |continuousPrevious T f t x| ≤ 1 ∧ |continuousPadded T f t x| ≤ 1 :=
    hmem.mono fun x hx => ⟨(score_props X hX T f hf t).2 x hx,
      (previous_props X hX T f hf t).2 x hx, (padded_props X hX T f hf t).2 x hx⟩
  have key := AltBC.gen_one_step (μ := bodyMeasure X) (continuousScore T f t)
    (continuousPrevious T f t) (continuousPadded T f t) (2 * t)
    (score_props X hX T f hf t).1 (previous_props X hX T f hf t).1
    (padded_props X hX T f hf t).1 hb
  rw [U_eq, U_eq, score_succ]
  exact key

end MinimaxAltRegret.Main.AltBC2

open MinimaxAltRegret.Main in
theorem solution (d T : ℕ) (hd : 0 < d) (hT : 0 < T)
    (X : Set (Point d)) (hX : convexBody X) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) :
    ∀ t ≤ T,
      (∫ x, continuousDensity X T f t x *
        (continuousPrevious T f t x + continuousPadded T f t x) ∂bodyMeasure X) ≤
      continuousU X (1/10) (continuousScore T f t) (continuousPrevious T f t) -
      continuousU X (1/10) (continuousScore T f (t+1)) (continuousPadded T f t) :=
  MinimaxAltRegret.Main.AltBC2.l44 d T hd hT X hX f hf
