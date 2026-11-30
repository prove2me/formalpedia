-- Prove2me | solution 1 for exists_test_gram
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:21.964972+00:00
-- url     : https://prove2.me/submissions/88108fe6-da4b-4f22-a8e3-389a5a5f77c1

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e6.hex_cb.Thm_exists_test_approx
public import Theorems.hex_1c.hex_b0.Thm_greenPot_test_smooth
public import Theorems.hex_64.hex_2e.Thm_cutB_mul_smooth_test
public import Theorems.hex_46.hex_ee.Thm_cut_gram_close
public import Theorems.hex_7c.hex_3a.Thm_w_gram_close
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_b5.hex_df.Thm_greenPot_test


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (horth : ∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0)
    (heig : ∀ i < m, greenOp hw.meas hw.bound (e i) = μ i • e i ∧ 0 < μ i)
    {j : ℕ} (hjm : j ≤ m) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : Fin j → ℂ → ℝ, (∀ i, ψ i ∈ testFunctions (ball (0 : ℂ) 1)) ∧
      (∀ i l, |gramE ψ i l - if i = l then μ i else 0| ≤ η) ∧
      (∀ i l, |gramM a ψ i l - if i = l then μ i ^ 2 else 0| ≤ η) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hw.bound 0 (mem_ball_self one_pos))
  have hC0 : 0 ≤ gramConst A := by unfold gramConst; positivity
  set δ := min 1 (η / (2 * (gramConst A + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hCδ : gramConst A * δ ≤ η / 2 := by
    have h1 : δ ≤ η / (2 * (gramConst A + 1)) := min_le_right _ _
    calc gramConst A * δ ≤ gramConst A * (η / (2 * (gramConst A + 1))) :=
          mul_le_mul_of_nonneg_left h1 hC0
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have happrox : ∀ i : Fin j, ∃ q ∈ testFunctions (ball (0 : ℂ) 1),
      ∫ x in ball (0 : ℂ) 1, (q x - a x * e i x) ^ 2 ≤ δ ^ 2 := by
    intro i
    obtain ⟨q, hq, hqd⟩ := exists_test_approx
      (memLp_mul_weight hw.meas hw.bound (Lp.memLp (e i))) (pow_pos hδ0 2)
    refine ⟨q, hq, le_of_eq_of_le ?_ hqd⟩
    congr 1; funext x; ring
  choose q hq hqd using happrox
  choose R hR1 hRs using fun i => greenPot_test_smooth (hq i)
  have hrho : ∀ z ∈ ball (0 : ℂ) 1, |(fun η => a η ^ 2) z| ≤ A ^ 2 := fun z hz => by
    simp only [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hw.bound z hz) 2
  choose K hK0 hK using fun i l => cut_gram_close (greenPot_test (hq i)).1
    (greenPot_test (hq l)).1 hw.smooth.continuousOn hrho
  set Kt := ∑ i, ∑ l, K i l with hKt
  have hKle : ∀ i l, K i l ≤ Kt := fun i l =>
    (Finset.single_le_sum (fun l _ => hK0 i l) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun i => ∑ l, K i l)
        (fun i _ => Finset.sum_nonneg fun l _ => hK0 i l) (Finset.mem_univ i))
  have hKt0 : 0 ≤ Kt := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hK0 i l
  set t := min (1 / 2) (η / (2 * (Kt + 1))) with htdef
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht2 : t ≤ 1 / 2 := min_le_left _ _
  have hKtη : ∀ i l, K i l * t ≤ η / 2 := by
    intro i l
    have h1 : t ≤ η / (2 * (Kt + 1)) := min_le_right _ _
    calc K i l * t ≤ Kt * (η / (2 * (Kt + 1))) :=
          mul_le_mul (hKle i l) h1 ht0.le hKt0
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hif : ∀ i l : Fin j, ∀ x y : ℝ,
      (if (i : ℕ) = l then x else y) = if i = l then x else y := by
    intro i l x y; simp only [Fin.val_inj]
  refine ⟨fun i x => cutB t x * greenPot (q i) x,
    fun i => cutB_mul_smooth_test (hR1 i) (hRs i) ht0, ?_, ?_⟩
  · intro i l
    obtain ⟨h1, -⟩ := hK i l t ht0 ht2
    obtain ⟨h2, -⟩ := w_gram_close hw horth heig (i.2.trans_le hjm) (l.2.trans_le hjm)
      (hq i) (hq l) hδ0.le hδ1 (hqd i) (hqd l)
    rw [hif] at h2
    unfold gramE
    calc _ ≤ _ := abs_sub_le _ _ _
      _ ≤ η / 2 + η / 2 := add_le_add (h1.trans (hKtη i l)) (h2.trans hCδ)
      _ = η := by ring
  · intro i l
    obtain ⟨-, h1⟩ := hK i l t ht0 ht2
    obtain ⟨-, h2⟩ := w_gram_close hw horth heig (i.2.trans_le hjm) (l.2.trans_le hjm)
      (hq i) (hq l) hδ0.le hδ1 (hqd i) (hqd l)
    rw [hif] at h2
    unfold gramM
    calc _ ≤ _ := abs_sub_le _ _ _
      _ ≤ η / 2 + η / 2 := add_le_add (h1.trans (hKtη i l)) (h2.trans hCδ)
      _ = η := by ring
