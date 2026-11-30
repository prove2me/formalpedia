-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_margin_sloppy_cover_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:57:07.217536+00:00
-- url     : https://prove2.me/submissions/2c7eb3f3-ac3a-466f-bde4-f6809e52cca2

import Mathlib
import Theorems.hex_71.hex_75.Thm_MohriFoML_OnlineToBatch_hoeffding_lemma

open MeasureTheory

namespace SCAux

theorem hoeff_fin {ι : Type*} (s : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i = 1) (Z : ι → ℝ) (lo hi : ℝ) (hlh : lo < hi)
    (hZ : ∀ i ∈ s, lo ≤ Z i ∧ Z i ≤ hi) (hmean : ∑ i ∈ s, q i * Z i = 0) (t : ℝ) (ht : 0 < t) :
    ∑ i ∈ s, q i * Real.exp (t * Z i) ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace s := ⊤
  have hsum : ∑ i : s, ENNReal.ofReal (q i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (i : s) _ => hq i i.2)]
    rw [Finset.sum_coe_sort s (fun i => q i), hs, ENNReal.ofReal_one]
  let μ : Measure s := (PMF.ofFintype (fun i : s => ENNReal.ofReal (q i)) hsum).toMeasure
  have hint : ∀ g : ι → ℝ, ∫ i, g (i : ι) ∂μ = ∑ i ∈ s, q i * g i := by
    intro g
    rw [integral_fintype]
    swap; · exact Integrable.of_finite
    rw [← Finset.sum_coe_sort s (fun i => q i * g i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 1
    simp only [μ, Measure.real]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i i.2)]
  have hH := MohriFoML.OnlineToBatch.hoeffding_lemma (μ := μ) (fun i : s => Z i) lo hi
    (measurable_from_top) (by rw [hint Z]; simpa using hmean) hlh (fun i => hZ i i.2) t ht
  rw [hint (fun i => Real.exp (t * Z i))] at hH
  exact hH

lemma lse_shift {ℓ : ℕ} (hℓ : 0 < ℓ) (η c : ℝ) (hη : 0 < η) (a b : Fin ℓ → ℝ)
    (hab : ∀ s, a s ≤ b s + c) :
    (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s)) ≤
      (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s)) + c := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have hB : 0 < (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s) :=
    mul_pos (by positivity) (Finset.sum_pos (fun s _ => Real.exp_pos _) hne)
  have hA : 0 < (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s) :=
    mul_pos (by positivity) (Finset.sum_pos (fun s _ => Real.exp_pos _) hne)
  have hle : (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s) ≤
      Real.exp (η * c) * ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s)) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 1 / (ℓ : ℝ))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [hab s]
  have := Real.log_le_log hA hle
  rw [Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp] at this
  have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / η)
  calc (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s))
      ≤ 1 / η * (η * c + Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s))) := h2
    _ = _ := by field_simp; ring


lemma lemma5 {Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1)
    (f g : Fin ℓ → ℝ) (hg : ∀ s, |g s| ≤ 1) (ε : ℝ) (hfg : ∀ s, |f s - g s| ≤ ε)
    (η η' : ℝ) (hη : 0 < η) (hη' : 0 < η')
    (h4 : ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
      |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
        (-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (Mr s * fx s)))))| ≤ ε)
    (y : Y) :
    |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M y s * f s))))) -
        (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
          (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s)))))) -
      (1 / 2) * ((-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (M y s * g s))))) -
        (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
          (fun r => -(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-(η' * (M r s * g s))))))| ≤ 2 * ε := by
  set nf : Y → ℝ := fun r =>
    -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s)))) with hnf
  set ng0 : Y → ℝ := fun r =>
    -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * g s)))) with hng0
  set ng : Y → ℝ := fun r =>
    -(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (M r s * g s)))) with hng
  -- Lipschitz in f at fixed scale
  have hlip : ∀ r, |nf r - ng0 r| ≤ ε := by
    intro r
    have hrw : ∀ u : Fin ℓ → ℝ, (∑ s, Real.exp (-(η * (M r s * u s)))) =
        ∑ s, Real.exp (η * (-(M r s * u s))) := fun u =>
      Finset.sum_congr rfl fun s _ => by ring_nf
    have k : ∀ s, |M r s * f s - M r s * g s| ≤ ε := by
      intro s
      rw [← mul_sub, abs_mul]
      calc |M r s| * |f s - g s| ≤ 1 * ε :=
            mul_le_mul (hM r s) (hfg s) (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have a1 := lse_shift hℓ η ε hη (fun s => -(M r s * f s)) (fun s => -(M r s * g s))
      (fun s => by have := abs_le.1 (k s); linarith)
    have a2 := lse_shift hℓ η ε hη (fun s => -(M r s * g s)) (fun s => -(M r s * f s))
      (fun s => by have := abs_le.1 (k s); linarith)
    simp only [hnf, hng0, hrw]
    rw [abs_le]; constructor <;> linarith
  have hscale : ∀ r, |ng0 r - ng r| ≤ ε := fun r => h4 (M r) g (hM r) hg
  have hall : ∀ r, |nf r - ng r| ≤ 2 * ε := by
    intro r
    calc |nf r - ng r| = |(nf r - ng0 r) + (ng0 r - ng r)| := by ring_nf
      _ ≤ |nf r - ng0 r| + |ng0 r - ng r| := abs_add_le _ _
      _ ≤ ε + ε := add_le_add (hlip r) (hscale r)
      _ = 2 * ε := by ring
  have hne := Finset.univ_nontrivial.erase_nonempty (a := y) (s := (Finset.univ : Finset Y))
  have hsup1 : (Finset.univ.erase y).sup' hne nf ≤ (Finset.univ.erase y).sup' hne ng + 2 * ε := by
    apply Finset.sup'_le
    intro r hr
    have := (abs_le.1 (hall r)).2
    have h2 := Finset.le_sup' ng hr
    linarith
  have hsup2 : (Finset.univ.erase y).sup' hne ng ≤ (Finset.univ.erase y).sup' hne nf + 2 * ε := by
    apply Finset.sup'_le
    intro r hr
    have := (abs_le.1 (hall r)).1
    have h2 := Finset.le_sup' nf hr
    linarith
  have hy := abs_le.1 (hall y)
  change |(1 / 2) * (nf y - (Finset.univ.erase y).sup' hne nf) -
    (1 / 2) * (ng y - (Finset.univ.erase y).sup' hne ng)| ≤ 2 * ε
  rw [abs_le]; constructor <;> linarith


lemma sum_prod_pow {J : Type*} [Fintype J] (N : ℕ) (φ : J → ℝ) :
    ∑ g : Fin N → J, ∏ k, φ (g k) = (∑ j, φ j) ^ N := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]

/-- one-sided Hoeffding tail for an average of `N` i.i.d. draws from a finite distribution -/
lemma tail {J : Type*} [Fintype J] (N : ℕ) (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j)
    (hα1 : ∑ j, α j = 1) (Z : J → ℝ) (lo : ℝ) (hZ : ∀ j, lo ≤ Z j ∧ Z j ≤ lo + 2)
    (hmean : ∑ j, α j * Z j = 0) (ε : ℝ) (hε : 0 < ε) :
    ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (-(N * ε ^ 2 / 2)) := by
  have hH := hoeff_fin (Finset.univ : Finset J) α (fun j _ => hα0 j) hα1 Z lo (lo + 2)
    (by linarith) (fun j _ => hZ j) hmean ε hε
  have hH' : ∑ j, α j * Real.exp (ε * Z j) ≤ Real.exp (ε ^ 2 / 2) := by
    convert hH using 2; ring
  have hind : ∀ g : Fin N → J, (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (ε * (∑ k, Z (g k) - N * ε)) := by
    intro g
    split_ifs with h
    · rw [← Real.exp_zero]; apply Real.exp_le_exp.2
      exact mul_nonneg hε.le (by linarith)
    · exact (Real.exp_pos _).le
  calc ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0)
      ≤ ∑ g : Fin N → J, (∏ k, α (g k)) * Real.exp (ε * (∑ k, Z (g k) - N * ε)) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hind g)
          (Finset.prod_nonneg fun k _ => hα0 _)
    _ = Real.exp (-(N * ε ^ 2)) * ∑ g : Fin N → J, ∏ k, (α (g k) * Real.exp (ε * Z (g k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        rw [show ε * (∑ k, Z (g k) - N * ε) = ∑ k, ε * Z (g k) + -(N * ε ^ 2) by
          rw [← Finset.mul_sum]; ring, Real.exp_add]
        ring
    _ = Real.exp (-(N * ε ^ 2)) * (∑ j, α j * Real.exp (ε * Z j)) ^ N := by
        rw [sum_prod_pow N (fun j => α j * Real.exp (ε * Z j))]
    _ ≤ Real.exp (-(N * ε ^ 2)) * Real.exp (ε ^ 2 / 2) ^ N := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hα0 j) (Real.exp_pos _).le) hH' N
    _ = Real.exp (-(N * ε ^ 2 / 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end SCAux

open SCAux in
theorem solution {Y J : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] [Fintype J]
    {m ℓ N : ℕ} (hℓ : 0 < ℓ) (hN : 0 < N)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1) (y : Fin m → Y)
    (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j) (hα1 : ∑ j, α j = 1)
    (h : J → Fin m → Fin ℓ → ℝ) (hh : ∀ j i s, h j i s = 1 ∨ h j i s = -1)
    (ε η η' : ℝ) (hε : 0 < ε) (hη : 0 < η) (hη' : 0 < η')
    (h4 : ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
      |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
        (-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (Mr s * fx s)))))| ≤ ε) :
    ∃ g : Fin N → J,
      ((Finset.univ.filter fun i : Fin m => 2 * ε <
        |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η * (M (y i) s * ∑ j, α j * h j i s))))) -
            (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
              (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
                ∑ s, Real.exp (-(η * (M r s * ∑ j, α j * h j i s)))))) -
          (1 / 2) * ((-(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η' * (M (y i) s * ((1 / (N : ℝ)) * ∑ k, h (g k) i s)))))) -
            (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
              (fun r => -(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
                ∑ s, Real.exp (-(η' * (M r s * ((1 / (N : ℝ)) * ∑ k, h (g k) i s)))))))|).card : ℝ)
        / m ≤ 2 * ℓ * Real.exp (-(N * ε ^ 2 / 2)) := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set F : Fin m → Fin ℓ → ℝ := fun i s => ∑ j, α j * h j i s with hF
  set G : (Fin N → J) → Fin m → Fin ℓ → ℝ := fun g i s => (1 / (N : ℝ)) * ∑ k, h (g k) i s
    with hG
  have hhb : ∀ j i s, |h j i s| ≤ 1 := fun j i s => by rcases hh j i s with e | e <;> simp [e]
  have hGb : ∀ g i s, |G g i s| ≤ 1 := by
    intro g i s
    simp only [hG]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / N)]
    calc 1 / (N : ℝ) * |∑ k, h (g k) i s| ≤ 1 / N * ∑ k : Fin N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => hhb _ _ _)) (by positivity)
      _ = 1 := by simp; field_simp
  have hFb : ∀ i s, |F i s| ≤ 1 := by
    intro i s
    calc |F i s| ≤ ∑ j, |α j * h j i s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, α j := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hα0 j)]
          exact mul_le_of_le_one_right (hα0 j) (hhb j i s)
      _ = 1 := hα1
  -- the counting function
  set cnt : (Fin N → J) → ℕ := fun g => (Finset.univ.filter fun i : Fin m => 2 * ε <
      |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-(η * (M (y i) s * F i s))))) -
          (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η * (M r s * F i s)))))) -
        (1 / 2) * ((-(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-(η' * (M (y i) s * G g i s))))) -
          (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η' * (M r s * G g i s))))))|).card with hcnt
  -- per-point indicator bound
  set Z : Fin m → Fin ℓ → J → ℝ := fun i s j => h j i s - F i s with hZ
  set up : (Fin N → J) → Fin m → Fin ℓ → ℝ :=
    fun g i s => if N * ε < ∑ k, Z i s (g k) then 1 else 0 with hup
  set dn : (Fin N → J) → Fin m → Fin ℓ → ℝ :=
    fun g i s => if N * ε < ∑ k, (fun j => -Z i s j) (g k) then 1 else 0 with hdn
  have hcntle : ∀ g, (cnt g : ℝ) ≤ ∑ i, ∑ s, (up g i s + dn g i s) := by
    intro g
    have hsub : ∀ i, (2 * ε < |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-(η * (M (y i) s * F i s))))) -
          (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η * (M r s * F i s)))))) -
        (1 / 2) * ((-(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-(η' * (M (y i) s * G g i s))))) -
          (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η' * (M r s * G g i s))))))|) →
        1 ≤ ∑ s, (up g i s + dn g i s) := by
      intro i hi
      by_contra hc
      push Not at hc
      have hall : ∀ s, |F i s - G g i s| ≤ ε := by
        intro s
        by_contra hs
        push Not at hs
        have hdiff : G g i s - F i s = (1 / (N : ℝ)) * ∑ k, Z i s (g k) := by
          simp only [hG, hZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp
        have hone : 1 ≤ up g i s + dn g i s := by
          rcases lt_abs.1 hs with h1 | h1
          · have : N * ε < ∑ k, (fun j => -Z i s j) (g k) := by
              simp only [Finset.sum_neg_distrib]
              have : ∑ k, Z i s (g k) = N * (G g i s - F i s) := by
                rw [hdiff]; field_simp
              rw [this]; nlinarith
            simp only [hdn, if_pos this]
            have : 0 ≤ up g i s := by simp only [hup]; split_ifs <;> norm_num
            linarith
          · have : N * ε < ∑ k, Z i s (g k) := by
              have : ∑ k, Z i s (g k) = N * (G g i s - F i s) := by
                rw [hdiff]; field_simp
              rw [this]; nlinarith
            simp only [hup, if_pos this]
            have : 0 ≤ dn g i s := by simp only [hdn]; split_ifs <;> norm_num
            linarith
        have hnn : ∀ s', 0 ≤ up g i s' + dn g i s' := by
          intro s'; simp only [hup, hdn]; split_ifs <;> norm_num
        have := Finset.single_le_sum (fun s' _ => hnn s') (Finset.mem_univ s)
        linarith
      have := lemma5 ℓ hℓ M hM (F i) (G g i) (hGb g i) ε hall η η' hη hη' h4 (y i)
      linarith
    have hnn : ∀ i, 0 ≤ ∑ s, (up g i s + dn g i s) := by
      intro i; refine Finset.sum_nonneg fun s _ => ?_
      simp only [hup, hdn]; split_ifs <;> norm_num
    calc (cnt g : ℝ) = ∑ i ∈ Finset.univ.filter _, (1 : ℝ) := by
          simp only [hcnt, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ.filter _, ∑ s, (up g i s + dn g i s) :=
          Finset.sum_le_sum fun i hi => hsub i (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i, ∑ s, (up g i s + dn g i s) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => hnn i
  -- expectation over g
  set w : (Fin N → J) → ℝ := fun g => ∏ k, α (g k) with hw
  have hw0 : ∀ g, 0 ≤ w g := fun g => Finset.prod_nonneg fun k _ => hα0 _
  have hw1 : ∑ g, w g = 1 := by
    simp only [hw]; rw [sum_prod_pow N α, hα1, one_pow]
  have hmeanZ : ∀ i s, ∑ j, α j * Z i s j = 0 := by
    intro i s
    simp only [hZ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα1, one_mul, hF]
    ring
  have hexp : ∑ g, w g * (cnt g : ℝ) ≤ m * ℓ * (2 * Real.exp (-(N * ε ^ 2 / 2))) := by
    calc ∑ g, w g * (cnt g : ℝ) ≤ ∑ g, w g * ∑ i, ∑ s, (up g i s + dn g i s) :=
          Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hcntle g) (hw0 g)
      _ = ∑ i, ∑ s, (∑ g, w g * up g i s + ∑ g, w g * dn g i s) := by
          simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ ∑ i : Fin m, ∑ s : Fin ℓ, (Real.exp (-(N * ε ^ 2 / 2)) + Real.exp (-(N * ε ^ 2 / 2))) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => add_le_add ?_ ?_
          · exact tail N α hα0 hα1 (Z i s) (-1 - F i s)
              (fun j => by have := abs_le.1 (hhb j i s); simp only [hZ]; constructor <;> linarith)
              (hmeanZ i s) ε hε
          · exact tail N α hα0 hα1 (fun j => -Z i s j) (-1 + F i s)
              (fun j => by have := abs_le.1 (hhb j i s); simp only [hZ]; constructor <;> linarith)
              (by simp only [mul_neg, Finset.sum_neg_distrib, hmeanZ, neg_zero]) ε hε
      _ = m * ℓ * (2 * Real.exp (-(N * ε ^ 2 / 2))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- choose a minimizer
  have hJ : Nonempty J := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simp at hα1
  obtain ⟨g0, -, hg0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin N → J)) cnt
    Finset.univ_nonempty
  refine ⟨g0, ?_⟩
  have hle : (cnt g0 : ℝ) ≤ ∑ g, w g * (cnt g : ℝ) := by
    calc (cnt g0 : ℝ) = ∑ g, w g * (cnt g0 : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun g _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast hg0 g (Finset.mem_univ g)) (hw0 g)
  change (cnt g0 : ℝ) / m ≤ _
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp; positivity
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_iff₀ hmR]
    nlinarith
