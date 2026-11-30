-- Prove2me | solution 1 for GaussProcSparsify.Optimal.Euler.endpoint_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:54:21.428385+00:00
-- url     : https://prove2.me/submissions/0c49523e-84e5-4a30-9f63-e5e4fab8e098

import Mathlib
import Theorems.hex_ac.hex_08.Thm_GaussProcSparsify_Optimal_Euler_one_step
import Theorems.hex_cd.hex_58.Thm_GaussProcSparsify_Optimal_Euler_drift_bound

open MeasureTheory Filter Topology
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

namespace F5

lemma lse_le_of_le {ι : Type} [Fintype ι] [Nonempty ι] {β : ℝ} (hβ : 0 < β) {x y : ι → ℝ}
    {d : ℝ} (h : ∀ i, x i ≤ y i + d) : lse β x ≤ lse β y + d := by
  unfold lse
  have hpos : 0 < ∑ i, Real.exp (β * y i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hxpos : 0 < ∑ i, Real.exp (β * x i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have h1 : ∑ i, Real.exp (β * x i) ≤ Real.exp (β * d) * ∑ i, Real.exp (β * y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (h i) hβ.le
    linarith
  have := Real.log_le_log hxpos h1
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at this
  rw [div_add' _ _ _ hβ.ne', div_le_div_iff_of_pos_right hβ]
  linarith

lemma cont_lse {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (p : ι → Vec n)
    (c : ι → ℝ) : Continuous (fun g : Vec n => lse β (fun i => inner ℝ g (p i) + c i)) := by
  unfold lse
  apply Continuous.div_const
  apply Continuous.log
  · fun_prop
  · intro g
    exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'

lemma tele {n : ℕ} (f : ℕ → Vec n → ℝ)
    (hf : ∀ k, AEStronglyMeasurable (f k) (gaussian n)) (K : ℕ) :
    eLpNorm (fun g => f K g - f 0 g) 2 (gaussian n) ≤
      ∑ k ∈ Finset.range K, eLpNorm (fun g => f (k + 1) g - f k g) 2 (gaussian n) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    calc eLpNorm (fun g => f (K + 1) g - f 0 g) 2 (gaussian n)
        = eLpNorm ((fun g => f (K + 1) g - f K g) + (fun g => f K g - f 0 g)) 2 (gaussian n) := by
          congr 1; ext g; simp
      _ ≤ eLpNorm (fun g => f (K + 1) g - f K g) 2 (gaussian n) +
            eLpNorm (fun g => f K g - f 0 g) 2 (gaussian n) :=
          eLpNorm_add_le ((hf _).sub (hf _)) ((hf _).sub (hf _)) (by norm_num)
      _ ≤ _ := by rw [add_comm]; gcongr

/-- Euler scheme for the shift ODE with step `1/K`. -/
noncomputable def eul {n : ℕ} {ι : Type} [Fintype ι] (β : ℝ) (t u : ι → Vec n) (K : ℕ) :
    ℕ → ι → ℝ
  | 0 => 0
  | k + 1 => fun i => eul β t u K k i +
      (1 / (K : ℝ)) * drift β (fun r => t r - ((k : ℝ) * (1 / (K : ℝ))) • u r) (eul β t u K k) u i

lemma eul_zero_of {n : ℕ} {ι : Type} [Fintype ι] (β : ℝ) (t u : ι → Vec n) (K : ℕ) (i : ι)
    (hi : u i = 0) : ∀ k, eul β t u K k i = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eul, ih, drift, hi, inner_zero_right, mul_zero, integral_zero, zero_div, add_zero]


lemma eul_bound {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (t u : ι → Vec n) {ε D : ℝ} (hu : ∀ i, ‖u i‖ ≤ ε) (hD0 : 0 ≤ D)
    (hP : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ i r, ‖(t i - θ • u i) - (t r - θ • u r)‖ ≤ D)
    (K : ℕ) (hK : 0 < K) :
    ∀ k, k ≤ K → ∀ i, |eul β t u K k i| ≤ k * (1 / (K : ℝ)) * (ε ^ 2 / 2 + β * D * ε) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  intro k
  induction k with
  | zero => intro _ i; simp [eul]
  | succ k ih =>
    intro hk i
    have hk' : k ≤ K := by omega
    have hθ0 : (0 : ℝ) ≤ (k : ℝ) * (1 / (K : ℝ)) := by positivity
    have hθ1 : (k : ℝ) * (1 / (K : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hKr]; exact_mod_cast hk'
    have hdb := GaussProcSparsify.Optimal.Euler.drift_bound β hβ
      (fun r => t r - ((k : ℝ) * (1 / (K : ℝ))) • u r) (eul β t u K k) u D
      (fun i r => hP _ hθ0 hθ1 i r) i
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hu i)
    have hui := hu i
    have hM : ‖u i‖ ^ 2 / 2 + β * D * ‖u i‖ ≤ ε ^ 2 / 2 + β * D * ε := by
      have h1 : ‖u i‖ ^ 2 ≤ ε ^ 2 := by gcongr
      have h2 : β * D * ‖u i‖ ≤ β * D * ε := by
        apply mul_le_mul_of_nonneg_left hui; positivity
      linarith
    have ihi := ih hk' i
    simp only [eul]
    calc |eul β t u K k i + 1 / (K : ℝ) * drift β (fun r => t r - ((k : ℝ) * (1 / (K : ℝ))) • u r)
            (eul β t u K k) u i|
        ≤ |eul β t u K k i| + 1 / (K : ℝ) * |drift β (fun r => t r - ((k : ℝ) * (1 / (K : ℝ))) • u r)
            (eul β t u K k) u i| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (K : ℝ))]
      _ ≤ k * (1 / (K : ℝ)) * (ε ^ 2 / 2 + β * D * ε) + 1 / (K : ℝ) * (ε ^ 2 / 2 + β * D * ε) := by
          gcongr
          exact hdb.trans hM
      _ = ((k + 1 : ℕ) : ℝ) * (1 / (K : ℝ)) * (ε ^ 2 / 2 + β * D * ε) := by push_cast; ring

end F5

theorem solution {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (t u : ι → Vec n) (ε : ℝ) (hε : 0 < ε) (hu : ∀ i, ‖u i‖ ≤ ε) (β : ℝ) (hβ : 0 < β) :
    ∃ b : ι → ℝ, (∀ i, u i = 0 → b i = 0) ∧
      eLpNorm (fun g => lse β (fun i => inner ℝ g (t i - u i) + b i) -
          lse β (fun i => inner ℝ g (t i))) 2 (gaussian n) ≤ ENNReal.ofReal ε := by
  classical
  have : IsProbabilityMeasure (gaussian n) := by unfold gaussian; infer_instance
  set D : ℝ := (∑ i, ∑ r, ‖t i - t r‖) + 2 * ε with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hP : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ i r, ‖(t i - θ • u i) - (t r - θ • u r)‖ ≤ D := by
    intro θ h0 h1 i r
    have e1 : (t i - θ • u i) - (t r - θ • u r) = (t i - t r) - θ • (u i - u r) := by
      rw [smul_sub]; abel
    rw [e1]
    have h2 : ‖t i - t r‖ ≤ ∑ i, ∑ r, ‖t i - t r‖ := by
      have a1 : ‖t i - t r‖ ≤ ∑ r, ‖t i - t r‖ :=
        Finset.single_le_sum (f := fun r => ‖t i - t r‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ r)
      have a2 : ∑ r, ‖t i - t r‖ ≤ ∑ i, ∑ r, ‖t i - t r‖ :=
        Finset.single_le_sum (f := fun i => ∑ r, ‖t i - t r‖) (fun _ _ => Finset.sum_nonneg
          (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
      linarith
    have h3 : ‖θ • (u i - u r)‖ ≤ 2 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      have : ‖u i - u r‖ ≤ 2 * ε := (norm_sub_le _ _).trans (by linarith [hu i, hu r])
      calc θ * ‖u i - u r‖ ≤ 1 * ‖u i - u r‖ := by gcongr
        _ ≤ 2 * ε := by linarith
    calc ‖(t i - t r) - θ • (u i - u r)‖ ≤ ‖t i - t r‖ + ‖θ • (u i - u r)‖ := norm_sub_le _ _
      _ ≤ D := by rw [hDdef]; linarith
  obtain ⟨B0, hB0⟩ := GaussProcSparsify.Optimal.Euler.one_step (n := n) (ι := ι) β ε D hβ hε.le hD0
  set B : ℝ := max B0 0 with hBdef
  have hB0' : 0 ≤ B := le_max_right _ _
  set M0 : ℝ := ε ^ 2 / 2 + β * D * ε with hM0
  have hM0' : 0 ≤ M0 := by positivity
  -- softmax along the scheme
  let F : ℕ → ℕ → Vec n → ℝ := fun K k g =>
    lse β (fun i => inner ℝ g (t i - ((k : ℝ) * (1 / (K : ℝ))) • u i) + F5.eul β t u K k i)
  let G : (ι → ℝ) → Vec n → ℝ := fun c g => lse β (fun i => inner ℝ g (t i - u i) + c i)
  let F0 : Vec n → ℝ := fun g => lse β (fun i => inner ℝ g (t i))
  have hFm : ∀ K k, AEStronglyMeasurable (F K k) (gaussian n) := fun K k =>
    (F5.cont_lse β (fun i => t i - ((k : ℝ) * (1 / (K : ℝ))) • u i) _).aestronglyMeasurable
  have hGm : ∀ c, AEStronglyMeasurable (G c) (gaussian n) := fun c =>
    (F5.cont_lse β (fun i => t i - u i) c).aestronglyMeasurable
  have hF0m : AEStronglyMeasurable F0 (gaussian n) := by
    have := (F5.cont_lse β t (fun _ => 0)).aestronglyMeasurable (μ := gaussian n)
    simpa using this
  -- one step
  have hstep : ∀ K : ℕ, 0 < K → ∀ k, k < K →
      eLpNorm (fun g => F K (k + 1) g - F K k g) 2 (gaussian n) ≤
        ENNReal.ofReal (1 / (K : ℝ) * ε + (1 / (K : ℝ)) ^ 2 * B) := by
    intro K hK k hk
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have hθ0 : (0 : ℝ) ≤ (k : ℝ) * (1 / (K : ℝ)) := by positivity
    have hθ1 : (k : ℝ) * (1 / (K : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hKr]; exact_mod_cast hk.le
    have hh1 : 1 / (K : ℝ) ≤ 1 := by
      rw [div_le_one hKr]; exact_mod_cast hK
    have := hB0 (fun r => t r - ((k : ℝ) * (1 / (K : ℝ))) • u r) u (F5.eul β t u K k) hu
      (fun i r => hP _ hθ0 hθ1 i r) (1 / (K : ℝ)) (by positivity) hh1
    refine le_trans (le_of_eq ?_) (this.trans (ENNReal.ofReal_le_ofReal ?_))
    · congr 1
      funext g
      simp only [F, F5.eul]
      congr 2
      funext i
      congr 2
      push_cast
      rw [add_mul, one_mul, add_smul]
      abel
    · have : B0 ≤ B := le_max_left _ _
      gcongr
  -- endpoint estimate for each K ≥ 1
  have hK : ∀ K : ℕ, 0 < K →
      eLpNorm (fun g => G (F5.eul β t u K K) g - F0 g) 2 (gaussian n) ≤
        ENNReal.ofReal (ε + B / K) := by
    intro K hK
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have htel := F5.tele (F K) (hFm K) K
    have e1 : (fun g => F K K g - F K 0 g) = (fun g => G (F5.eul β t u K K) g - F0 g) := by
      funext g
      have : (K : ℝ) * (1 / (K : ℝ)) = 1 := by field_simp
      simp only [F, G, F0, this, one_smul]
      simp [F5.eul]
    rw [e1] at htel
    refine htel.trans ?_
    calc ∑ k ∈ Finset.range K, eLpNorm (fun g => F K (k + 1) g - F K k g) 2 (gaussian n)
        ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (1 / (K : ℝ) * ε + (1 / (K : ℝ)) ^ 2 * B) :=
          Finset.sum_le_sum fun k hk => hstep K hK k (Finset.mem_range.1 hk)
      _ = ENNReal.ofReal (ε + B / K) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  -- pointwise Lipschitz bound of G in c
  have hGlip : ∀ b c : ι → ℝ, eLpNorm (fun g => G b g - G c g) 2 (gaussian n) ≤
      ENNReal.ofReal (∑ i, |b i - c i|) := by
    intro b c
    refine (eLpNorm_le_of_ae_bound (C := ∑ i, |b i - c i|) (Filter.Eventually.of_forall fun g => ?_)).trans
      (by simp)
    have hd : ∀ i, |b i - c i| ≤ ∑ i, |b i - c i| := fun i =>
      Finset.single_le_sum (f := fun i => |b i - c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h1 : G b g ≤ G c g + ∑ i, |b i - c i| := F5.lse_le_of_le hβ fun i => by
      have := (le_abs_self (b i - c i)).trans (hd i); linarith
    have h2 : G c g ≤ G b g + ∑ i, |b i - c i| := F5.lse_le_of_le hβ fun i => by
      have := (neg_abs_le (b i - c i)).trans' (le_refl _)
      have := hd i; linarith [neg_abs_le (b i - c i)]
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  -- compactness
  let A : ℕ → ι → ℝ := fun j => F5.eul β t u (j + 1) (j + 1)
  have hA : ∀ j, A j ∈ Set.univ.pi (fun _ : ι => Set.Icc (-M0) M0) := by
    intro j
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
    intro i
    have := F5.eul_bound hβ t u hu hD0 hP (j + 1) (by omega) (j + 1) le_rfl i
    have e : ((j + 1 : ℕ) : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) = 1 := by field_simp
    rw [e, one_mul] at this
    exact abs_le.1 this
  obtain ⟨b, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi (fun _ : ι => isCompact_Icc (a := -M0) (b := M0))).tendsto_subseq hA
  refine ⟨b, ?_, ?_⟩
  · intro i hi
    have h1 : Tendsto (fun j => (A ∘ φ) j i) atTop (𝓝 (b i)) :=
      ((continuous_apply i).tendsto b).comp hlim
    have h2 : (fun j => (A ∘ φ) j i) = fun _ => 0 := by
      funext j; exact F5.eul_zero_of β t u _ i hi _
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  · -- bound along the subsequence
    have hbound : ∀ j, eLpNorm (fun g => G b g - F0 g) 2 (gaussian n) ≤
        ENNReal.ofReal ((∑ i, |b i - A (φ j) i|) + (ε + B / ((φ j : ℝ) + 1))) := by
      intro j
      calc eLpNorm (fun g => G b g - F0 g) 2 (gaussian n)
          = eLpNorm ((fun g => G b g - G (A (φ j)) g) + (fun g => G (A (φ j)) g - F0 g)) 2
              (gaussian n) := by congr 1; funext g; simp
        _ ≤ eLpNorm (fun g => G b g - G (A (φ j)) g) 2 (gaussian n) +
              eLpNorm (fun g => G (A (φ j)) g - F0 g) 2 (gaussian n) :=
            eLpNorm_add_le ((hGm _).sub (hGm _)) ((hGm _).sub hF0m) (by norm_num)
        _ ≤ ENNReal.ofReal (∑ i, |b i - A (φ j) i|) + ENNReal.ofReal (ε + B / ((φ j : ℝ) + 1)) := by
            gcongr
            · exact hGlip _ _
            · have := hK (φ j + 1) (by omega)
              simpa [A] using this
        _ = _ := (ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (by positivity)).symm
    have hT : Tendsto (fun j => ENNReal.ofReal ((∑ i, |b i - A (φ j) i|) +
        (ε + B / ((φ j : ℝ) + 1)))) atTop (𝓝 (ENNReal.ofReal ε)) := by
      apply ENNReal.tendsto_ofReal
      have h1 : Tendsto (fun j => ∑ i, |b i - A (φ j) i|) atTop (𝓝 0) := by
        have : Tendsto (fun j => ∑ i, |b i - A (φ j) i|) atTop (𝓝 (∑ i : ι, |b i - b i|)) := by
          apply tendsto_finsetSum
          intro i _
          exact (tendsto_const_nhds.sub (((continuous_apply i).tendsto b).comp hlim)).abs
        simpa using this
      have h2 : Tendsto (fun j => B / ((φ j : ℝ) + 1)) atTop (𝓝 0) := by
        apply tendsto_const_nhds.div_atTop
        exact (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
      simpa using h1.add (tendsto_const_nhds.add h2)
    exact ge_of_tendsto' hT hbound
