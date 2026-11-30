-- Prove2me | solution 1 for ResidualsDRO.Wass.Supplement.proposition_15
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:53.064544+00:00
-- url     : https://prove2.me/submissions/1a62ef7d-aa4d-439d-a92e-e10ddcbd6dc9

import Mathlib
import Definitions.hex_da.hex_e4.Def_ResidualsDRO_Wass_Supplement_Infinity

open MeasureTheory Filter
open scoped ENNReal Topology

open ResidualsDRO
open ResidualsDRO.Wass
open ResidualsDRO.Wass.Supplement

/-- Full source conclusion, at a fixed covariate satisfying the almost-everywhere hypotheses; sample sizes start at one. -/
theorem solution
    {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model dx dy dz Ω) (P : Measure Ω) (x : E dx)
    (ps : E dx → (n : ℕ) → Set (Fin n → ℝ)) (μ : E dx → ℕ → ℝ)
    (L : E dz → ℝ) (Cζ ρ : ℝ) (h : UAssumptions M P x ps μ L Cζ ρ)
    : Vanishes P (fun n ω => uniformError M (uobj M ps μ x n ω) x) := by
      obtain ⟨hSt, hUR, hA9, hA10, hA11, hA12, hA13, hμ⟩ := h
      obtain ⟨-, -, -, -, -, hZne, -, -, -, -, hproj, -, -, -, -, -, hae, -, -⟩ := hSt
      obtain ⟨hLip, Lmax, hLmax⟩ := hA9
      obtain ⟨hρ, hCζ, N12, hN12⟩ := hA12
      obtain ⟨-, ⟨Smax, hSmax⟩, h13⟩ := hA13
      obtain ⟨hd0, hAv⟩ := hA11
      obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max Lmax 0 + 1 := ⟨_, rfl⟩
      have hK : 0 < K := by rw [hKdef]; positivity
      have hLK : ∀ z ∈ M.Z, L z ≤ K := fun z hz => by
        have := hLmax ⟨z, hz, rfl⟩
        have := le_max_left Lmax 0
        linarith
      obtain ⟨S1, hS1def⟩ : ∃ S1 : ℝ, S1 = max Smax 0 + 1 := ⟨_, rfl⟩
      have hS1 : 0 < S1 := by rw [hS1def]; positivity
      have amgm : ∀ u v c : ℝ, 0 < c → u * v ≤ (c * u ^ 2 + c⁻¹ * v ^ 2) / 2 := by
        intro u v c hc
        have h1 : 0 ≤ c⁻¹ * (c * u - v) ^ 2 := mul_nonneg (inv_nonneg.2 hc.le) (sq_nonneg _)
        have h2 : c⁻¹ * (c * u - v) ^ 2 = c * u ^ 2 - 2 * (u * v) + c⁻¹ * v ^ 2 := by
          field_simp
          ring
        linarith
      -- per-index bound
      have hab : ∀ n : ℕ, 1 ≤ n → ∀ ω, (∀ k : ℕ, M.D.fstar x + M.D.eps k ω ∈ M.D.𝒴) →
          ∀ z ∈ M.Z, ∀ i : Fin n,
          |(⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y)
              - M.c z (M.D.fstar x + M.D.eps i ω)|
            ≤ K * (μ x n + 2 * ‖M.D.fstar x - M.D.fhat n ω x‖
              + 2 * ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖) := by
        intro n hn ω hG z hz i
        obtain ⟨hμ0, -, -, hreg⟩ := hUR n hn
        obtain ⟨-, hbdd⟩ := hreg ω
        have hbdd' := hbdd z hz i
        rw [Set.image_eq_range] at hbdd'
        set y0 := M.D.fstar x + M.D.eps i ω with hy0def
        have hy0 : y0 ∈ M.D.𝒴 := hG i
        set v := M.D.fhat n ω x + Unified.residual M.D n ω i with hvdef
        have hsc : M.D.proj v ∈ M.D.𝒴 := (hproj v).1
        have hvsc : ‖v - M.D.proj v‖ ≤ ‖v - y0‖ := (hproj v).2 y0 hy0
        have hvy0 : v - y0 = (M.D.fhat n ω x - M.D.fstar x)
            + (M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)) := by
          simp only [hvdef, hy0def, Unified.residual]; abel
        have hvy0n : ‖v - y0‖ ≤ ‖M.D.fstar x - M.D.fhat n ω x‖
            + ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ := by
          rw [hvy0]
          calc _ ≤ ‖M.D.fhat n ω x - M.D.fstar x‖
                + ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev]
        have hdist : ‖M.D.proj v - y0‖ ≤ 2 * (‖M.D.fstar x - M.D.fhat n ω x‖
            + ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖) := by
          have : ‖M.D.proj v - y0‖ ≤ ‖M.D.proj v - v‖ + ‖v - y0‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          rw [norm_sub_rev (M.D.proj v) v] at this
          linarith
        have hscen : Unified.scenario M.D x n ω i = M.D.proj v := rfl
        have hmem : M.D.proj v ∈ Unified.scenarioBall M.D x (μ x n) n ω i := by
          refine ⟨hsc, ?_⟩
          rw [hscen, sub_self, norm_zero]
          exact hμ0
        have hL := hLip z hz
        have hLz0 := hL.1
        have hLzK := hLK z hz
        have hup : (⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y)
            ≤ M.c z y0 + K * (μ x n + ‖M.D.proj v - y0‖) := by
          have : Nonempty (Unified.scenarioBall M.D x (μ x n) n ω i) := ⟨⟨_, hmem⟩⟩
          apply ciSup_le
          rintro ⟨y, hy𝒴, hyb⟩
          have h1 := hL.2 y hy𝒴 y0 hy0
          have h2 : ‖y - y0‖ ≤ ‖y - Unified.scenario M.D x n ω i‖
              + ‖Unified.scenario M.D x n ω i - y0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          rw [hscen] at h2 hyb
          have h4 : L z * ‖y - y0‖ ≤ K * (μ x n + ‖M.D.proj v - y0‖) :=
            mul_le_mul hLzK (by linarith) (norm_nonneg _) hK.le
          have h5 := (abs_le.1 h1).2
          show M.c z y ≤ _
          linarith
        have hlo : M.c z (M.D.proj v) ≤ (⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y) :=
          le_ciSup (f := fun y : Unified.scenarioBall M.D x (μ x n) n ω i => M.c z y) hbdd' ⟨_, hmem⟩
        have hlo2 : M.c z y0 - K * ‖M.D.proj v - y0‖ ≤ M.c z (M.D.proj v) := by
          have h1 := hL.2 (M.D.proj v) hsc y0 hy0
          have h4 : L z * ‖M.D.proj v - y0‖ ≤ K * ‖M.D.proj v - y0‖ :=
            mul_le_mul_of_nonneg_right hLzK (norm_nonneg _)
          have h5 := (abs_le.1 h1).1
          linarith
        have hKd := mul_le_mul_of_nonneg_left hdist hK.le
        have hKμ : 0 ≤ K * μ x n := mul_nonneg hK.le hμ0
        have hKn : 0 ≤ K * ‖M.D.proj v - y0‖ := mul_nonneg hK.le (norm_nonneg _)
        rw [abs_le]; constructor <;> nlinarith
      -- algebraic bound
      have alg : ∀ (n : ℕ) (p a b d : Fin n → ℝ) (m d0 Q s t : ℝ), 0 < (n:ℝ) → 0 ≤ m → 0 ≤ d0 →
          (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∑ i, (p i - (n:ℝ)⁻¹) ^ 2 ≤ Q →
          (∀ i, |a i - b i| ≤ K * (m + 2 * d0 + 2 * d i)) → 0 < s → 0 < t →
          |∑ i, p i * a i - (n:ℝ)⁻¹ * ∑ i, b i| ≤ K * (m + 2 * d0) + K * s
            + (K * s + t / 2) * ((n:ℝ) * Q)
            + 2 * K * s⁻¹ * ((n:ℝ)⁻¹ * ∑ i, d i ^ 2) + t⁻¹ / 2 * ((n:ℝ)⁻¹ * ∑ i, b i ^ 2) := by
        intro n p a b d m d0 Q s t hn hm hd0 hp0 hp1 hQ hab hs ht
        set ni : ℝ := (n:ℝ)⁻¹ with hni
        have hni0 : 0 ≤ ni := by positivity
        have hsplit : ∑ i, p i * a i - ni * ∑ i, b i
            = ∑ i, (p i * (a i - b i) + (p i - ni) * b i) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        have hterm : ∀ i, |p i * (a i - b i) + (p i - ni) * b i| ≤
            p i * (K * (m + 2 * d0)) + ni * (K * s) + (p i - ni) ^ 2 * (K * s * n + t * n / 2)
            + d i ^ 2 * (2 * K * s⁻¹ * ni) + b i ^ 2 * (t⁻¹ / 2 * ni) := by
          intro i
          have e1 : |p i * (a i - b i) + (p i - ni) * b i| ≤ p i * |a i - b i| + |p i - ni| * |b i| := by
            calc _ ≤ |p i * (a i - b i)| + |(p i - ni) * b i| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (hp0 i)]
          have e2 : p i * |a i - b i| ≤ p i * (K * (m + 2 * d0 + 2 * d i)) :=
            mul_le_mul_of_nonneg_left (hab i) (hp0 i)
          have e3 : 1 * d i ≤ (s * 1 ^ 2 + s⁻¹ * d i ^ 2) / 2 := amgm 1 (d i) s hs
          have e3' : K * (ni * (1 * d i)) ≤ K * (ni * ((s * 1 ^ 2 + s⁻¹ * d i ^ 2) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 hni0) hK.le
          have e4 := amgm (p i - ni) (d i) (s * n) (by positivity)
          have e4' := mul_le_mul_of_nonneg_left e4 hK.le
          have e5 := amgm |p i - ni| |b i| (t * n) (by positivity)
          rw [sq_abs, sq_abs] at e5
          rw [mul_inv] at e4' e5
          have hnn : (n:ℝ) * ni = 1 := mul_inv_cancel₀ hn.ne'
          have ex : p i * (K * (m + 2 * d0 + 2 * d i)) = p i * (K * (m + 2 * d0))
              + 2 * (K * (ni * (1 * d i))) + 2 * (K * ((p i - ni) * d i)) := by ring
          linarith
        rw [hsplit]
        have hC1 : 0 ≤ K * s * n + t * n / 2 := by positivity
        have hQ' := mul_le_mul_of_nonneg_left hQ hC1
        have hnn : (n:ℝ) * ni = 1 := mul_inv_cancel₀ hn.ne'
        calc |∑ i, (p i * (a i - b i) + (p i - ni) * b i)|
            ≤ ∑ i, |p i * (a i - b i) + (p i - ni) * b i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, (p i * (K * (m + 2 * d0)) + ni * (K * s) + (p i - ni) ^ 2 * (K * s * n + t * n / 2)
              + d i ^ 2 * (2 * K * s⁻¹ * ni) + b i ^ 2 * (t⁻¹ / 2 * ni)) :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = (∑ i, p i) * (K * (m + 2 * d0)) + (n:ℝ) * ni * (K * s)
              + (∑ i, (p i - ni) ^ 2) * (K * s * n + t * n / 2)
              + (∑ i, d i ^ 2) * (2 * K * s⁻¹ * ni) + (∑ i, b i ^ 2) * (t⁻¹ / 2 * ni) := by
              simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ ≤ _ := by
              rw [hp1, hnn]
              nlinarith
      have hkey : ∀ n : ℕ, 1 ≤ n → N12 ≤ n → ∀ ω, (∀ k : ℕ, M.D.fstar x + M.D.eps k ω ∈ M.D.𝒴) →
          ∀ z ∈ M.Z, ∀ s t : ℝ, 0 < s → 0 < t →
          |uobj M ps μ x n ω z - Unified.gstarN M.c M.D x n ω z| ≤
            K * (μ x n + 2 * ‖M.D.fstar x - M.D.fhat n ω x‖) + K * s
            + (K * s + t / 2) * ((n : ℝ) * (Cζ * (n : ℝ) ^ (-ρ)))
            + 2 * K * s⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ 2)
            + t⁻¹ / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2) := by
        intro n hn hnN ω hG z hz s t hs ht
        obtain ⟨hμ0, ⟨p0, hp0⟩, hsimp, -⟩ := hUR n hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
        have hQbdd : BddAbove (Set.range fun p : ps x n =>
            ∑ i, ((p : Fin n → ℝ) i - (n : ℝ)⁻¹) ^ 2) := by
          refine ⟨n, ?_⟩
          rintro _ ⟨⟨p, hp⟩, rfl⟩
          obtain ⟨hp0', hp1⟩ := hsimp p hp
          have hni0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
          have hni1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
          calc ∑ i, (p i - (n : ℝ)⁻¹) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
                apply Finset.sum_le_sum; intro i _
                have hpi1 : p i ≤ 1 := hp1 ▸ Finset.single_le_sum (fun j _ => hp0' j) (Finset.mem_univ i)
                have := hp0' i
                nlinarith
            _ = n := by simp
        have hQ : ∀ p ∈ ps x n, ∑ i, (p i - (n : ℝ)⁻¹) ^ 2 ≤ Cζ * (n : ℝ) ^ (-ρ) := by
          intro p hp
          rw [← hN12 n hnN hn]
          exact le_ciSup (f := fun p : ps x n => ∑ i, ((p : Fin n → ℝ) i - (n : ℝ)⁻¹) ^ 2) hQbdd ⟨p, hp⟩
        set R : ℝ := K * (μ x n + 2 * ‖M.D.fstar x - M.D.fhat n ω x‖) + K * s
            + (K * s + t / 2) * ((n : ℝ) * (Cζ * (n : ℝ) ^ (-ρ)))
            + 2 * K * s⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ 2)
            + t⁻¹ / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2) with hR
        set gN := Unified.gstarN M.c M.D x n ω z with hgN
        have hper : ∀ p ∈ ps x n, |∑ i, p i * (⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y)
            - gN| ≤ R := fun p hp => by
          obtain ⟨hp0', hp1⟩ := hsimp p hp
          exact alg n p (fun i => ⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y)
            (fun i => M.c z (M.D.fstar x + M.D.eps i ω))
            (fun i => ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖)
            (μ x n) ‖M.D.fstar x - M.D.fhat n ω x‖ (Cζ * (n : ℝ) ^ (-ρ)) s t hnpos hμ0 (norm_nonneg _)
            hp0' hp1 (hQ p hp) (fun i => hab n hn ω hG z hz i) hs ht
        have hne : Nonempty (ps x n) := ⟨⟨p0, hp0⟩⟩
        show |(⨆ p : ps x n, ∑ i, (p : Fin n → ℝ) i
            * ⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y) - gN| ≤ R
        rw [abs_le]; constructor
        · have h1 := (abs_le.1 (hper p0 hp0)).1
          have hbddF : BddAbove (Set.range fun p : ps x n => ∑ i, (p : Fin n → ℝ) i
              * ⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y) := by
            refine ⟨gN + R, ?_⟩
            rintro _ ⟨⟨p, hp⟩, rfl⟩
            have := (abs_le.1 (hper p hp)).2
            simp only
            linarith
          have h2 := le_ciSup hbddF ⟨p0, hp0⟩
          simp only at h2
          linarith
        · have : (⨆ p : ps x n, ∑ i, (p : Fin n → ℝ) i
              * ⨆ y : Unified.scenarioBall M.D x (μ x n) n ω i, M.c z y) ≤ gN + R := by
            apply ciSup_le
            rintro ⟨p, hp⟩
            have := (abs_le.1 (hper p hp)).2
            linarith
          linarith
      have chain : ∀ (A B C D F S : Set Ω), S ⊆ A ∪ B ∪ C ∪ D ∪ F → P F = 0 →
          P S ≤ P A + P B + P C + P D := by
        intro A B C D F S hS hF
        calc P S ≤ P (A ∪ B ∪ C ∪ D ∪ F) := measure_mono hS
          _ ≤ P (A ∪ B ∪ C ∪ D) + P F := measure_union_le _ _
          _ = P (A ∪ B ∪ C ∪ D) := by rw [hF, add_zero]
          _ ≤ P (A ∪ B ∪ C) + P D := measure_union_le _ _
          _ ≤ P (A ∪ B) + P C + P D := by gcongr; exact measure_union_le _ _
          _ ≤ P A + P B + P C + P D := by gcongr; exact measure_union_le _ _
      intro η hη
      obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = η / (8 * K) := ⟨_, rfl⟩
      have hs : 0 < s := by rw [hs_def]; positivity
      obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = 4 * S1 / η := ⟨_, rfl⟩
      have ht : 0 < t := by rw [ht_def]; positivity
      have hWt : Tendsto (fun n : ℕ => (n:ℝ) * (Cζ * (n:ℝ) ^ (-ρ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => Cζ * ((n:ℝ) ^ (-(ρ - 1)))) atTop (𝓝 (Cζ * 0)) :=
          ((tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul Cζ
        rw [mul_zero] at h1
        apply h1.congr'
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hnpos : (0:ℝ) < n := by exact_mod_cast hn
        show Cζ * (n:ℝ) ^ (-(ρ - 1)) = n * (Cζ * (n:ℝ) ^ (-ρ))
        rw [show -(ρ - 1) = 1 + -ρ by ring, Real.rpow_add hnpos, Real.rpow_one]; ring
      have hWev : ∀ᶠ n : ℕ in atTop, (n:ℝ) * (Cζ * (n:ℝ) ^ (-ρ)) ≤ η / 8 / (K * s + t / 2) :=
        hWt.eventually (eventually_le_nhds (by positivity))
      have hμev : ∀ᶠ n : ℕ in atTop, μ x n ≤ η / (8 * K) :=
        hμ.eventually (eventually_le_nhds (by positivity))
      have hGnull : P {ω | ¬ ∀ k : ℕ, M.D.fstar x + M.D.eps k ω ∈ M.D.𝒴} = 0 := by
        have : ∀ᵐ ω ∂P, ∀ k : ℕ, M.D.fstar x + M.D.eps k ω ∈ M.D.𝒴 :=
          ae_all_iff.2 fun k => (hae k).mono fun ω h => h.2
        exact ae_iff.1 this
      have h1 : Tendsto (fun n : ℕ => P {ω | ENNReal.ofReal (η / 8) <
          uniformError M (Unified.gstarN M.c M.D x n ω) x}) atTop (𝓝 0) := hA10 (η / 8) (by positivity)
      have h2 : Tendsto (fun n : ℕ => P {ω | ENNReal.ofReal (η / (16 * K)) <
          ENNReal.ofReal ‖M.D.fstar x - M.D.fhat n ω x‖}) atTop (𝓝 0) := hd0 _ (by positivity)
      have h3 : Tendsto (fun n : ℕ => P {ω | ENNReal.ofReal (η / (16 * K * s⁻¹)) <
          ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ 2)}) atTop (𝓝 0) :=
        hAv _ (by positivity)
      have h4 : Tendsto (fun n : ℕ => P {ω | ENNReal.ofReal 1 <
          ⨆ z ∈ M.Z, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n, (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2 -
            ∫ e, (M.c z (M.D.fstar x + e)) ^ 2 ∂M.Pε|}) atTop (𝓝 0) := h13 1 one_pos
      have hsum := ((h1.add h2).add h3).add h4
      simp only [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun n => zero_le) ?_
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N12, hWev, hμev]
        with n hn hnN hW hμn
      refine chain _ _ _ _ _ _ ?_ hGnull
      intro ω hω
      by_contra hc
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_not] at hc
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, cG⟩ := hc
      apply absurd hω
      simp only [Set.mem_ofPred_eq, not_lt]
      unfold uniformError
      apply iSup₂_le
      intro z hz
      have g1 : |Unified.gstarN M.c M.D x n ω z - g M x z| ≤ η / 8 := by
        have := (le_iSup₂ (f := fun z (_ : z ∈ M.Z) =>
          error (Unified.gstarN M.c M.D x n ω z) (g M x z)) z hz).trans c1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
      have g2 : ‖M.D.fstar x - M.D.fhat n ω x‖ ≤ η / (16 * K) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 c2
      have g3 : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ 2
          ≤ η / (16 * K * s⁻¹) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 c3
      have g4 : |(n : ℝ)⁻¹ * ∑ i : Fin n, (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2 -
            ∫ e, (M.c z (M.D.fstar x + e)) ^ 2 ∂M.Pε| ≤ 1 := by
        have := (le_iSup₂ (f := fun z (_ : z ∈ M.Z) => ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n,
          (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2 - ∫ e, (M.c z (M.D.fstar x + e)) ^ 2 ∂M.Pε|) z hz).trans c4
        exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 this
      have g5 : ∫ e, (M.c z (M.D.fstar x + e)) ^ 2 ∂M.Pε ≤ Smax := hSmax ⟨z, hz, rfl⟩
      have hB : (n : ℝ)⁻¹ * ∑ i : Fin n, (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2 ≤ S1 := by
        have := (abs_le.1 g4).2
        have := le_max_left Smax 0
        rw [hS1def]; linarith
      have hk := hkey n hn hnN ω cG z hz s t hs ht
      unfold error
      apply ENNReal.ofReal_le_ofReal
      have tri := abs_sub_le (uobj M ps μ x n ω z) (Unified.gstarN M.c M.D x n ω z) (g M x z)
      have b1 : K * μ x n ≤ η / 8 := by
        calc K * μ x n ≤ K * (η / (8 * K)) := mul_le_mul_of_nonneg_left hμn hK.le
          _ = η / 8 := by field_simp
      have b2 : K * (2 * ‖M.D.fstar x - M.D.fhat n ω x‖) ≤ η / 8 := by
        calc K * (2 * ‖M.D.fstar x - M.D.fhat n ω x‖) ≤ K * (2 * (η / (16 * K))) := by gcongr
          _ = η / 8 := by field_simp; ring
      have b3 : K * s = η / 8 := by rw [hs_def]; field_simp
      have b4 : (K * s + t / 2) * ((n:ℝ) * (Cζ * (n:ℝ) ^ (-ρ))) ≤ η / 8 := by
        calc _ ≤ (K * s + t / 2) * (η / 8 / (K * s + t / 2)) :=
              mul_le_mul_of_nonneg_left hW (by positivity)
          _ = η / 8 := by field_simp
      have b5 : 2 * K * s⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ 2) ≤ η / 8 := by
        calc _ ≤ 2 * K * s⁻¹ * (η / (16 * K * s⁻¹)) := mul_le_mul_of_nonneg_left g3 (by positivity)
          _ = η / 8 := by field_simp; ring
      have b6 : t⁻¹ / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (M.c z (M.D.fstar x + M.D.eps i ω)) ^ 2)
          ≤ η / 8 := by
        calc _ ≤ t⁻¹ / 2 * S1 := mul_le_mul_of_nonneg_left hB (by positivity)
          _ = η / 8 := by rw [ht_def]; field_simp; ring
      have ex : K * (μ x n + 2 * ‖M.D.fstar x - M.D.fhat n ω x‖) =
          K * μ x n + K * (2 * ‖M.D.fstar x - M.D.fhat n ω x‖) := by ring
      linarith
