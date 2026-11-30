-- Prove2me | solution 1 for FoundationsRL.LSVI.cover_nets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:24.411825+00:00
-- url     : https://prove2.me/submissions/8fe4a5bf-db97-48f1-81cc-90a8812c9360

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory Matrix
open FoundationsRL.LSVI

universe u v w

lemma CV_sqrt_diff (a b : ℝ) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have key : ∀ x y : ℝ, Real.sqrt x - Real.sqrt y ≤ Real.sqrt |x - y| := by
    intro x y
    rcases le_total y 0 with hy | hy
    · rw [Real.sqrt_eq_zero'.mpr hy, sub_zero]
      exact Real.sqrt_le_sqrt (le_trans (by linarith : x ≤ x - y) (le_abs_self _))
    · have h1 : Real.sqrt x ≤ Real.sqrt (y + |x - y|) :=
        Real.sqrt_le_sqrt (by linarith [le_abs_self (x - y)])
      have h2 : Real.sqrt (y + |x - y|) ≤ Real.sqrt y + Real.sqrt |x - y| := by
        rw [Real.sqrt_le_left (by positivity)]
        have := Real.sq_sqrt hy
        have := Real.sq_sqrt (abs_nonneg (x - y))
        nlinarith [Real.sqrt_nonneg y, Real.sqrt_nonneg |x - y|]
      linarith
  rw [abs_le]
  constructor
  · have := key b a; rw [abs_sub_comm] at this; linarith
  · exact key a b

lemma CV_quad_diff {d : ℕ} (p : Fin d → ℝ) (Am Am' : Matrix (Fin d) (Fin d) ℝ)
    (hp : ∀ i, |p i| ≤ 1) :
    |p ⬝ᵥ (Am *ᵥ p) - p ⬝ᵥ (Am' *ᵥ p)| ≤ ∑ i, ∑ j, |Am i j - Am' i j| := by
  have hexp : ∀ B : Matrix (Fin d) (Fin d) ℝ, p ⬝ᵥ (B *ᵥ p) = ∑ i, ∑ j, p i * B i j * p j := by
    intro B
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hexp, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have e : p i * Am i j * p j - p i * Am' i j * p j = (p i * p j) * (Am i j - Am' i j) := by ring
  rw [e, abs_mul, abs_mul]
  have h1 := hp i
  have h2 := hp j
  have h3 : |p i| * |p j| ≤ 1 := by nlinarith [abs_nonneg (p i), abs_nonneg (p j)]
  nlinarith [abs_nonneg (Am i j - Am' i j), abs_nonneg (p i), abs_nonneg (p j)]

lemma CV_grid1 (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ Gr : Finset ℝ, (Gr.card : ℝ) ≤ 2 * L / ε + 1 ∧
      ∀ z, |z| ≤ L → ∃ g ∈ Gr, |z - g| ≤ ε := by
  classical
  set M : ℕ := ⌊2 * L / ε⌋₊ with hM
  refine ⟨(Finset.range (M + 1)).image (fun m : ℕ => -L + m * ε), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_range]
    push_cast
    have := Nat.floor_le (show 0 ≤ 2 * L / ε by positivity)
    linarith
  · intro z hz
    obtain ⟨hz1, hz2⟩ := abs_le.mp hz
    set m : ℕ := ⌊(z + L) / ε⌋₊ with hm
    have h0 : 0 ≤ (z + L) / ε := div_nonneg (by linarith) hε.le
    have hm1 : (m : ℝ) ≤ (z + L) / ε := Nat.floor_le h0
    have hm2 : (z + L) / ε < m + 1 := Nat.lt_floor_add_one _
    refine ⟨-L + m * ε, Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, rfl⟩, ?_⟩
    · have : m ≤ M := Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hε.le)
      omega
    · rw [le_div_iff₀ hε] at hm1
      rw [div_lt_iff₀ hε] at hm2
      rw [abs_le]; constructor <;> nlinarith

lemma CV_gridD {D : Type*} [Fintype D] [DecidableEq D] (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ Gr : Finset (D → ℝ), (Gr.card : ℝ) ≤ (2 * L / ε + 1) ^ Fintype.card D ∧
      ∀ z : D → ℝ, (∀ i, |z i| ≤ L) → ∃ g ∈ Gr, ∀ i, |z i - g i| ≤ ε := by
  obtain ⟨G1, hcard, hcov⟩ := CV_grid1 L ε hL hε
  refine ⟨Fintype.piFinset (fun _ => G1), ?_, ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
  · intro z hz
    choose g hg using fun i => hcov (z i) (hz i)
    exact ⟨fun i => g i, Fintype.mem_piFinset.mpr fun i => (hg i).1, fun i => (hg i).2⟩

lemma CV_norm_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i, |x i| ≤ ε) : ‖x‖ ≤ Real.sqrt d * ε := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ i, ‖x i‖ ^ 2 ≤ (d : ℝ) * ε ^ 2 := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, ε ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = (d : ℝ) * ε ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * ε ^ 2) := Real.sqrt_le_sqrt this
    _ = Real.sqrt d * ε := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε]

lemma CV_iSup_diff {A : Type*} (f g : A → ℝ) (hf : BddAbove (Set.range f))
    (hg : BddAbove (Set.range g)) (D : ℝ) (hD : 0 ≤ D) (h : ∀ a, |f a - g a| ≤ D) :
    |(⨆ a, f a) - ⨆ a, g a| ≤ D := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp [hD]
  have k : ∀ f g : A → ℝ, BddAbove (Set.range g) → (∀ a, |f a - g a| ≤ D) →
      (⨆ a, f a) ≤ (⨆ a, g a) + D := by
    intro f g hg h
    refine ciSup_le fun a => ?_
    have h1 := (abs_le.mp (h a)).2
    have h2 := le_ciSup hg a
    linarith
  rw [abs_le]
  constructor
  · have := k g f hf (fun a => by rw [abs_sub_comm]; exact h a); linarith
  · have := k f g hg h; linarith

lemma CV_clip_diff (x y : ℝ) : |clip01 x - clip01 y| ≤ |x - y| := by
  unfold clip01
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

lemma CV_clip_le (x : ℝ) : clip01 x ≤ 1 := by
  unfold clip01; exact max_le (by norm_num) (min_le_right _ _)

lemma CV_vfun_diff {S : Type u} {A : Type v} {d : ℕ} (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hϕ : ∀ x b, ‖ϕ x b‖ ≤ 1) (θ θ' : EuclideanSpace ℝ (Fin d))
    (Λ Λ' : Matrix (Fin d) (Fin d) ℝ) (x : S) :
    |vfun ϕ θ Λ x - vfun ϕ θ' Λ' x| ≤
      ‖θ - θ'‖ + Real.sqrt (∑ i, ∑ j, |Λ i j - Λ' i j|) := by
  unfold vfun
  have hb : ∀ (θ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ),
      BddAbove (Set.range fun b => clip01 (inner ℝ (ϕ x b) θ +
        Real.sqrt (WithLp.ofLp (ϕ x b) ⬝ᵥ (Λ *ᵥ WithLp.ofLp (ϕ x b))))) := by
    intro θ Λ
    exact ⟨1, by rintro _ ⟨b, rfl⟩; exact CV_clip_le _⟩
  refine CV_iSup_diff _ _ (hb θ Λ) (hb θ' Λ') _ (by positivity) fun b => ?_
  refine (CV_clip_diff _ _).trans ?_
  have hp : ∀ i, |WithLp.ofLp (ϕ x b) i| ≤ 1 := by
    intro i
    have := PiLp.norm_apply_le (ϕ x b) i
    rw [Real.norm_eq_abs] at this
    exact this.trans (hϕ x b)
  have e1 : |inner ℝ (ϕ x b) θ - inner ℝ (ϕ x b) θ'| ≤ ‖θ - θ'‖ := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖ϕ x b‖ * ‖θ - θ'‖ ≤ 1 * ‖θ - θ'‖ :=
          mul_le_mul_of_nonneg_right (hϕ x b) (norm_nonneg _)
      _ = _ := one_mul _
  have e2 := CV_sqrt_diff (WithLp.ofLp (ϕ x b) ⬝ᵥ (Λ *ᵥ WithLp.ofLp (ϕ x b)))
    (WithLp.ofLp (ϕ x b) ⬝ᵥ (Λ' *ᵥ WithLp.ofLp (ϕ x b)))
  have e3 := Real.sqrt_le_sqrt (CV_quad_diff (WithLp.ofLp (ϕ x b)) Λ Λ' hp)
  calc _ = |(inner ℝ (ϕ x b) θ - inner ℝ (ϕ x b) θ') +
        (Real.sqrt (WithLp.ofLp (ϕ x b) ⬝ᵥ (Λ *ᵥ WithLp.ofLp (ϕ x b))) -
          Real.sqrt (WithLp.ofLp (ϕ x b) ⬝ᵥ (Λ' *ᵥ WithLp.ofLp (ϕ x b))))| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add e1 (e2.trans e3))

lemma CV_log_card (n : ℕ) (X : ℝ) (hX : 1 ≤ X) (h : (n : ℝ) ≤ X) :
    Real.log n ≤ Real.log X := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0, Real.log_nonneg hX]
  · exact Real.log_le_log (by exact_mod_cast h0) h

lemma CV_arith (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T) (Rc : ℝ) (hRc : 0 ≤ Rc) :
    (d : ℝ) * Real.log (8 * d * T + 1) +
      ((d : ℝ) * Real.log (64 * d * d * T + 1) +
        ((d : ℝ) * d) * Real.log (512 * Rc * d ^ 3 * T ^ 2 + 1)) ≤
    20 * (d : ℝ) ^ 2 * (Real.log (1 + Rc) + Real.log (2 + (d : ℝ) * T)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set X : ℝ := 2 + (d : ℝ) * T with hX
  have hX3 : 3 ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  have hlogX : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) hX3
  have hdT : (d : ℝ) * T ≤ X := by linarith
  have hdT1 : 1 ≤ (d : ℝ) * T := one_le_mul_of_one_le_of_one_le hdR hTR
  have hX1 : (d : ℝ) * T ≤ X ^ 2 := by nlinarith

  have t1 : Real.log (8 * d * T + 1) ≤ 3 * Real.log X := by
    have : (8 * d * T + 1 : ℝ) ≤ X ^ 3 := by nlinarith
    calc Real.log (8 * d * T + 1) ≤ Real.log (X ^ 3) := Real.log_le_log (by positivity) this
      _ = 3 * Real.log X := by rw [Real.log_pow]; norm_num

  have t2 : Real.log (64 * d * d * T + 1) ≤ 6 * Real.log X := by
    have h2 : (d : ℝ) * d * T ≤ X ^ 2 := by nlinarith
    have : (64 * d * d * T + 1 : ℝ) ≤ X ^ 6 := by
      have hX2 : (9 : ℝ) ≤ X ^ 2 := by nlinarith
      have : (65 : ℝ) ≤ X ^ 4 := by nlinarith
      nlinarith
    calc Real.log (64 * d * d * T + 1) ≤ Real.log (X ^ 6) := Real.log_le_log (by positivity) this
      _ = 6 * Real.log X := by rw [Real.log_pow]; norm_num

  have t3 : Real.log (512 * Rc * d ^ 3 * T ^ 2 + 1) ≤ Real.log (1 + Rc) + 9 * Real.log X := by
    have h3 : (d : ℝ) ^ 3 * T ^ 2 ≤ X ^ 3 := by
      have : (d : ℝ) ^ 3 * T ^ 2 ≤ ((d : ℝ) * T) ^ 3 := by
        have : (d : ℝ) ^ 3 * T ^ 2 * 1 ≤ (d : ℝ) ^ 3 * T ^ 2 * T := by
          apply mul_le_mul_of_nonneg_left hTR; positivity
        nlinarith
      calc _ ≤ ((d : ℝ) * T) ^ 3 := this
        _ ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hdT 3
    have h6 : (513 : ℝ) ≤ X ^ 6 := by
      have : (27 : ℝ) ≤ X ^ 3 := by nlinarith
      nlinarith
    have : (512 * Rc * d ^ 3 * T ^ 2 + 1 : ℝ) ≤ (1 + Rc) * X ^ 9 := by
      have hX3' : (1 : ℝ) ≤ X ^ 3 := by nlinarith
      have : 512 * Rc * ((d : ℝ) ^ 3 * T ^ 2) ≤ Rc * X ^ 9 := by
        have : 512 * ((d : ℝ) ^ 3 * T ^ 2) ≤ X ^ 9 := by
          calc 512 * ((d : ℝ) ^ 3 * T ^ 2) ≤ X ^ 6 * X ^ 3 :=
                mul_le_mul (by linarith) h3 (by positivity) (by positivity)
            _ = X ^ 9 := by ring
        nlinarith
      have : (1 : ℝ) ≤ X ^ 9 := by
        calc (1 : ℝ) ≤ X ^ 3 * X ^ 3 * X ^ 3 := by nlinarith
          _ = X ^ 9 := by ring
      nlinarith
    calc Real.log (512 * Rc * d ^ 3 * T ^ 2 + 1) ≤ Real.log ((1 + Rc) * X ^ 9) :=
          Real.log_le_log (by positivity) this
      _ = Real.log (1 + Rc) + 9 * Real.log X := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have hlR : 0 ≤ Real.log (1 + Rc) := Real.log_nonneg (by linarith)
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left t1 (show (0 : ℝ) ≤ d by positivity)
  have := mul_le_mul_of_nonneg_left t2 (show (0 : ℝ) ≤ d by positivity)
  have := mul_le_mul_of_nonneg_left t3 (show (0 : ℝ) ≤ d * d by positivity)
  have e : (d : ℝ) * d = (d : ℝ) ^ 2 := by ring
  rw [e] at this
  have h9 : (d : ℝ) * (9 * Real.log X) ≤ (d : ℝ) ^ 2 * (9 * Real.log X) :=
    mul_le_mul_of_nonneg_right hdd (by positivity)
  nlinarith

theorem solution : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ {S : Type u} {A : Type v} {d : ℕ} (ϕ : S → A → EuclideanSpace ℝ (Fin d)), (∀ x b, ‖ϕ x b‖ ≤ 1) →
    ∀ (T : ℕ), 1 ≤ d → 1 ≤ T → ∀ Rc : ℝ, 0 ≤ Rc →
    ∃ (NΔ : Finset (EuclideanSpace ℝ (Fin d)))
      (NV : Finset (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)),
      (∀ Δ' ∈ NΔ, ‖Δ'‖ ≤ 4 * Real.sqrt d + 1) ∧
      (∀ Δ : EuclideanSpace ℝ (Fin d), ‖Δ‖ ≤ 4 * Real.sqrt d → ∃ Δ' ∈ NΔ, ‖Δ - Δ'‖ ≤ 1 / T) ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 2 * Real.sqrt d →
        ∀ Λ : Matrix (Fin d) (Fin d) ℝ, (∀ i j, |Λ i j| ≤ Rc) →
        ∃ p ∈ NV, ∀ x, |vfun ϕ θ Λ x - vfun ϕ p.1 p.2 x| ≤ 1 / (8 * Real.sqrt d * T)) ∧
      Real.log NΔ.card + Real.log NV.card ≤
        K₀ * (d : ℝ) ^ 2 * (Real.log (1 + Rc) + Real.log (2 + (d : ℝ) * T)) := by
  classical
  refine ⟨20, by norm_num, ?_⟩
  intro S A d ϕ hϕ T hd hT Rc hRc
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
  have hsdle : Real.sqrt d ≤ d := by nlinarith

  set ε₁ : ℝ := 1 / (Real.sqrt d * T) with hε₁
  set ε₂ : ℝ := 1 / (16 * d * T) with hε₂
  set ε₃ : ℝ := 1 / (256 * d ^ 3 * T ^ 2) with hε₃
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₂0 : 0 < ε₂ := by positivity
  have hε₃0 : 0 < ε₃ := by positivity
  obtain ⟨GΔ, hGΔc, hGΔ⟩ := CV_gridD (D := Fin d) (4 * Real.sqrt d) ε₁ (by positivity) hε₁0
  obtain ⟨Gθ, hGθc, hGθ⟩ := CV_gridD (D := Fin d) (2 * Real.sqrt d) ε₂ (by positivity) hε₂0
  obtain ⟨GΛ, hGΛc, hGΛ⟩ := CV_gridD (D := Fin d × Fin d) Rc ε₃ hRc hε₃0
  refine ⟨(GΔ.image (fun g => (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d)))).filter
      (fun z => ‖z‖ ≤ 4 * Real.sqrt d + 1),
    (Gθ ×ˢ GΛ).image (fun p => ((WithLp.toLp 2 p.1 : EuclideanSpace ℝ (Fin d)),
      (Matrix.of fun i j => p.2 (i, j) : Matrix (Fin d) (Fin d) ℝ))), ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (Finset.mem_filter.1 hz).2
  · intro Δ hΔ
    obtain ⟨g, hg, hgc⟩ := hGΔ (fun i => Δ i) (fun i => by
      have := PiLp.norm_apply_le Δ i
      rw [Real.norm_eq_abs] at this
      exact this.trans hΔ)
    have hclose : ‖Δ - WithLp.toLp 2 g‖ ≤ 1 / T := by
      refine (CV_norm_le _ ε₁ hε₁0.le fun i => ?_).trans (le_of_eq ?_)
      · simpa using hgc i
      · rw [hε₁]; field_simp
    refine ⟨WithLp.toLp 2 g, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨g, hg, rfl⟩, ?_⟩, hclose⟩
    have h1 : ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d))‖ ≤ ‖Δ‖ + ‖Δ - WithLp.toLp 2 g‖ := by
      have := norm_sub_norm_le (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d)) Δ
      rw [norm_sub_rev] at this
      linarith
    have h2 : 1 / (T : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hTR
    linarith
  · intro θ hθ Λ hΛ
    obtain ⟨gθ, hgθ, hgθc⟩ := hGθ (fun i => θ i) (fun i => by
      have := PiLp.norm_apply_le θ i
      rw [Real.norm_eq_abs] at this
      exact this.trans hθ)
    obtain ⟨gΛ, hgΛ, hgΛc⟩ := hGΛ (fun p => Λ p.1 p.2) (fun p => hΛ p.1 p.2)
    refine ⟨_, Finset.mem_image.2 ⟨(gθ, gΛ), Finset.mem_product.2 ⟨hgθ, hgΛ⟩, rfl⟩, ?_⟩
    intro x
    refine (CV_vfun_diff ϕ hϕ _ _ _ _ x).trans ?_
    have hn : ‖θ - (WithLp.toLp 2 gθ : EuclideanSpace ℝ (Fin d))‖ ≤ 1 / (16 * Real.sqrt d * T) := by
      refine (CV_norm_le _ ε₂ hε₂0.le fun i => ?_).trans (le_of_eq ?_)
      · simpa using hgθc i
      · rw [hε₂]; field_simp; generalize hsg : Real.sqrt (d : ℝ) = sq at hsd2 ⊢; rw [← hsd2]; try ring
    have hs : ∑ i, ∑ j, |Λ i j - (Matrix.of fun i j => gΛ (i, j) : Matrix (Fin d) (Fin d) ℝ) i j|
        ≤ (d : ℝ) * d * ε₃ := by
      calc _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ε₃ := by
            apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
            simpa using hgΛc (i, j)
        _ = _ := by simp; ring
    have hsq : Real.sqrt ((d : ℝ) * d * ε₃) = 1 / (16 * Real.sqrt d * T) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), hε₃]
      field_simp
      generalize hsg : Real.sqrt (d : ℝ) = sq at hsd2 ⊢; rw [← hsd2]; try ring
    have := Real.sqrt_le_sqrt hs
    rw [hsq] at this
    calc _ ≤ 1 / (16 * Real.sqrt d * T) + 1 / (16 * Real.sqrt d * T) := add_le_add hn this
      _ = 1 / (8 * Real.sqrt d * T) := by field_simp; ring
  ·
    have cΔ : ((GΔ.image (fun g => (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d)))).filter
        (fun z => ‖z‖ ≤ 4 * Real.sqrt d + 1)).card ≤ GΔ.card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have cV : ((Gθ ×ˢ GΛ).image (fun p => ((WithLp.toLp 2 p.1 : EuclideanSpace ℝ (Fin d)),
        (Matrix.of fun i j => p.2 (i, j) : Matrix (Fin d) (Fin d) ℝ)))).card ≤
        Gθ.card * GΛ.card := Finset.card_image_le.trans (Finset.card_product _ _).le
    have bΔ : 2 * (4 * Real.sqrt d) / ε₁ + 1 = 8 * d * T + 1 := by
      rw [hε₁]; field_simp; generalize hsg : Real.sqrt (d : ℝ) = sq at hsd2 ⊢; rw [← hsd2]; try ring
    have bθ : 2 * (2 * Real.sqrt d) / ε₂ + 1 ≤ 64 * d * d * T + 1 := by
      rw [hε₂]
      have : 2 * (2 * Real.sqrt d) / (1 / (16 * d * T)) = 64 * Real.sqrt d * d * T := by
        field_simp; ring
      rw [this]
      have : Real.sqrt d * (d * T) ≤ (d : ℝ) * (d * T) :=
        mul_le_mul_of_nonneg_right hsdle (by positivity)
      nlinarith
    have bΛ : 2 * Rc / ε₃ + 1 = 512 * Rc * d ^ 3 * T ^ 2 + 1 := by
      rw [hε₃]; field_simp; ring
    rw [bΔ] at hGΔc
    simp only [Fintype.card_fin, Fintype.card_prod] at hGΔc hGθc hGΛc
    rw [bΛ] at hGΛc
    have hGθc' : (Gθ.card : ℝ) ≤ (64 * d * d * T + 1) ^ d :=
      hGθc.trans (pow_le_pow_left₀ (by positivity) bθ _)
    have l1 : Real.log (((GΔ.image (fun g => (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin d)))).filter
        (fun z => ‖z‖ ≤ 4 * Real.sqrt d + 1)).card) ≤ (d : ℝ) * Real.log (8 * d * T + 1) := by
      rw [← Real.log_pow]
      apply CV_log_card _ _ (one_le_pow₀ (by nlinarith))
      exact (Nat.cast_le.2 cΔ).trans hGΔc
    have l2 : Real.log (((Gθ ×ˢ GΛ).image (fun p => ((WithLp.toLp 2 p.1 : EuclideanSpace ℝ (Fin d)),
        (Matrix.of fun i j => p.2 (i, j) : Matrix (Fin d) (Fin d) ℝ)))).card) ≤
        (d : ℝ) * Real.log (64 * d * d * T + 1) +
          ((d : ℝ) * d) * Real.log (512 * Rc * d ^ 3 * T ^ 2 + 1) := by
      have hA0 : 0 ≤ 64 * (d : ℝ) * d * T := by positivity
      have hA : (1 : ℝ) ≤ (64 * d * d * T + 1) ^ d := one_le_pow₀ (by linarith)
      have hB : (1 : ℝ) ≤ (512 * Rc * d ^ 3 * T ^ 2 + 1) ^ (d * d) := one_le_pow₀ (by
        have : 0 ≤ 512 * Rc * (d : ℝ) ^ 3 * T ^ 2 := by positivity
        linarith)
      have := CV_log_card _ ((64 * d * d * T + 1) ^ d * (512 * Rc * d ^ 3 * T ^ 2 + 1) ^ (d * d))
        (by nlinarith) (by
          refine (Nat.cast_le.2 cV).trans ?_
          push_cast
          exact mul_le_mul hGθc' hGΛc (Nat.cast_nonneg _) (by positivity))
      refine this.trans (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have := CV_arith d T hd hT Rc hRc
    linarith
