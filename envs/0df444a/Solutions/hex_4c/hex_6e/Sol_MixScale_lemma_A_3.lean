-- Prove2me | solution 1 for MixScale.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:22:46.280664+00:00
-- url     : https://prove2.me/submissions/03200079-0b87-4da9-9f6b-68995be9127c

import Mathlib
import Definitions.hex_1f.hex_de.Def_MixScale_Model
import Definitions.hex_76.hex_69.Def_MixScale_Scalar

section
namespace MixScale.Dev.A3

lemma exp_diff (x y V : ℝ) (hx : Real.exp x ≤ V) (hy : Real.exp y ≤ V) :
    |Real.exp x - Real.exp y| ≤ V * |x - y| := by
  have key : ∀ x y : ℝ, y ≤ x → Real.exp x ≤ V → |Real.exp x - Real.exp y| ≤ V * |x - y| := by
    intro x y hxy hxV
    have h1 : Real.exp y ≤ Real.exp x := Real.exp_le_exp.2 hxy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h2 : -(x - y) + 1 ≤ Real.exp (-(x - y)) := Real.add_one_le_exp _
    have h3 : Real.exp y = Real.exp x * Real.exp (-(x - y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : 0 ≤ x - y := by linarith
    have h5 : 0 ≤ Real.exp x := (Real.exp_pos x).le
    have : Real.exp x - Real.exp y ≤ Real.exp x * (x - y) := by
      rw [h3]; nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right hxV h4)
  rcases le_total y x with h | h
  · exact key x y h hx
  · rw [abs_sub_comm, abs_sub_comm x y]; exact key y x h hy

lemma log_diff (lo a1 a2 : ℝ) (hlo : 0 < lo) (h1 : lo ≤ a1) (h2 : lo ≤ a2) :
    |Real.log a1 - Real.log a2| ≤ |a1 - a2| / lo := by
  have key : ∀ a1 a2 : ℝ, lo ≤ a1 → lo ≤ a2 → a2 ≤ a1 →
      |Real.log a1 - Real.log a2| ≤ |a1 - a2| / lo := by
    intro a1 a2 h1 h2 h
    have p1 : 0 < a1 := by linarith
    have p2 : 0 < a2 := by linarith
    have hl : Real.log a2 ≤ Real.log a1 := Real.log_le_log p2 h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have : Real.log a1 - Real.log a2 = Real.log (a1 / a2) := by rw [Real.log_div p1.ne' p2.ne']
    rw [this]
    have h3 := Real.log_le_sub_one_of_pos (div_pos p1 p2)
    have h4 : a1 / a2 - 1 = (a1 - a2) / a2 := by field_simp
    rw [h4] at h3
    refine h3.trans ?_
    exact div_le_div_of_nonneg_left (by linarith) hlo h2
  rcases le_total a2 a1 with h | h
  · exact key a1 a2 h1 h2 h
  · rw [abs_sub_comm, abs_sub_comm a1 a2]; exact key a2 a1 h2 h1 h

lemma power_lip (loa loc a1 a2 c1 c2 K0 e f V : ℝ) (hloa : 0 < loa) (hloc : 0 < loc)
    (ha1 : loa ≤ a1) (ha2 : loa ≤ a2) (hc1 : loc ≤ c1) (hc2 : loc ≤ c2) (hK0 : 0 < K0)
    (hV1 : K0 * a1 ^ e * c1 ^ f ≤ V) (hV2 : K0 * a2 ^ e * c2 ^ f ≤ V) :
    |K0 * a1 ^ e * c1 ^ f - K0 * a2 ^ e * c2 ^ f| ≤
      V * (|e| / loa + |f| / loc) * max |a1 - a2| |c1 - c2| := by
  have p1 : 0 < a1 := by linarith
  have p2 : 0 < a2 := by linarith
  have q1 : 0 < c1 := by linarith
  have q2 : 0 < c2 := by linarith
  have ex : ∀ a c : ℝ, 0 < a → 0 < c → K0 * a ^ e * c ^ f =
      Real.exp (Real.log K0 + e * Real.log a + f * Real.log c) := by
    intro a c ha hc
    rw [Real.exp_add, Real.exp_add, Real.exp_log hK0, Real.rpow_def_of_pos ha,
      Real.rpow_def_of_pos hc, mul_comm (Real.log a) e, mul_comm (Real.log c) f]
  rw [ex a1 c1 p1 q1] at hV1 ⊢
  rw [ex a2 c2 p2 q2] at hV2 ⊢
  refine (exp_diff _ _ V hV1 hV2).trans ?_
  have hV0 : 0 ≤ V := le_trans (Real.exp_pos _).le hV1
  have d1 := log_diff loa a1 a2 hloa ha1 ha2
  have d2 := log_diff loc c1 c2 hloc hc1 hc2
  have hm1 : |a1 - a2| ≤ max |a1 - a2| |c1 - c2| := le_max_left _ _
  have hm2 : |c1 - c2| ≤ max |a1 - a2| |c1 - c2| := le_max_right _ _
  have : |Real.log K0 + e * Real.log a1 + f * Real.log c1 -
      (Real.log K0 + e * Real.log a2 + f * Real.log c2)| ≤
      (|e| / loa + |f| / loc) * max |a1 - a2| |c1 - c2| := by
    have : Real.log K0 + e * Real.log a1 + f * Real.log c1 -
        (Real.log K0 + e * Real.log a2 + f * Real.log c2) =
        e * (Real.log a1 - Real.log a2) + f * (Real.log c1 - Real.log c2) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |e| * |Real.log a1 - Real.log a2| ≤ |e| / loa * max |a1 - a2| |c1 - c2| := by
      calc _ ≤ |e| * (|a1 - a2| / loa) := by gcongr
        _ = |e| / loa * |a1 - a2| := by ring
        _ ≤ _ := by gcongr
    have t2 : |f| * |Real.log c1 - Real.log c2| ≤ |f| / loc * max |a1 - a2| |c1 - c2| := by
      calc _ ≤ |f| * (|c1 - c2| / loc) := by gcongr
        _ = |f| / loc * |c1 - c2| := by ring
        _ ≤ _ := by gcongr
    linarith
  calc V * _ ≤ V * ((|e| / loa + |f| / loc) * max |a1 - a2| |c1 - c2|) := by gcongr
    _ = _ := by ring

end MixScale.Dev.A3
end

section
namespace MixScale.Dev.A3

theorem lip_main (S : ProfileSpec) (hS : IsEffectiveProfile S) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ (K wstar T : ℝ), 1 ≤ K → 0 < wstar → wstar ≤ 1 → K / wstar ≤ T →
      ∀ a1 ∈ Set.Icc (aLow S wstar K) (aHigh S K), ∀ a2 ∈ Set.Icc (aLow S wstar K) (aHigh S K),
      ∀ c1 ∈ Set.Icc (cLow S wstar K) (cHigh S K), ∀ c2 ∈ Set.Icc (cLow S wstar K) (cHigh S K),
        |invScale S a1 c1 - invScale S a2 c2| ≤ C * T ^ D * max |a1 - a2| |c1 - c2| ∧
        |invWeight S a1 c1 - invWeight S a2 c2| ≤ C * T ^ D * max |a1 - a2| |c1 - c2| := by
  obtain ⟨hq, hα, hc0, hlam, -⟩ := hS
  obtain ⟨β, hβ⟩ : ∃ x : ℝ, x = 2 / S.α := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ x : ℝ, x = S.q / S.α := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = 1 / S.c0 + 1 / (S.lam * S.c0) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨σ, hσ⟩ : ∃ x : ℝ, x = S.q + S.α / 2 + 1 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ x : ℝ, x = S.q / 2 + S.α / 2 + 1 := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ x : ℝ, x = σ * β + τ := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ x : ℝ, x = S.q / 2 + σ * γ + τ := ⟨_, rfl⟩
  refine ⟨β * B + (1 + γ) * B, ⌈max E1 E2⌉₊, by positivity, ?_⟩
  intro K wstar T hK hw0 hw1 hKT a1 ha1 a2 ha2 c1 hc1 c2 hc2
  have hK0 : 0 < K := by linarith
  have hKs : K ≤ K / wstar := by rw [le_div_iff₀ hw0]; nlinarith
  have hKT' : K ≤ T := hKs.trans hKT
  have hsT : wstar⁻¹ ≤ T := by
    refine le_trans ?_ hKT
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hK hw0.le
  have hT1 : 1 ≤ T := hK.trans hKT'
  have hTp : 0 < T := by linarith
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = K ^ (S.q / 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = K ^ (S.α / 2) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; exact Real.rpow_pos_of_pos hK0 _
  have hQ0 : 0 < Q := by rw [hQ]; exact Real.rpow_pos_of_pos hK0 _
  have hP1 : 1 ≤ P := by rw [hP]; exact Real.one_le_rpow hK (by positivity)
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact Real.one_le_rpow hK (by positivity)
  have hPn : K ^ (-S.q / 2) = P⁻¹ := by
    rw [hP, ← Real.rpow_neg hK0.le]; congr 1; ring
  have hQn : K ^ (-S.α / 2) = Q⁻¹ := by
    rw [hQ, ← Real.rpow_neg hK0.le]; congr 1; ring
  have eaLow : aLow S wstar K = S.c0 * wstar * P⁻¹ := by
    unfold aLow; exact congrArg (S.c0 * wstar * ·) hPn
  have eaHigh : aHigh S K = S.c0 * P := by rw [hP]; rfl
  have ecLow : cLow S wstar K = S.lam * (S.c0 * wstar * P⁻¹) * Q⁻¹ := by
    unfold cLow; rw [eaLow]; exact congrArg (S.lam * (S.c0 * wstar * P⁻¹) * ·) hQn
  have ecHigh : cHigh S K = S.lam * (S.c0 * P) * Q := by rw [hP, hQ]; rfl
  rw [eaLow, eaHigh] at ha1 ha2
  rw [ecLow, ecHigh] at hc1 hc2
  obtain ⟨loa, hloa⟩ : ∃ x : ℝ, x = S.c0 * wstar * P⁻¹ := ⟨_, rfl⟩
  obtain ⟨loc, hloc⟩ : ∃ x : ℝ, x = S.lam * (S.c0 * wstar * P⁻¹) * Q⁻¹ := ⟨_, rfl⟩
  rw [← hloa] at ha1 ha2
  rw [← hloc] at hc1 hc2
  have hloa0 : 0 < loa := by rw [hloa]; positivity
  have hloc0 : 0 < loc := by rw [hloc]; positivity
  -- ratio bound
  have hr : ∀ a c : ℝ, a ∈ Set.Icc loa (S.c0 * P) → c ∈ Set.Icc loc (S.lam * (S.c0 * P) * Q) →
      S.lam * a / c ≤ P * P * Q * wstar⁻¹ := by
    intro a c ha hc
    have hapos : 0 < a := lt_of_lt_of_le hloa0 ha.1
    have hcpos : 0 < c := lt_of_lt_of_le hloc0 hc.1
    calc S.lam * a / c ≤ S.lam * (S.c0 * P) / loc := by
          apply div_le_div₀ (by positivity) _ hloc0 hc.1
          exact mul_le_mul_of_nonneg_left ha.2 hlam.le
      _ = P * P * Q * wstar⁻¹ := by rw [hloc]; field_simp
  -- X, Y
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = T ^ (S.q / 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = T ^ (S.α / 2) := ⟨_, rfl⟩
  have hPX : P ≤ X := by rw [hP, hX]; exact Real.rpow_le_rpow hK0.le hKT' (by positivity)
  have hQY : Q ≤ Y := by rw [hQ, hY]; exact Real.rpow_le_rpow hK0.le hKT' (by positivity)
  have hX1 : 1 ≤ X := by rw [hX]; exact Real.one_le_rpow hT1 (by positivity)
  have hY1 : 1 ≤ Y := by rw [hY]; exact Real.one_le_rpow hT1 (by positivity)
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hbase : P * P * Q * wstar⁻¹ ≤ T ^ σ := by
    have h1 : P * P * Q * wstar⁻¹ ≤ X * X * Y * T := by gcongr
    refine h1.trans (le_of_eq ?_)
    have e : T ^ σ = T ^ (S.q / 2) * T ^ (S.q / 2) * T ^ (S.α / 2) * T ^ (1 : ℝ) := by
      rw [← Real.rpow_add hTp, ← Real.rpow_add hTp, ← Real.rpow_add hTp]
      congr 1; try (simp only [hσ]; ring)
    rw [hX, hY, e, Real.rpow_one]
  have hbase0 : 0 < P * P * Q * wstar⁻¹ := by positivity
  have hVs : (P * P * Q * wstar⁻¹) ^ β ≤ T ^ (σ * β) := by
    calc _ ≤ (T ^ σ) ^ β := Real.rpow_le_rpow hbase0.le hbase hβ0.le
      _ = _ := by rw [← Real.rpow_mul (by linarith)]
  have hVw : (P * P * Q * wstar⁻¹) ^ γ ≤ T ^ (σ * γ) := by
    calc _ ≤ (T ^ σ) ^ γ := Real.rpow_le_rpow hbase0.le hbase hγ0.le
      _ = _ := by rw [← Real.rpow_mul (by linarith)]
  -- inverse lower bounds
  have hinv : 1 / loa + 1 / loc ≤ B * T ^ τ := by
    have e1 : 1 / loa = P * wstar⁻¹ / S.c0 := by rw [hloa]; field_simp
    have e2 : 1 / loc = P * Q * wstar⁻¹ / (S.lam * S.c0) := by rw [hloc]; field_simp
    have hTt : X * Y * T = T ^ τ := by
      have e : T ^ τ = T ^ (S.q / 2) * T ^ (S.α / 2) * T ^ (1 : ℝ) := by
        rw [← Real.rpow_add hTp, ← Real.rpow_add hTp]
        congr 1; try (simp only [hτ]; ring)
      rw [hX, hY, e, Real.rpow_one]
    have h1 : P * wstar⁻¹ ≤ X * Y * T := by
      calc P * wstar⁻¹ ≤ X * 1 * T := by gcongr; simpa using hPX
        _ ≤ X * Y * T := by gcongr
    have h2 : P * Q * wstar⁻¹ ≤ X * Y * T := by gcongr
    rw [e1, e2, ← hTt]
    have : P * wstar⁻¹ / S.c0 ≤ (X * Y * T) / S.c0 := by gcongr
    have h3 : P * Q * wstar⁻¹ / (S.lam * S.c0) ≤ (X * Y * T) / (S.lam * S.c0) := by gcongr
    calc _ ≤ (X * Y * T) / S.c0 + (X * Y * T) / (S.lam * S.c0) := add_le_add this h3
      _ = B * (X * Y * T) := by rw [hB]; ring
  -- expressions
  have hRa : ∀ a c : ℝ, 0 < a → 0 < c → invScale S a c = S.lam ^ β * a ^ β * c ^ (-β) := by
    intro a c ha hc
    simp only [invScale]
    rw [← hβ, Real.div_rpow (by positivity) hc.le, Real.mul_rpow hlam.le ha.le,
      Real.rpow_neg hc.le]; ring
  have hRw : ∀ a c : ℝ, 0 < a → 0 < c →
      invWeight S a c = (S.lam ^ γ / S.c0) * a ^ (1 + γ) * c ^ (-γ) := by
    intro a c ha hc
    simp only [invWeight, invScale]
    rw [← hβ, ← Real.rpow_mul (by positivity), show β * (S.q / 2) = γ by rw [hβ, hγ]; field_simp,
      Real.div_rpow (by positivity) hc.le, Real.mul_rpow hlam.le ha.le, Real.rpow_neg hc.le,
      Real.rpow_add ha, Real.rpow_one]
    field_simp
  have ha1' := ha1; have ha2' := ha2; have hc1' := hc1; have hc2' := hc2
  have hp1 : 0 < a1 := lt_of_lt_of_le hloa0 ha1.1
  have hp2 : 0 < a2 := lt_of_lt_of_le hloa0 ha2.1
  have hq1 : 0 < c1 := lt_of_lt_of_le hloc0 hc1.1
  have hq2 : 0 < c2 := lt_of_lt_of_le hloc0 hc2.1
  have hr1 := hr a1 c1 ha1 hc1
  have hr2 := hr a2 c2 ha2 hc2
  have hr1' : 0 < S.lam * a1 / c1 := by positivity
  have hr2' : 0 < S.lam * a2 / c2 := by positivity
  have hm0 : 0 ≤ max |a1 - a2| |c1 - c2| := le_max_of_le_left (abs_nonneg _)
  have hTtau : 0 ≤ T ^ τ := by positivity
  constructor
  · -- invScale
    have hV : ∀ a c : ℝ, 0 < a → 0 < c → S.lam * a / c ≤ P * P * Q * wstar⁻¹ →
        S.lam ^ β * a ^ β * c ^ (-β) ≤ T ^ (σ * β) := by
      intro a c ha hc h
      have : S.lam ^ β * a ^ β * c ^ (-β) = (S.lam * a / c) ^ β := by
        rw [Real.div_rpow (by positivity) hc.le, Real.mul_rpow hlam.le ha.le,
          Real.rpow_neg hc.le]; ring
      rw [this]
      exact (Real.rpow_le_rpow (by positivity) h hβ0.le).trans hVs
    have := power_lip loa loc a1 a2 c1 c2 (S.lam ^ β) β (-β) (T ^ (σ * β)) hloa0 hloc0 ha1.1 ha2.1
      hc1.1 hc2.1 (by positivity) (hV a1 c1 hp1 hq1 hr1) (hV a2 c2 hp2 hq2 hr2)
    rw [hRa a1 c1 hp1 hq1, hRa a2 c2 hp2 hq2]
    refine this.trans ?_
    have hfac : (|β| / loa + |-β| / loc) = β * (1 / loa + 1 / loc) := by
      rw [abs_neg, abs_of_pos hβ0]; ring
    rw [hfac]
    have h1 : β * (1 / loa + 1 / loc) ≤ β * (B * T ^ τ) := by gcongr
    have hTs : T ^ (σ * β) * (β * (B * T ^ τ)) = β * B * T ^ E1 := by
      rw [hE1, Real.rpow_add hTp]; ring
    have hE : T ^ E1 ≤ T ^ ((⌈max E1 E2⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT1 ((le_max_left _ _).trans (Nat.le_ceil _))
    rw [Real.rpow_natCast] at hE
    calc T ^ (σ * β) * (β * (1 / loa + 1 / loc)) * max |a1 - a2| |c1 - c2|
        ≤ T ^ (σ * β) * (β * (B * T ^ τ)) * max |a1 - a2| |c1 - c2| := by gcongr
      _ = β * B * T ^ E1 * max |a1 - a2| |c1 - c2| := by rw [hTs]
      _ ≤ (β * B + (1 + γ) * B) * T ^ ⌈max E1 E2⌉₊ * max |a1 - a2| |c1 - c2| := by
          have : β * B * T ^ E1 ≤ (β * B + (1 + γ) * B) * T ^ ⌈max E1 E2⌉₊ := by
            calc β * B * T ^ E1 ≤ β * B * T ^ ⌈max E1 E2⌉₊ := by gcongr
              _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_pos (by linarith : (0:ℝ) < 1 + γ) hB0]) (by positivity)
          gcongr
  · -- invWeight
    have hV : ∀ a c : ℝ, a ∈ Set.Icc loa (S.c0 * P) → 0 < a → 0 < c →
        S.lam * a / c ≤ P * P * Q * wstar⁻¹ →
        (S.lam ^ γ / S.c0) * a ^ (1 + γ) * c ^ (-γ) ≤ X * T ^ (σ * γ) := by
      intro a c haI ha hc h
      have : (S.lam ^ γ / S.c0) * a ^ (1 + γ) * c ^ (-γ) = a * (S.lam * a / c) ^ γ / S.c0 := by
        rw [Real.div_rpow (by positivity) hc.le, Real.mul_rpow hlam.le ha.le,
          Real.rpow_neg hc.le, Real.rpow_add ha, Real.rpow_one]; field_simp
      rw [this]
      have h1 : (S.lam * a / c) ^ γ ≤ T ^ (σ * γ) :=
        (Real.rpow_le_rpow (by positivity) h hγ0.le).trans hVw
      have h2 : a * (S.lam * a / c) ^ γ ≤ (S.c0 * P) * T ^ (σ * γ) := by
        have : 0 ≤ (S.lam * a / c) ^ γ := by positivity
        calc _ ≤ (S.c0 * P) * (S.lam * a / c) ^ γ := by gcongr; exact haI.2
          _ ≤ _ := by gcongr
      rw [div_le_iff₀ hc0]
      calc a * (S.lam * a / c) ^ γ ≤ (S.c0 * P) * T ^ (σ * γ) := h2
        _ ≤ (S.c0 * X) * T ^ (σ * γ) := by gcongr
        _ = _ := by ring
    have := power_lip loa loc a1 a2 c1 c2 (S.lam ^ γ / S.c0) (1 + γ) (-γ) (X * T ^ (σ * γ)) hloa0 hloc0
      ha1.1 ha2.1 hc1.1 hc2.1 (by positivity) (hV a1 c1 ha1 hp1 hq1 hr1)
      (hV a2 c2 ha2 hp2 hq2 hr2)
    rw [hRw a1 c1 hp1 hq1, hRw a2 c2 hp2 hq2]
    refine this.trans ?_
    have hfac : (|1 + γ| / loa + |-γ| / loc) ≤ (1 + γ) * (1 / loa + 1 / loc) := by
      rw [abs_neg, abs_of_pos (by linarith), abs_of_pos hγ0]
      have i1 : 0 ≤ 1 / loc := by positivity
      calc (1 + γ) / loa + γ / loc = (1 + γ) * (1 / loa) + γ * (1 / loc) := by ring
        _ ≤ (1 + γ) * (1 / loa) + (1 + γ) * (1 / loc) := by gcongr; linarith
        _ = _ := by ring
    have h1 : (1 + γ) * (1 / loa + 1 / loc) ≤ (1 + γ) * (B * T ^ τ) := by gcongr
    have hTs : X * T ^ (σ * γ) * ((1 + γ) * (B * T ^ τ)) = (1 + γ) * B * T ^ E2 := by
      rw [hE2, hX, Real.rpow_add hTp, Real.rpow_add hTp]; ring
    have hE : T ^ E2 ≤ T ^ ((⌈max E1 E2⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT1 ((le_max_right _ _).trans (Nat.le_ceil _))
    rw [Real.rpow_natCast] at hE
    have hXV : 0 ≤ X * T ^ (σ * γ) := by positivity
    calc _ ≤ X * T ^ (σ * γ) * ((1 + γ) * (1 / loa + 1 / loc)) * max |a1 - a2| |c1 - c2| := by
          gcongr
      _ ≤ X * T ^ (σ * γ) * ((1 + γ) * (B * T ^ τ)) * max |a1 - a2| |c1 - c2| := by gcongr
      _ = (1 + γ) * B * T ^ E2 * max |a1 - a2| |c1 - c2| := by rw [hTs]
      _ ≤ (β * B + (1 + γ) * B) * T ^ ⌈max E1 E2⌉₊ * max |a1 - a2| |c1 - c2| := by
          have : (1 + γ) * B * T ^ E2 ≤ (β * B + (1 + γ) * B) * T ^ ⌈max E1 E2⌉₊ := by
            calc (1 + γ) * B * T ^ E2 ≤ (1 + γ) * B * T ^ ⌈max E1 E2⌉₊ := by gcongr
              _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_pos hβ0 hB0]) (by positivity)
          gcongr

end MixScale.Dev.A3
end

section
namespace MixScale.Dev.A3

lemma clip_sub (lo hi x x' : ℝ) : |clip lo hi x - clip lo hi x'| ≤ |x - x'| := by
  have h1 : ∀ u u' : ℝ, |min hi u - min hi u'| ≤ |u - u'| := fun u u' => by
    rw [abs_le]
    constructor <;> simp only [min_def] <;> split_ifs <;>
      linarith [le_abs_self (u - u'), neg_abs_le (u - u')]
  have h2 : ∀ u u' : ℝ, |max lo u - max lo u'| ≤ |u - u'| := fun u u' => by
    rw [abs_le]
    constructor <;> simp only [max_def] <;> split_ifs <;>
      linarith [le_abs_self (u - u'), neg_abs_le (u - u')]
  exact (h2 _ _).trans (h1 _ _)

lemma clip_fix (lo hi y : ℝ) (h1 : lo ≤ y) (h2 : y ≤ hi) : clip lo hi y = y := by
  simp only [clip]; rw [min_eq_right h2, max_eq_right h1]

lemma clip_mem (lo hi x : ℝ) (h : lo ≤ hi) : clip lo hi x ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma clip_lip (lo hi x y : ℝ) (h1 : lo ≤ y) (h2 : y ≤ hi) : |clip lo hi x - y| ≤ |x - y| := by
  have := clip_sub lo hi x y
  rwa [clip_fix lo hi y h1 h2] at this

end MixScale.Dev.A3

namespace MixScale
open Dev.A3

theorem chk_lemma_A_3 (S : ProfileSpec) (hS : IsEffectiveProfile S) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧
      ∀ (k : ℕ) (M K Δ wstar : ℝ) (b v w : Fin k → ℝ), 0 < wstar → Scalar17 M K Δ wstar b v w →
      ∀ j : Fin k,
        v j = invScale S (ampl S (w j) (v j)) (corr S (w j) (v j)) ∧
        w j = invWeight S (ampl S (w j) (v j)) (corr S (w j) (v j)) ∧
        ampl S (w j) (v j) ∈ Set.Icc (aLow S wstar K) (aHigh S K) ∧
        corr S (w j) (v j) ∈ Set.Icc (cLow S wstar K) (cHigh S K) ∧
        (∀ x : ℝ, |clip (aLow S wstar K) (aHigh S K) x - ampl S (w j) (v j)| ≤
          |x - ampl S (w j) (v j)|) ∧
        (∀ x : ℝ, |clip (cLow S wstar K) (cHigh S K) x - corr S (w j) (v j)| ≤
          |x - corr S (w j) (v j)|) ∧
        (∀ a₁ ∈ Set.Icc (aLow S wstar K) (aHigh S K), ∀ a₂ ∈ Set.Icc (aLow S wstar K) (aHigh S K),
          ∀ c₁ ∈ Set.Icc (cLow S wstar K) (cHigh S K), ∀ c₂ ∈ Set.Icc (cLow S wstar K) (cHigh S K),
            |invScale S a₁ c₁ - invScale S a₂ c₂| ≤
                C * ((k : ℝ) * M * K / wstar) ^ D * max |a₁ - a₂| |c₁ - c₂| ∧
            |invWeight S a₁ c₁ - invWeight S a₂ c₂| ≤
                C * ((k : ℝ) * M * K / wstar) ^ D * max |a₁ - a₂| |c₁ - c₂|) ∧
        ∀ η ahat chat : ℝ, |ahat - ampl S (w j) (v j)| ≤ η → |chat - corr S (w j) (v j)| ≤ η →
          |clip K⁻¹ K (invScale S (clip (aLow S wstar K) (aHigh S K) ahat)
              (clip (cLow S wstar K) (cHigh S K) chat)) - v j| ≤
            C * ((k : ℝ) * M * K / wstar) ^ D * η ∧
          |clip wstar 1 (invWeight S (clip (aLow S wstar K) (aHigh S K) ahat)
              (clip (cLow S wstar K) (cHigh S K) chat)) - w j| ≤
            C * ((k : ℝ) * M * K / wstar) ^ D * η := by
  obtain ⟨C, D, hC, hL⟩ := lip_main S hS
  refine ⟨C, D, hC, ?_⟩
  obtain ⟨hq, hα, hc0, hlam, -⟩ := hS
  intro k M K Δ wstar b v w hw0 hsc j
  obtain ⟨hM, hK, -, -, -, -, hv, hwl, hsum⟩ := hsc
  have hK0 : 0 < K := by linarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Fin.pos j
  have hwj1 : w j ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := w) (fun i _ => le_trans hw0.le (hwl i)) (Finset.mem_univ j)
  have hw1 : wstar ≤ 1 := (hwl j).trans hwj1
  have hwjpos : 0 < w j := lt_of_lt_of_le hw0 (hwl j)
  obtain ⟨hv1, hv2⟩ := hv j
  have hvpos : 0 < v j := lt_of_lt_of_le (inv_pos.2 hK0) hv1
  set a := ampl S (w j) (v j) with ha
  set c := corr S (w j) (v j) with hc
  have hapos : 0 < a := by simp only [ha, ampl]; positivity
  have hcpos : 0 < c := by simp only [hc, corr]; positivity
  have hcdef : c = S.lam * a * v j ^ (-S.α / 2) := rfl
  have hvp : ∀ s : ℝ, 0 ≤ s → K ^ (-s / 2) ≤ v j ^ (-s / 2) ∧ v j ^ (-s / 2) ≤ K ^ (s / 2) := by
    intro s hs
    refine ⟨Real.rpow_le_rpow_of_nonpos hvpos hv2 (by linarith), ?_⟩
    have h := Real.rpow_le_rpow_of_nonpos (inv_pos.2 hK0) hv1 (by linarith : -s / 2 ≤ 0)
    rw [Real.inv_rpow hK0.le, ← Real.rpow_neg hK0.le] at h
    have e : -(-s / 2) = s / 2 := by ring
    rwa [e] at h
  -- (1)
  have hratio : S.lam * a / c = v j ^ (S.α / 2) := by
    have e : v j ^ (-S.α / 2) = (v j ^ (S.α / 2))⁻¹ := by
      rw [← Real.rpow_neg hvpos.le]; congr 1; ring
    rw [hcdef, e]
    have : 0 < v j ^ (S.α / 2) := Real.rpow_pos_of_pos hvpos _
    field_simp
  have hv_eq : v j = invScale S a c := by
    simp only [invScale]; rw [hratio, ← Real.rpow_mul hvpos.le]
    have : S.α / 2 * (2 / S.α) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hw_eq : w j = invWeight S a c := by
    simp only [invWeight]; rw [← hv_eq, ha]; simp only [ampl]
    have e : v j ^ (-S.q / 2) * v j ^ (S.q / 2) = 1 := by
      rw [← Real.rpow_add hvpos, show -S.q / 2 + S.q / 2 = 0 by ring, Real.rpow_zero]
    rw [show S.c0 * w j * v j ^ (-S.q / 2) * v j ^ (S.q / 2) / S.c0 =
      w j * (v j ^ (-S.q / 2) * v j ^ (S.q / 2)) by field_simp, e, mul_one]
  have hmem_a : a ∈ Set.Icc (aLow S wstar K) (aHigh S K) := by
    obtain ⟨b1, b2⟩ := hvp S.q hq.le
    constructor
    · simp only [aLow, ha, ampl]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hwl j) hc0.le) b1
        (Real.rpow_nonneg hK0.le _) (mul_nonneg hc0.le hwjpos.le)
    · simp only [aHigh, ha, ampl]
      calc S.c0 * w j * v j ^ (-S.q / 2) ≤ S.c0 * 1 * K ^ (S.q / 2) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hwj1 hc0.le) b2
              (Real.rpow_nonneg hvpos.le _) (by positivity : (0:ℝ) ≤ S.c0 * 1)
        _ = _ := by ring
  have hmem_c : c ∈ Set.Icc (cLow S wstar K) (cHigh S K) := by
    obtain ⟨b1, b2⟩ := hvp S.α hα.le
    constructor
    · simp only [cLow, hcdef]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmem_a.1 hlam.le) b1
        (Real.rpow_nonneg hK0.le _) (mul_nonneg hlam.le hapos.le)
    · simp only [cHigh, hcdef]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmem_a.2 hlam.le) b2
        (Real.rpow_nonneg hvpos.le _) (mul_nonneg hlam.le (hapos.le.trans hmem_a.2))
  have hlohi_a : aLow S wstar K ≤ aHigh S K := hmem_a.1.trans hmem_a.2
  have hlohi_c : cLow S wstar K ≤ cHigh S K := hmem_c.1.trans hmem_c.2
  have hkM : 1 ≤ (k : ℝ) * M := by nlinarith
  have hKk : K ≤ (k : ℝ) * M * K := by nlinarith
  have hT1 : K / wstar ≤ (k : ℝ) * M * K / wstar := div_le_div_of_nonneg_right hKk hw0.le
  have hLip := hL K wstar _ hK hw0 hw1 hT1
  have hTpos : 0 < (k : ℝ) * M * K / wstar := by positivity
  have hCT : 0 ≤ C * ((k : ℝ) * M * K / wstar) ^ D := by positivity
  refine ⟨hv_eq, hw_eq, hmem_a, hmem_c, fun x => clip_lip _ _ x a hmem_a.1 hmem_a.2,
    fun x => clip_lip _ _ x c hmem_c.1 hmem_c.2, hLip, ?_⟩
  intro η ahat chat h1 h2
  have ha' := clip_mem (aLow S wstar K) (aHigh S K) ahat hlohi_a
  have hc' := clip_mem (cLow S wstar K) (cHigh S K) chat hlohi_c
  have d1 : |clip (aLow S wstar K) (aHigh S K) ahat - a| ≤ η :=
    (clip_lip _ _ ahat a hmem_a.1 hmem_a.2).trans h1
  have d2 : |clip (cLow S wstar K) (cHigh S K) chat - c| ≤ η :=
    (clip_lip _ _ chat c hmem_c.1 hmem_c.2).trans h2
  obtain ⟨L1, L2⟩ := hLip _ ha' a hmem_a _ hc' c hmem_c
  have hm : max |clip (aLow S wstar K) (aHigh S K) ahat - a|
      |clip (cLow S wstar K) (cHigh S K) chat - c| ≤ η := max_le d1 d2
  have L1' := L1.trans (mul_le_mul_of_nonneg_left hm hCT)
  have L2' := L2.trans (mul_le_mul_of_nonneg_left hm hCT)
  constructor
  · refine (clip_lip _ _ _ (v j) hv1 hv2).trans ?_
    rw [hv_eq]; exact L1'
  · refine (clip_lip _ _ _ (w j) (hwl j) hwj1).trans ?_
    rw [hw_eq]; exact L2'

end MixScale
end

theorem solution : type_of% @MixScale.chk_lemma_A_3 := @MixScale.chk_lemma_A_3
