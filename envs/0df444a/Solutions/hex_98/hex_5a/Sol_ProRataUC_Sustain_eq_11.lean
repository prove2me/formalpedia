-- Prove2me | solution 1 for ProRataUC.Sustain.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-08T06:28:01.346085+00:00
-- url     : https://prove2.me/submissions/bd97951a-3aa2-40f9-a2d0-5dc3764376e4

import Mathlib
import Definitions.hex_65.hex_1c.Def_ProRataUC_Sustain_Setting

open ProRataUC ProRataUC.Sustain

namespace P2MHole01_0e3ef42a
universe u_1
theorem solution {M : Type u_1} [inst : Fintype M] (s : Setting M) (hs : s.Standing) :
  fee s = s.lam1 := by
  obtain ⟨_, hlam, _, _, _, _, _, _, _, hpi1, hpi2⟩ := hs
  rw [fee, hpi1, hpi2, mul_one, mul_one]
  rw [min_eq_left (le_of_lt hlam)]
end P2MHole01_0e3ef42a

-- The fee of §2.2 with all artists on the platform: under the standing assumptions
-- `∑_i π_i = 1`, so `Fee = min (λ1·1, λ2·1) = λ1` because `λ1 < λ2`.
-- riskiest
lemma fee_eq_lam1 {M : Type*} [Fintype M] (s : Setting M) (hs : s.Standing) :
    fee s = s.lam1 := by
  (first | exact P2MHole01_0e3ef42a.solution s hs | (apply P2MHole01_0e3ef42a.solution <;> assumption))

namespace P2MHole02_d38bfa0a
universe u_1
theorem solution {M : Type u_1} [inst : Fintype M] (s : Setting M) (hs : s.Standing) (β : ℝ) (j : M) :
  userCentricPay s β j = β * fee s * (s.q1 * s.pi1 j + s.q2 * s.pi2 j) := by
  -- Destructure Standing
  rcases hs with ⟨hlam1pos, hlam1ltlam2, hq1pos, hq1lt1, hq2pos, hq2lt1, hqsum, hpi1nonneg, hpi2nonneg, hsum1, hsum2⟩
  -- fee = lam1
  have hfee : fee s = s.lam1 := by
    calc
      fee s = min (s.lam1 * ∑ j, s.pi1 j) (s.lam2 * ∑ j, s.pi2 j) := rfl
      _ = min (s.lam1 * 1) (s.lam2 * 1) := by rw [hsum1, hsum2]
      _ = min s.lam1 s.lam2 := by ring
      _ = s.lam1 := by rw [min_eq_left (le_of_lt hlam1ltlam2)]
  -- Sums with lam factors
  have hsumlam1 : ∑ k, s.lam1 * s.pi1 k = s.lam1 := by
    calc
      ∑ k, s.lam1 * s.pi1 k = s.lam1 * ∑ k, s.pi1 k := by rw [← Finset.mul_sum]
      _ = s.lam1 * 1 := by rw [hsum1]
      _ = s.lam1 := by ring
  have hsumlam2 : ∑ k, s.lam2 * s.pi2 k = s.lam2 := by
    calc
      ∑ k, s.lam2 * s.pi2 k = s.lam2 * ∑ k, s.pi2 k := by rw [← Finset.mul_sum]
      _ = s.lam2 * 1 := by rw [hsum2]
      _ = s.lam2 := by ring
  -- lam2 positive
  have hlam2pos : 0 < s.lam2 := by linarith
  -- Main simplification
  rw [userCentricPay]
  rw [hsumlam1, hsumlam2]
  field_simp [hlam1pos.ne', hlam2pos.ne']
end P2MHole02_d38bfa0a

-- Definition 2 user-centric payment, first simplification (paper (11), p. 16): under the
-- standing assumptions `∑_k λ_i π_ik = λ_i`, so the two fractions of Def. 2 collapse and
-- every artist's payment is `β·Fee·(q1 π1j + q2 π2j)`.
lemma uc_at_fee {M : Type*} [Fintype M] (s : Setting M) (hs : s.Standing) (β : ℝ) (j : M) :
    userCentricPay s β j = β * fee s * (s.q1 * s.pi1 j + s.q2 * s.pi2 j) := by
  (first | exact P2MHole02_d38bfa0a.solution s hs β j | (apply P2MHole02_d38bfa0a.solution <;> assumption))

-- The weight `w_j = q1 π1j + q2 π2j` of (11) is strictly positive.
lemma w_pos {M : Type*} [Fintype M] (s : Setting M) (hs : s.Standing)
    (hpos : ∀ j, 0 < s.pi1 j) (j : M) : 0 < s.q1 * s.pi1 j + s.q2 * s.pi2 j := by
  nlinarith [show 0 < s.q1 from hs.2.2.1, show 0 < s.q2 from hs.2.2.2.2.1,
    show 0 ≤ s.pi2 j from hs.2.2.2.2.2.2.2.2.1 j, hpos j]

theorem solution {M : Type*} [Fintype M] [Nonempty M] (s : Setting M) (hs : s.Standing)
    (hA : Assumption1 s) (hpos : ∀ j, 0 < s.pi1 j) (β : ℝ) :
    (∀ j, soloRevenue s j ≤ userCentricPay s β j) ↔ betaUC s ≤ β := by
  constructor
  · -- (→) divide each per-artist bound by w_j > 0, take the sup', multiply by 1/λ1
    intro h
    unfold betaUC
    let w (j : M) := s.q1 * s.pi1 j + s.q2 * s.pi2 j
    have hsup : (Finset.univ : Finset M).sup' Finset.univ_nonempty
        (fun j => soloRevenue s j / w j) ≤ β * s.lam1 := by
      rw [Finset.sup'_le_iff]
      intro j hj
      rw [div_le_iff₀ (w_pos s hs hpos j)]
      have huc := uc_at_fee s hs β j
      rw [fee_eq_lam1 s hs] at huc
      simpa [huc] using h j
    calc
      (1 / s.lam1) * (Finset.univ.sup' Finset.univ_nonempty
          (fun j => soloRevenue s j / w j))
          ≤ (1 / s.lam1) * (β * s.lam1) :=
        mul_le_mul_of_nonneg_left hsup (one_div_pos.mpr hs.1).le
      _ = β := by
        field_simp [show s.lam1 ≠ 0 from ne_of_gt hs.1]
  · -- (←) pointwise: R_j / w_j ≤ sup' by le_sup', and (1/λ1)·sup' ≤ β gives sup' ≤ β·λ1
    intro h
    unfold betaUC at h
    intro j
    let w (j : M) := s.q1 * s.pi1 j + s.q2 * s.pi2 j
    let X := (Finset.univ : Finset M).sup' Finset.univ_nonempty
        (fun j => soloRevenue s j / w j)
    have hdiv : X / s.lam1 = (1 / s.lam1) * X := by
      field_simp [show s.lam1 ≠ 0 from ne_of_gt hs.1]
    have hd : X / s.lam1 ≤ β := hdiv ▸ h
    have hsup : X ≤ β * s.lam1 := (div_le_iff₀ hs.1).mp hd
    have hrw : soloRevenue s j / w j ≤ β * s.lam1 :=
      (Finset.le_sup' _ (Finset.mem_univ j)).trans hsup
    have huc := uc_at_fee s hs β j
    rw [fee_eq_lam1 s hs] at huc
    simpa [huc] using (div_le_iff₀ (w_pos s hs hpos j)).mp hrw
