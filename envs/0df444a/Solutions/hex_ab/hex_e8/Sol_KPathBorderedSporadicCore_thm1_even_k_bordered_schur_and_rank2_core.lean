-- Prove2me | solution 1 for KPathBorderedSporadicCore.thm1_even_k_bordered_schur_and_rank2_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:58:17.319275+00:00
-- url     : https://prove2.me/submissions/e01d977e-c3a7-4ca2-8ea9-b6f47bc38144

theorem solution (m t : Int) :
    let k : Int := 2 * m
    let h : Int := k - 1
    -- (1) Exact rank-1 + linear border-shift factorization: k*t*(h*t + 1) - t = h*t*(k*t + 1)
    (k * t * (h * t + 1) - t = h * t * (k * t + 1)) ∧
    -- (2) Sherman-Morrison induction numerator for E_R^T T_{(t+1)P_k}^{-1} 1:
    --     -t*((t+1)*k + 1) + t*k = -t*(t*k + 1)
    ((-t) * ((t + 1) * k + 1) + t * k = (-t) * (t * k + 1)) ∧
    -- (3) Final update numerator: ((t+1)*k + 1) + t = (t + 1)*(k + 1)
    (((t + 1) * k + 1) + t = (t + 1) * (k + 1)) ∧
    -- (4) Rank-2 full k x k kernel determinant at r = 0:
    --     (t*k + 1)*(-m*t) + t^2 * m = -m*t*(h*t + 1)
    ((t * k + 1) * (-(m * t)) + t * t * m = -(m * t * (h * t + 1))) ∧
    -- (5) Base-case t = 1 specialization: m*1*(h*1 + 1) = m*k = k^2 / 2
    (m * 1 * (h * 1 + 1) = m * k) ∧
    -- (6) Cancellation of quadratic lambda^2 term in even-k bordered Schur determinant:
    --     For any scalars (g, a, q, lam):
    --     (g - lam*a + lam*lam*q/4)*(1 - lam*q) + lam*(a - lam*q/2)^2
    --     Cleared by 4:
    (∀ g a q lam : Int,
      (4 * g - 4 * lam * a + lam * lam * q) * (1 - lam * q)
        + lam * (2 * a - lam * q) * (2 * a - lam * q)
      = 4 * g - 4 * lam * (g * q + a - a * a) + lam * lam * q) := by
  intro k h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) 2*m*t*((2*m - 1)*t + 1) - t = (2*m - 1)*t*(2*m*t + 1)
    dsimp [k, h]
    rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
    have hcomm : 2 * m * t * ((2 * m - 1) * t) = (2 * m - 1) * t * (2 * m * t) :=
      Int.mul_comm _ _
    have hlin : 2 * m * t - t = (2 * m - 1) * t := by
      rw [Int.sub_mul, Int.one_mul]
    rw [hcomm]
    omega
  · -- (2) (-t)*((t+1)*(2*m) + 1) + t*(2*m) = (-t)*(t*(2*m) + 1)
    dsimp [k]
    have hsub : (t + 1) * (2 * m) + 1 = (t * (2 * m) + 1) + 2 * m := by
      rw [Int.add_mul, Int.one_mul]
      omega
    have hneg : (-t) * (2 * m) = -(t * (2 * m)) := Int.neg_mul t (2 * m)
    rw [hsub, Int.mul_add, hneg]
    omega
  · -- (3)
    dsimp [k]
    rw [Int.mul_add, Int.mul_one]
    omega
  · -- (4)
    dsimp [k, h]
    have lhs_rw : (t * (2 * m) + 1) * (-(m * t)) + t * t * m
        = -(m * t * ((2 * m - 1) * t + 1)) := by
      have h1 : (t * (2 * m) + 1) * (-(m * t)) = -(t * (2 * m) * (m * t) + m * t) := by
        rw [Int.add_mul, Int.one_mul, Int.mul_neg, Int.neg_add]
      have h2 : m * t * ((2 * m - 1) * t + 1) = m * t * ((2 * m - 1) * t) + m * t := by
        rw [Int.mul_add, Int.mul_one]
      have h3 : m * t * ((2 * m - 1) * t) = m * t * (2 * m * t) - m * t * t := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
      have h4 : t * (2 * m) * (m * t) = m * t * (2 * m * t) := by
        calc t * (2 * m) * (m * t)
            = (2 * m * t) * (m * t) := by rw [Int.mul_comm t (2 * m)]
          _ = m * t * (2 * m * t) := by rw [Int.mul_comm]
      have h5 : t * t * m = m * t * t := by
        calc t * t * m = m * (t * t) := by rw [Int.mul_comm]
          _ = m * t * t := by rw [Int.mul_assoc]
      rw [h1, h2, h3, h4, h5]
      omega
    exact lhs_rw
  · -- (5) m * 1 * ((2*m - 1)*1 + 1) = m * (2*m)
    dsimp [k, h]
    rw [Int.mul_one, Int.mul_one]
    have : 2 * m - 1 + 1 = 2 * m := by omega
    rw [this]
  · -- (6) Cleared-denominator polynomial cancellation
    intro g a q lam
    have expand_left :
        (4 * g - 4 * lam * a + lam * lam * q) * (1 - lam * q)
        = (4 * g - 4 * lam * a + lam * lam * q)
          - (4 * g - 4 * lam * a + lam * lam * q) * (lam * q) := by
      rw [Int.mul_sub, Int.mul_one]
    have expand_right :
        lam * (2 * a - lam * q) * (2 * a - lam * q)
        = 4 * lam * (a * a) - 4 * lam * a * (lam * q) + lam * lam * q * (lam * q) := by
      have p1 : (2 * a - lam * q) * (2 * a - lam * q)
          = 2 * a * (2 * a) - 2 * a * (lam * q) - lam * q * (2 * a) + lam * q * (lam * q) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      rw [Int.mul_assoc, p1]
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
      have t1 : lam * (2 * a * (2 * a)) = 4 * lam * (a * a) := by
        have h2a : 2 * a * (2 * a) = 4 * (a * a) := by
          calc 2 * a * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc 2 a (2 * a)
            _ = 2 * (2 * a * a) := by rw [Int.mul_comm a (2 * a)]
            _ = 2 * (2 * (a * a)) := by rw [Int.mul_assoc 2 a a]
            _ = (2 * 2) * (a * a) := (Int.mul_assoc 2 2 (a * a)).symm
            _ = 4 * (a * a) := rfl
        rw [h2a, ← Int.mul_assoc, Int.mul_comm lam 4]
      have t2 : lam * (2 * a * (lam * q)) = 2 * lam * a * (lam * q) := by
        calc lam * (2 * a * (lam * q))
            = (lam * (2 * a)) * (lam * q) := (Int.mul_assoc lam (2 * a) (lam * q)).symm
          _ = (2 * lam * a) * (lam * q) := by
              have : lam * (2 * a) = 2 * lam * a := by
                rw [← Int.mul_assoc, Int.mul_comm lam 2]
              rw [this]
      have t3 : lam * (lam * q * (2 * a)) = 2 * lam * a * (lam * q) := by
        rw [Int.mul_comm (lam * q) (2 * a)]
        exact t2
      have t4 : lam * (lam * q * (lam * q)) = lam * lam * q * (lam * q) := by
        calc lam * (lam * q * (lam * q))
            = (lam * (lam * q)) * (lam * q) := (Int.mul_assoc lam (lam * q) (lam * q)).symm
          _ = (lam * lam * q) * (lam * q) := by rw [← Int.mul_assoc lam lam q]
      rw [t1, t2, t3, t4]
      have t23 : 2 * lam * a * (lam * q) + 2 * lam * a * (lam * q) = 4 * lam * a * (lam * q) := by
        rw [← Int.add_mul]
        have : 2 * lam * a + 2 * lam * a = 4 * lam * a := by
          rw [← Int.add_mul, ← Int.add_mul]
          rfl
        rw [this]
      omega
    rw [expand_left, expand_right]
    have d1 : (4 * g - 4 * lam * a + lam * lam * q) * (lam * q)
        = 4 * g * (lam * q) - 4 * lam * a * (lam * q) + lam * lam * q * (lam * q) := by
      rw [Int.add_mul, Int.sub_mul]
    rw [d1]
    have d2 : 4 * g * (lam * q) = 4 * lam * (g * q) := by
      calc 4 * g * (lam * q)
          = ((4 * g) * lam) * q := (Int.mul_assoc (4 * g) lam q).symm
        _ = (4 * (g * lam)) * q := by rw [Int.mul_assoc 4 g lam]
        _ = (4 * (lam * g)) * q := by rw [Int.mul_comm g lam]
        _ = ((4 * lam) * g) * q := by rw [← Int.mul_assoc 4 lam g]
        _ = (4 * lam) * (g * q) := Int.mul_assoc (4 * lam) g q
    have d3 : 4 * lam * (g * q + a - a * a)
        = 4 * lam * (g * q) + 4 * lam * a - 4 * lam * (a * a) := by
      rw [Int.mul_sub, Int.mul_add]
    rw [d2, d3]
    omega
