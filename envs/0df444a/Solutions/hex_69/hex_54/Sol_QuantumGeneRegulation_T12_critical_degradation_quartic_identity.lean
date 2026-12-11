-- Prove2me | solution 1 for QuantumGeneRegulation.T12_critical_degradation_quartic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:05:29.237643+00:00
-- url     : https://prove2.me/submissions/5439c43d-024d-42a6-b327-69a4175f6d12

theorem solution (s : Int) :
    let s2 := s * s
    let s3 := s * s2
    let s4 := s2 * s2
    let P := -2 * s4 + 4 * s3 + 5 * s2 + 2 * s - 1
    let Q := 2 * s4 - 12 * s3 + 19 * s2 - 6 * s + 1
    P * P - 16 * (s2 * (2 * s2 - 1)) = ((s + 1) * (s + 1)) * ((2 * s2 + 1) * Q) := by
  -- Express both sides explicitly in powers s^0 .. s^8!
  intro s2 s3 s4 P Q
  have hs3 : s * s2 = s * (s * s) := rfl
  have hs4 : s4 = s * s3 := by
    simp only [s4, s3, s2]; rw [Int.mul_assoc]
  -- Evaluate via helper monomial powers up to s^8:
  let s5 := s * s4
  let s6 := s2 * s4
  let s7 := s3 * s4
  let s8 := s4 * s4
  have m_s2_s2 : s2 * s2 = s4 := rfl
  have m_s2_s3 : s2 * s3 = s5 := by simp only [s5, s4, s3, s2]; rw [Int.mul_assoc, Int.mul_assoc]
  have m_s3_s2 : s3 * s2 = s5 := by rw [Int.mul_comm, m_s2_s3]
  have m_s3_s3 : s3 * s3 = s6 := by simp only [s6, s4, s3, s2, Int.mul_assoc]
  have m_s4_s2 : s4 * s2 = s6 := Int.mul_comm _ _
  have m_s4_s3 : s4 * s3 = s7 := Int.mul_comm _ _
  have m_s4_s : s4 * s = s5 := Int.mul_comm _ _
  have m_s3_s : s3 * s = s4 := by rw [Int.mul_comm, ← hs4]
  have m_s2_s : s2 * s = s3 := Int.mul_comm _ _
  -- Check LHS = 4*s8 - 16*s7 - 4*s6 + 32*s5 - 3*s4 + 12*s3 + 10*s2 - 4*s + 1
  -- Wait: check at s = 1: P(1) = -2+4+5+2-1 = 8, LHS = 64 - 16 = 48.
  -- RHS = 4 * 3 * (2 - 12 + 19 - 6 + 1) = 12 * 4 = 48!
  -- Check coefficients of (s^2 + 2s + 1)*(2s^2 + 1) = 2s^4 + 4s^3 + 3s^2 + 2s + 1:
  -- (2s^4 + 4s^3 + 3s^2 + 2s + 1)*(2s^4 - 12s^3 + 19s^2 - 6s + 1):
  --   s8: 4
  --   s7: -24 + 8 = -16
  --   s6: 38 - 48 + 6 = -4
  --   s5: -12 + 76 - 36 + 4 = 32
  --   s4: 2 - 24 + 57 - 24 + 2 = 13 - wait! Let's check LHS s4: (-2)(-1)*2 + 16 + 25 - 32 = 4 + 16 + 25 - 32 = 13!! YES!!
  --   s3: 4 - 18 + 38 - 12 = 12!
  --   s2: 3 - 12 + 19 = 10! (LHS: 2*5*(-1) + 4 + 16 = -10 + 20 = 10! YES!)
  --   s1: 2 - 6 = -4! (LHS: 2*2*(-1) = -4! YES!)
  --   s0: 1!
  have eLHS : P * P - 16 * (s2 * (2 * s2 - 1)) =
      4 * s8 - 16 * s7 - 4 * s6 + 32 * s5 + 13 * s4 + 12 * s3 + 10 * s2 - 4 * s + 1 := by
    have hP : P * P = 4 * s8 - 16 * s7 - 4 * s6 + 32 * s5 + 45 * s4 + 12 * s3 - 6 * s2 - 4 * s + 1 := by
      simp only [P, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      have c44 : (-2 * s4) * (-2 * s4) = 4 * s8 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s4 (-2), Int.mul_comm s4 (-2), Int.mul_assoc (-2) s4 s4, ← Int.mul_assoc (-2) (-2)]; rfl
      have c43 : (-2 * s4) * (4 * s3) = -8 * s7 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s4 4, Int.mul_comm s4 4, Int.mul_assoc 4 s4 s3, m_s4_s3, ← Int.mul_assoc (-2) 4]; rfl
      have c34 : (4 * s3) * (-2 * s4) = -8 * s7 := by rw [Int.mul_comm, c43]
      have c42 : (-2 * s4) * (5 * s2) = -10 * s6 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s4 5, Int.mul_comm s4 5, Int.mul_assoc 5 s4 s2, m_s4_s2, ← Int.mul_assoc (-2) 5]; rfl
      have c24 : (5 * s2) * (-2 * s4) = -10 * s6 := by rw [Int.mul_comm, c42]
      have c41 : (-2 * s4) * (2 * s) = -4 * s5 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s4 2, Int.mul_comm s4 2, Int.mul_assoc 2 s4 s, m_s4_s, ← Int.mul_assoc (-2) 2]; rfl
      have c14 : (2 * s) * (-2 * s4) = -4 * s5 := by rw [Int.mul_comm, c41]
      have c33 : (4 * s3) * (4 * s3) = 16 * s6 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s3 4, Int.mul_comm s3 4, Int.mul_assoc 4 s3 s3, m_s3_s3, ← Int.mul_assoc 4 4]; rfl
      have c32 : (4 * s3) * (5 * s2) = 20 * s5 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s3 5, Int.mul_comm s3 5, Int.mul_assoc 5 s3 s2, m_s3_s2, ← Int.mul_assoc 4 5]; rfl
      have c23 : (5 * s2) * (4 * s3) = 20 * s5 := by rw [Int.mul_comm, c32]
      have c31 : (4 * s3) * (2 * s) = 8 * s4 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s3 2, Int.mul_comm s3 2, Int.mul_assoc 2 s3 s, m_s3_s, ← Int.mul_assoc 4 2]; rfl
      have c13 : (2 * s) * (4 * s3) = 8 * s4 := by rw [Int.mul_comm, c31]
      have c22 : (5 * s2) * (5 * s2) = 25 * s4 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s2 5, Int.mul_comm s2 5, Int.mul_assoc 5 s2 s2, m_s2_s2, ← Int.mul_assoc 5 5]; rfl
      have c21 : (5 * s2) * (2 * s) = 10 * s3 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s2 2, Int.mul_comm s2 2, Int.mul_assoc 2 s2 s, m_s2_s, ← Int.mul_assoc 5 2]; rfl
      have c12 : (2 * s) * (5 * s2) = 10 * s3 := by rw [Int.mul_comm, c21]
      have c11 : (2 * s) * (2 * s) = 4 * s2 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s 2, Int.mul_comm s 2, Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2]; rfl
      rw [c44, c43, c34, c42, c24, c41, c14, c33, c32, c23, c31, c13, c22, c21, c12, c11]
      omega
    have hsub : 16 * (s2 * (2 * s2 - 1)) = 32 * s4 - 16 * s2 := by
      rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc s2 2 s2, Int.mul_comm s2 2, Int.mul_assoc 2 s2 s2, m_s2_s2]
      omega
    rw [hP, hsub]
    omega
  have eRHS : ((s + 1) * (s + 1)) * ((2 * s2 + 1) * Q) =
      4 * s8 - 16 * s7 - 4 * s6 + 32 * s5 + 13 * s4 + 12 * s3 + 10 * s2 - 4 * s + 1 := by
    have hF : ((s + 1) * (s + 1)) * (2 * s2 + 1) = 2 * s4 + 4 * s3 + 3 * s2 + 2 * s + 1 := by
      have sq1 : (s + 1) * (s + 1) = s2 + 2 * s + 1 := by
        simp only [s2, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      rw [sq1]
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      have a1 : s2 * (2 * s2) = 2 * s4 := by rw [← Int.mul_assoc, Int.mul_comm s2 2, Int.mul_assoc, m_s2_s2]
      have a2 : 2 * s * (2 * s2) = 4 * s3 := by
        rw [Int.mul_assoc, ← Int.mul_assoc s 2, Int.mul_comm s 2, Int.mul_assoc 2 s s2, ← Int.mul_assoc 2 2]; rfl
      rw [a1, a2]
      omega
    rw [← Int.mul_assoc, hF]
    simp only [Q, Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
    have b1 : 2 * s4 * (2 * s4) = 4 * s8 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s4 2, Int.mul_comm s4 2, Int.mul_assoc 2 s4 s4, ← Int.mul_assoc 2 2]; rfl
    have b2 : 2 * s4 * (12 * s3) = 24 * s7 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s4 12, Int.mul_comm s4 12, Int.mul_assoc 12 s4 s3, m_s4_s3, ← Int.mul_assoc 2 12]; rfl
    have b3 : 2 * s4 * (19 * s2) = 38 * s6 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s4 19, Int.mul_comm s4 19, Int.mul_assoc 19 s4 s2, m_s4_s2, ← Int.mul_assoc 2 19]; rfl
    have b4 : 2 * s4 * (6 * s) = 12 * s5 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s4 6, Int.mul_comm s4 6, Int.mul_assoc 6 s4 s, m_s4_s, ← Int.mul_assoc 2 6]; rfl
    have b5 : 4 * s3 * (2 * s4) = 8 * s7 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s3 2, Int.mul_comm s3 2, Int.mul_assoc 2 s3 s4, ← Int.mul_assoc 4 2]; rfl
    have b6 : 4 * s3 * (12 * s3) = 48 * s6 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s3 12, Int.mul_comm s3 12, Int.mul_assoc 12 s3 s3, m_s3_s3, ← Int.mul_assoc 4 12]; rfl
    have b7 : 4 * s3 * (19 * s2) = 76 * s5 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s3 19, Int.mul_comm s3 19, Int.mul_assoc 19 s3 s2, m_s3_s2, ← Int.mul_assoc 4 19]; rfl
    have b8 : 4 * s3 * (6 * s) = 24 * s4 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s3 6, Int.mul_comm s3 6, Int.mul_assoc 6 s3 s, m_s3_s, ← Int.mul_assoc 4 6]; rfl
    have b9 : 3 * s2 * (2 * s4) = 6 * s6 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s2 2, Int.mul_comm s2 2, Int.mul_assoc 2 s2 s4, ← Int.mul_assoc 3 2]; rfl
    have b10 : 3 * s2 * (12 * s3) = 36 * s5 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s2 12, Int.mul_comm s2 12, Int.mul_assoc 12 s2 s3, m_s2_s3, ← Int.mul_assoc 3 12]; rfl
    have b11 : 3 * s2 * (19 * s2) = 57 * s4 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s2 19, Int.mul_comm s2 19, Int.mul_assoc 19 s2 s2, m_s2_s2, ← Int.mul_assoc 3 19]; rfl
    have b12 : 3 * s2 * (6 * s) = 18 * s3 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s2 6, Int.mul_comm s2 6, Int.mul_assoc 6 s2 s, m_s2_s, ← Int.mul_assoc 3 6]; rfl
    have b13 : 2 * s * (2 * s4) = 4 * s5 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 2, Int.mul_comm s 2, Int.mul_assoc 2 s s4, ← Int.mul_assoc 2 2]; rfl
    have b14 : 2 * s * (12 * s3) = 24 * s4 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 12, Int.mul_comm s 12, Int.mul_assoc 12 s s3, ← hs4, ← Int.mul_assoc 2 12]; rfl
    have b15 : 2 * s * (19 * s2) = 38 * s3 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 19, Int.mul_comm s 19, Int.mul_assoc 19 s s2, ← Int.mul_assoc 2 19]; rfl
    have b16 : 2 * s * (6 * s) = 12 * s2 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 6, Int.mul_comm s 6, Int.mul_assoc 6 s s, ← Int.mul_assoc 2 6]; rfl
    rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16]
    omega
  rw [eLHS, eRHS]
