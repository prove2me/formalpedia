-- Prove2me | solution 1 for P06_IPSDegreeAuditPITHardness
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T09:14:37.234672+00:00
-- url     : https://prove2.me/submissions/487a5ed3-3685-4297-8e8f-a410320674b8

import Definitions.hex_e7.hex_79.Def_P06_IPSPITWitnessModel

namespace PitAuditDegreeGap

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem liftPayload_totalDegree (A : Payload) :
    (liftPayload A).totalDegree = A.totalDegree := by
  have hinj : Function.Injective (fun n : ℕ => (Sum.inr n : Vars)) := by
    intro a b h
    exact Sum.inr.inj h
  have hle := MvPolynomial.totalDegree_rename_le
    (fun n : ℕ => (Sum.inr n : Vars)) A
  have hge : A.totalDegree ≤ (liftPayload A).totalDegree := by
    classical
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro s hs
    have hm : Finsupp.mapDomain (fun n : ℕ => (Sum.inr n : Vars)) s ∈
        (liftPayload A).support := by
      rw [liftPayload, MvPolynomial.support_rename_of_injective hinj]
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    calc
      (s.sum fun _ e => e) =
          (Finsupp.mapDomain (fun n : ℕ => (Sum.inr n : Vars)) s).sum fun _ e => e := by
            symm
            exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
      _ ≤ (liftPayload A).totalDegree := MvPolynomial.le_totalDegree hm
  exact Nat.le_antisymm hle hge

theorem linear_factor_degreeOf : (y₁ + x).degreeOf (Sum.inl 1) = 1 := by
  have h01 : (Sum.inl (1 : Fin 3) : Vars) ≠ Sum.inl 0 := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 0) (Sum.inl.inj h)
  have hy : y₁.degreeOf (Sum.inl 1) = 1 := by
    change (MvPolynomial.X (Sum.inl (1 : Fin 3))).degreeOf (Sum.inl 1) = 1
    exact MvPolynomial.degreeOf_X_self _
  have hx : x.degreeOf (Sum.inl 1) = 0 := by
    change (MvPolynomial.X (Sum.inl (0 : Fin 3))).degreeOf (Sum.inl 1) = 0
    exact MvPolynomial.degreeOf_X_of_ne h01
  have hlt : x.degreeOf (Sum.inl 1) < y₁.degreeOf (Sum.inl 1) := by
    rw [hx, hy]
    decide
  rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt hlt, hy]

theorem linear_factor_totalDegree : (y₁ + x).totalDegree = 1 := by
  have hlow : 1 ≤ (y₁ + x).totalDegree := by
    rw [← linear_factor_degreeOf]
    exact MvPolynomial.degreeOf_le_totalDegree _ _
  have hupp : (y₁ + x).totalDegree ≤ 1 := by
    calc
      (y₁ + x).totalDegree ≤ max y₁.totalDegree x.totalDegree :=
        MvPolynomial.totalDegree_add _ _
      _ = 1 := by
        rw [show y₁ = MvPolynomial.X (Sum.inl (1 : Fin 3)) from rfl,
          show x = MvPolynomial.X (Sum.inl (0 : Fin 3)) from rfl,
          MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
        simp
  exact Nat.le_antisymm hupp hlow

theorem degree_exact_of_nonzero (A : Payload) (hA : A ≠ 0) :
    (certificate A).totalDegree = A.totalDegree + 2 := by
  have hLift : liftPayload A ≠ 0 := by
    intro h
    apply hA
    exact (MvPolynomial.rename_injective (fun n : ℕ => Sum.inr n)
      (by intro a b h; exact Sum.inr.inj h) h)
  have hy : y₁ ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.degreeOf (Sum.inl 1)) h
    rw [show y₁.degreeOf (Sum.inl 1) = 1 by
      change (MvPolynomial.X (Sum.inl (1 : Fin 3))).degreeOf (Sum.inl 1) = 1
      exact MvPolynomial.degreeOf_X_self _,
      MvPolynomial.degreeOf_zero] at hh
    exact Nat.one_ne_zero hh
  have hfactor : y₁ + x ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.degreeOf (Sum.inl 1)) h
    rw [linear_factor_degreeOf, MvPolynomial.degreeOf_zero] at hh
    exact Nat.one_ne_zero hh
  have hprod :
      (liftPayload A * y₁ * (y₁ + x)).totalDegree =
        (liftPayload A).totalDegree + 1 + 1 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hLift hy) hfactor,
      MvPolynomial.totalDegree_mul_of_isDomain hLift hy,
      show y₁.totalDegree = 1 by
        rw [show y₁ = MvPolynomial.X (Sum.inl (1 : Fin 3)) from rfl,
          MvPolynomial.totalDegree_X],
      linear_factor_totalDegree]
  have hprodBig : 1 < (liftPayload A * y₁ * (y₁ + x)).totalDegree := by
    rw [hprod]
    exact Nat.lt_of_lt_of_le (by decide : 1 < 2)
      (Nat.le_add_left 2 (liftPayload A).totalDegree)
  have hbase : (y₁ + y₂).totalDegree ≤ 1 := by
    calc
      (y₁ + y₂).totalDegree ≤ max y₁.totalDegree y₂.totalDegree :=
        MvPolynomial.totalDegree_add _ _
      _ = 1 := by
        rw [show y₁ = MvPolynomial.X (Sum.inl (1 : Fin 3)) from rfl,
          show y₂ = MvPolynomial.X (Sum.inl (2 : Fin 3)) from rfl,
          MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
        simp
  have hbaseLt : (y₁ + y₂).totalDegree <
      (liftPayload A * y₁ * (y₁ + x)).totalDegree :=
    Nat.lt_of_le_of_lt hbase hprodBig
  have hcert : (certificate A).totalDegree =
      (liftPayload A * y₁ * (y₁ + x)).totalDegree := by
    unfold certificate
    rw [add_comm (y₁ + y₂), MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hbaseLt]
  rw [hcert, hprod, liftPayload_totalDegree]

theorem degree_gap_iff (A : Payload) :
    (certificate A).totalDegree ≤ 1 ↔ A = 0 := by
  constructor
  · intro hdeg
    by_contra hA
    have hLift : liftPayload A ≠ 0 := by
      intro h
      apply hA
      exact (MvPolynomial.rename_injective (fun n : ℕ => Sum.inr n)
        (by intro a b h; exact Sum.inr.inj h) h)
    have hy : y₁ ≠ 0 := by
      intro h
      have hh := congrArg (MvPolynomial.degreeOf (Sum.inl 1)) h
      rw [show y₁.degreeOf (Sum.inl 1) = 1 by
        change (MvPolynomial.X (Sum.inl (1 : Fin 3))).degreeOf (Sum.inl 1) = 1
        exact MvPolynomial.degreeOf_X_self _,
        MvPolynomial.degreeOf_zero] at hh
      exact Nat.one_ne_zero hh
    have hfactor : y₁ + x ≠ 0 := by
      intro h
      have hh := congrArg (MvPolynomial.degreeOf (Sum.inl 1)) h
      rw [linear_factor_degreeOf, MvPolynomial.degreeOf_zero] at hh
      exact Nat.one_ne_zero hh
    have hprod :
        (liftPayload A * y₁ * (y₁ + x)).totalDegree =
          (liftPayload A).totalDegree + 1 + 1 := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hLift hy) hfactor,
        MvPolynomial.totalDegree_mul_of_isDomain hLift hy,
        show y₁.totalDegree = 1 by
          rw [show y₁ = MvPolynomial.X (Sum.inl (1 : Fin 3)) from rfl,
            MvPolynomial.totalDegree_X],
        linear_factor_totalDegree]
    have hprodBig : 1 < (liftPayload A * y₁ * (y₁ + x)).totalDegree := by
      rw [hprod]
      exact Nat.lt_of_lt_of_le (by decide : 1 < 2)
        (Nat.le_add_left 2 (liftPayload A).totalDegree)
    have hbase : (y₁ + y₂).totalDegree ≤ 1 := by
      calc
        (y₁ + y₂).totalDegree ≤ max y₁.totalDegree y₂.totalDegree :=
          MvPolynomial.totalDegree_add _ _
        _ = 1 := by
          rw [show y₁ = MvPolynomial.X (Sum.inl (1 : Fin 3)) from rfl,
            show y₂ = MvPolynomial.X (Sum.inl (2 : Fin 3)) from rfl,
            MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
          simp
    have hbaseLt : (y₁ + y₂).totalDegree <
        (liftPayload A * y₁ * (y₁ + x)).totalDegree :=
      Nat.lt_of_le_of_lt hbase hprodBig
    have hcert : (certificate A).totalDegree =
        (liftPayload A * y₁ * (y₁ + x)).totalDegree := by
      unfold certificate
      rw [add_comm (y₁ + y₂), MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hbaseLt]
    rw [hcert] at hdeg
    exact (not_le_of_gt hprodBig) hdeg
  · intro hA
    subst A
    have hbase : (y₁ + y₂).totalDegree ≤ 1 := by
      calc
        (y₁ + y₂).totalDegree ≤ max y₁.totalDegree y₂.totalDegree :=
          MvPolynomial.totalDegree_add _ _
        _ = 1 := by
          rw [show y₁ = MvPolynomial.X (Sum.inl (1 : Fin 3)) from rfl,
            show y₂ = MvPolynomial.X (Sum.inl (2 : Fin 3)) from rfl,
            MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
          simp
    change (y₁ + y₂ + liftPayload 0 * y₁ * (y₁ + x)).totalDegree ≤ 1
    simpa only [liftPayload, MvPolynomial.rename_zero, zero_mul, add_zero] using hbase

theorem zero_assignment_preserves_x :
    zeroAssignment (Sum.inl 0) = x := by
  simp [zeroAssignment]

theorem zero_assignment_preserves_payload (n : ℕ) :
    zeroAssignment (Sum.inr n) = MvPolynomial.X (Sum.inr n) := by
  simp [zeroAssignment]

theorem native_assignment_preserves_x :
    nativeAssignment (Sum.inl 0) = x := by
  simp [nativeAssignment]

theorem native_assignment_preserves_payload (n : ℕ) :
    nativeAssignment (Sum.inr n) = MvPolynomial.X (Sum.inr n) := by
  simp [nativeAssignment]

theorem zero_replay_identity (A : Payload) : zeroReplay A = 0 := by
  simp [zeroReplay, substitute, certificate, zeroAssignment, x, y₁, y₂]

theorem native_replay_identity (A : Payload) : nativeReplay A = 1 := by
  have hxx : x + x = 0 := by
    classical
    ext d
    by_cases hd : Finsupp.single (Sum.inl (0 : Fin 3)) 1 = d
    · simp [x, MvPolynomial.coeff_X, hd, show (1 : Coeff) + 1 = 0 by decide]
    · simp [x, MvPolynomial.coeff_X, hd]
  have hxx' : (MvPolynomial.X (Sum.inl (0 : Fin 3)) : R) +
      MvPolynomial.X (Sum.inl (0 : Fin 3)) = 0 := by
    simpa [x] using hxx
  have hlin : x + (1 + x) = 1 := by
    rw [add_comm 1 x, ← add_assoc, hxx, zero_add]
  have hlin' : (MvPolynomial.X (Sum.inl (0 : Fin 3)) : R) +
      (1 + MvPolynomial.X (Sum.inl (0 : Fin 3))) = 1 := by
    simpa [x] using hlin
  simp [nativeReplay, substitute, certificate, nativeAssignment, x, y₁, y₂, hxx', hlin']

theorem IPS_PIT_degree_root (A : Payload) :
    zeroReplay A = 0 ∧
      nativeReplay A = 1 ∧
      ((certificate A).totalDegree ≤ 1 ↔ A = 0) ∧
      (A ≠ 0 → (certificate A).totalDegree = A.totalDegree + 2) := by
  exact ⟨zero_replay_identity A, native_replay_identity A, degree_gap_iff A,
    degree_exact_of_nonzero A⟩

end PitAuditDegreeGap

theorem solution (A : PitAuditDegreeGap.Payload) :
    PitAuditDegreeGap.zeroReplay A = 0 ∧
      PitAuditDegreeGap.nativeReplay A = 1 ∧
      ((PitAuditDegreeGap.certificate A).totalDegree ≤ 1 ↔ A = 0) ∧
      (A ≠ 0 → (PitAuditDegreeGap.certificate A).totalDegree = A.totalDegree + 2) := by
  exact PitAuditDegreeGap.IPS_PIT_degree_root A

#print axioms solution
