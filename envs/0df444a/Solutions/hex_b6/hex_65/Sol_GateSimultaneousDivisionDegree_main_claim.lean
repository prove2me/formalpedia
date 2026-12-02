-- Prove2me | solution 1 for GateSimultaneousDivisionDegree.main_claim
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T09:25:10.35751+00:00
-- url     : https://prove2.me/submissions/f44c884a-53a5-4de5-bd22-b88f4a0fb4df

import Definitions.hex_37.hex_3b.Def_GateSimultaneousDivisionDegree

-- Source module: Partial
namespace GateSimultaneousDivisionDegree

private def oneConstantCircuit : Circuit 0 0 :=
  ⟨#[.constant 0], 0⟩

theorem oneConstantCircuit_isTopological : oneConstantCircuit.IsTopological := by
  constructor
  · decide
  · intro j hj
    have hj0 : j = 0 := by simpa [oneConstantCircuit] using hj
    subst j
    simp [oneConstantCircuit, Gate.refsBefore]

theorem oneConstantCircuit_gate_invariant :
    GateDataInvariant (n := 0) (m := 0) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
      ((oneConstantCircuit.gateData (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).getD 0 zeroGateData) := by
  simp [GateDataInvariant, oneConstantCircuit, Circuit.gateData, gateDataAt,
    zeroGateData]

def QuotientIdentity {n m : ℕ} (b : Fin m → InputPoly n)
    (d : GateData n m) : Prop :=
  d.shifted + d.original = ∑ i : Fin m, liftInputPoly (b i) * d.quotients i

def QuotientsVanishWhenInactive {n m : ℕ} (b q : Fin m → InputPoly n)
    (d : GateData n m) : Prop :=
  ∀ i : Fin m, perturbation b q i = 0 → d.quotients i = 0

theorem gateData_add_quotientIdentity {n m : ℕ}
    (b : Fin m → InputPoly n) (u v : GateData n m)
    (hu : QuotientIdentity b u) (hv : QuotientIdentity b v) :
    QuotientIdentity b
      ⟨u.original + v.original, u.shifted + v.shifted,
        fun i => u.quotients i + v.quotients i, max u.degree v.degree⟩ := by
  unfold QuotientIdentity at *
  change (u.shifted + v.shifted) + (u.original + v.original) =
    ∑ i : Fin m, liftInputPoly (b i) * (u.quotients i + v.quotients i)
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← hu, ← hv]
  ac_rfl

theorem gateData_add_inactiveQuotients {n m : ℕ}
    (b q : Fin m → InputPoly n) (u v : GateData n m)
    (hu : QuotientsVanishWhenInactive b q u)
    (hv : QuotientsVanishWhenInactive b q v) :
    QuotientsVanishWhenInactive b q
      ⟨u.original + v.original, u.shifted + v.shifted,
        fun i => u.quotients i + v.quotients i, max u.degree v.degree⟩ := by
  intro i hi
  simp [hu i hi, hv i hi]

theorem gateData_mul_quotientIdentity {n m : ℕ}
    (b : Fin m → InputPoly n) (u v : GateData n m)
    (hu : QuotientIdentity b u) (hv : QuotientIdentity b v) :
    QuotientIdentity b
      ⟨u.original * v.original, u.shifted * v.shifted,
        fun i => u.shifted * v.quotients i + v.original * u.quotients i,
        u.degree + v.degree⟩ := by
  unfold QuotientIdentity at *
  change u.shifted * v.shifted + u.original * v.original =
    ∑ i : Fin m, liftInputPoly (b i) *
      (u.shifted * v.quotients i + v.original * u.quotients i)
  have hsum :
      (∑ i : Fin m, liftInputPoly (b i) *
          (u.shifted * v.quotients i + v.original * u.quotients i)) =
        u.shifted * (∑ i : Fin m, liftInputPoly (b i) * v.quotients i) +
          v.original * (∑ i : Fin m, liftInputPoly (b i) * u.quotients i) := by
    calc
      _ = ∑ i : Fin m,
          (u.shifted * (liftInputPoly (b i) * v.quotients i) +
            v.original * (liftInputPoly (b i) * u.quotients i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i : Fin m, u.shifted *
            (liftInputPoly (b i) * v.quotients i)) +
          (∑ i : Fin m, v.original *
            (liftInputPoly (b i) * u.quotients i)) := by
            rw [Finset.sum_add_distrib]
      _ = _ := by rw [Finset.mul_sum, Finset.mul_sum]
  calc
    _ = u.shifted * (v.shifted + v.original) +
        v.original * (u.shifted + u.original) := by
          have hc : (2 : F2) = 0 := by decide
          have h2 : (2 : Poly n m) = 0 := by
            change MvPolynomial.C (2 : F2) = 0
            rw [hc, map_zero]
          ring_nf
          rw [h2]
          simp
    _ = _ := by rw [hv, hu, hsum]

theorem gateData_mul_inactiveQuotients {n m : ℕ}
    (b q : Fin m → InputPoly n) (u v : GateData n m)
    (hu : QuotientsVanishWhenInactive b q u)
    (hv : QuotientsVanishWhenInactive b q v) :
    QuotientsVanishWhenInactive b q
      ⟨u.original * v.original, u.shifted * v.shifted,
        fun i => u.shifted * v.quotients i + v.original * u.quotients i,
        u.degree + v.degree⟩ := by
  intro i hi
  simp [hu i hi, hv i hi]

theorem gateDataAt_add_algebraic {n m : ℕ}
    (b q : Fin m → InputPoly n) (values : Array (GateData n m))
    (l r : ℕ)
    (hl : QuotientIdentity b (values.getD l zeroGateData))
    (hr : QuotientIdentity b (values.getD r zeroGateData))
    (hlz : QuotientsVanishWhenInactive b q (values.getD l zeroGateData))
    (hrz : QuotientsVanishWhenInactive b q (values.getD r zeroGateData)) :
    QuotientIdentity b (gateDataAt b q values (.add l r)) ∧
      QuotientsVanishWhenInactive b q (gateDataAt b q values (.add l r)) := by
  constructor
  · simpa [gateDataAt] using
      gateData_add_quotientIdentity b (values.getD l zeroGateData)
        (values.getD r zeroGateData) hl hr
  · simpa [gateDataAt] using
      gateData_add_inactiveQuotients b q (values.getD l zeroGateData)
        (values.getD r zeroGateData) hlz hrz

theorem gateDataAt_mul_algebraic {n m : ℕ}
    (b q : Fin m → InputPoly n) (values : Array (GateData n m))
    (l r : ℕ)
    (hl : QuotientIdentity b (values.getD l zeroGateData))
    (hr : QuotientIdentity b (values.getD r zeroGateData))
    (hlz : QuotientsVanishWhenInactive b q (values.getD l zeroGateData))
    (hrz : QuotientsVanishWhenInactive b q (values.getD r zeroGateData)) :
    QuotientIdentity b (gateDataAt b q values (.mul l r)) ∧
      QuotientsVanishWhenInactive b q (gateDataAt b q values (.mul l r)) := by
  constructor
  · simpa [gateDataAt] using
      gateData_mul_quotientIdentity b (values.getD l zeroGateData)
        (values.getD r zeroGateData) hl hr
  · simpa [gateDataAt] using
      gateData_mul_inactiveQuotients b q (values.getD l zeroGateData)
        (values.getD r zeroGateData) hlz hrz

open scoped Pointwise
def weightedExponent {n m : ℕ} (w : Var n m → ℕ) (e : Var n m →₀ ℕ) : ℕ :=
  e.sum fun v k => k * w v

theorem weightedExponent_add {n m : ℕ} (w : Var n m → ℕ)
    (e f : Var n m →₀ ℕ) :
    weightedExponent w (e + f) = weightedExponent w e + weightedExponent w f := by
  unfold weightedExponent
  rw [Finsupp.sum_add_index']
  · simp
  · intro v a b
    simp [add_mul]

theorem weightedDegree_mono {n m : ℕ} (w : Var n m → ℕ)
    (p : Poly n m) {d e : ℕ} (h : d ≤ e)
    (hp : HasWeightedDegreeAtMost w p d) : HasWeightedDegreeAtMost w p e := by
  intro a ha
  exact le_trans (hp a ha) h

theorem weightedDegree_add {n m : ℕ} (w : Var n m → ℕ)
    (p q : Poly n m) {d e : ℕ}
    (hp : HasWeightedDegreeAtMost w p d)
    (hq : HasWeightedDegreeAtMost w q e) :
    HasWeightedDegreeAtMost w (p + q) (max d e) := by
  classical
  intro a ha
  have hmem : a ∈ p.support ∪ q.support := MvPolynomial.support_add ha
  rcases Finset.mem_union.mp hmem with hp' | hq'
  · exact le_trans (hp a hp') (Nat.le_max_left _ _)
  · exact le_trans (hq a hq') (Nat.le_max_right _ _)

theorem weightedDegree_mul {n m : ℕ} (w : Var n m → ℕ)
    (p q : Poly n m) {d e : ℕ}
    (hp : HasWeightedDegreeAtMost w p d)
    (hq : HasWeightedDegreeAtMost w q e) :
    HasWeightedDegreeAtMost w (p * q) (d + e) := by
  classical
  intro a ha
  have hmem : a ∈ p.support + q.support := MvPolynomial.support_mul p q ha
  rcases Finset.mem_add.mp hmem with ⟨x, hx, y, hy, hxy⟩
  change weightedExponent w a ≤ d + e
  rw [← hxy, weightedExponent_add]
  exact Nat.add_le_add (hp x hx) (hq y hy)

def GateDataDegreeInvariant {n m : ℕ} (b q : Fin m → InputPoly n)
    (d : GateData n m) : Prop :=
  HasWeightedDegreeAtMost (variableWeight b q) d.original d.degree ∧
  HasWeightedDegreeAtMost (variableWeight b q) d.shifted d.degree ∧
  ∀ i : Fin m,
    HasWeightedDegreeAtMost (variableWeight b q)
      (liftInputPoly (b i) * d.quotients i) d.degree

theorem gateData_add_degree {n m : ℕ} (b q : Fin m → InputPoly n)
    (u v : GateData n m)
    (hu : GateDataDegreeInvariant b q u)
    (hv : GateDataDegreeInvariant b q v) :
    GateDataDegreeInvariant b q
      ⟨u.original + v.original, u.shifted + v.shifted,
        fun i => u.quotients i + v.quotients i, max u.degree v.degree⟩ := by
  refine ⟨weightedDegree_add _ _ _ hu.1 hv.1,
    weightedDegree_add _ _ _ hu.2.1 hv.2.1, ?_⟩
  intro i
  simpa only [map_mul, mul_add] using
    weightedDegree_add (variableWeight b q)
      (liftInputPoly (b i) * u.quotients i)
      (liftInputPoly (b i) * v.quotients i)
      (hu.2.2 i) (hv.2.2 i)

theorem gateData_mul_degree {n m : ℕ} (b q : Fin m → InputPoly n)
    (u v : GateData n m)
    (hu : GateDataDegreeInvariant b q u)
    (hv : GateDataDegreeInvariant b q v) :
    GateDataDegreeInvariant b q
      ⟨u.original * v.original, u.shifted * v.shifted,
        fun i => u.shifted * v.quotients i + v.original * u.quotients i,
        u.degree + v.degree⟩ := by
  refine ⟨weightedDegree_mul _ _ _ hu.1 hv.1,
    weightedDegree_mul _ _ _ hu.2.1 hv.2.1, ?_⟩
  intro i
  have hleft := weightedDegree_mul (variableWeight b q)
    u.shifted (liftInputPoly (b i) * v.quotients i) hu.2.1 (hv.2.2 i)
  have hright := weightedDegree_mul (variableWeight b q)
    v.original (liftInputPoly (b i) * u.quotients i) hv.1 (hu.2.2 i)
  have hsum := weightedDegree_add (variableWeight b q)
    (u.shifted * (liftInputPoly (b i) * v.quotients i))
    (v.original * (liftInputPoly (b i) * u.quotients i))
    hleft hright
  have heq :
      liftInputPoly (b i) *
          (u.shifted * v.quotients i + v.original * u.quotients i) =
        u.shifted * (liftInputPoly (b i) * v.quotients i) +
          v.original * (liftInputPoly (b i) * u.quotients i) := by
    ring
  rw [heq]
  simpa [Nat.add_comm] using hsum

theorem weightedExponent_mapDomain_input {n m : ℕ} (b q : Fin m → InputPoly n)
    (e : Fin n →₀ ℕ) :
    weightedExponent (variableWeight b q) (Finsupp.mapDomain Var.input e) =
      e.sum fun _ k => k := by
  classical
  induction e using Finsupp.induction with
  | zero => simp [weightedExponent]
  | single_add i k f _ _ ih =>
      rw [Finsupp.mapDomain_add, weightedExponent_add, ih]
      simp [weightedExponent, variableWeight, Finsupp.mapDomain_single,
        Finsupp.sum_add_index']

theorem liftInputPoly_weightedDegree {n m : ℕ}
    (b q : Fin m → InputPoly n) (p : InputPoly n) :
    HasWeightedDegreeAtMost (variableWeight b q)
      (liftInputPoly (n := n) (m := m) p)
      (liftInputPoly (n := n) (m := m) p).totalDegree := by
  have hi : Function.Injective (fun i : Fin n => Var.input (m := m) i) := by
    intro i j h
    cases h
    rfl
  have hrename :
      liftInputPoly (n := n) (m := m) p =
        MvPolynomial.rename (fun i : Fin n => Var.input (m := m) i) p := by
    calc
      liftInputPoly (n := n) (m := m) p =
          MvPolynomial.eval₂ MvPolynomial.C
            (fun i => MvPolynomial.X (Var.input (m := m) i)) p := rfl
      _ = MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X
          (MvPolynomial.rename (fun i : Fin n => Var.input (m := m) i) p) := by
        rw [MvPolynomial.eval₂_rename]
        rfl
      _ = _ := by simp
  intro e he
  change weightedExponent (variableWeight b q) e ≤ (liftInputPoly p).totalDegree
  rw [hrename, MvPolynomial.support_rename_of_injective hi] at he
  rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
  have hout :
      Finsupp.mapDomain (fun i : Fin n => Var.input (m := m) i) d ∈
        (liftInputPoly p).support := by
    rw [hrename, MvPolynomial.support_rename_of_injective hi]
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  have hsum :
      (Finsupp.mapDomain (fun i : Fin n => Var.input (m := m) i) d).sum
          (fun _ k => k) = d.sum fun _ k => k :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  have hdegree :
      d.sum (fun _ k => k) ≤
        (liftInputPoly (n := n) (m := m) p).totalDegree := by
    have h := MvPolynomial.le_totalDegree hout
    rw [hsum] at h
    exact h
  rw [weightedExponent_mapDomain_input b q d]
  exact hdegree

theorem poly_add_self_eq_zero {n m : ℕ} (p : Poly n m) : p + p = 0 := by
  have h2 : (2 : Poly n m) = 0 := by
    have hc : (2 : F2) = 0 := by decide
    change MvPolynomial.C (2 : F2) = 0
    rw [hc, map_zero]
  calc
    p + p = (2 : Poly n m) * p := by ring
    _ = 0 := by rw [h2]; simp

theorem weightedDegree_zero {n m : ℕ} (w : Var n m → ℕ) (d : ℕ) :
    HasWeightedDegreeAtMost w (0 : Poly n m) d := by
  simp [HasWeightedDegreeAtMost]

theorem weightedDegree_X {n m : ℕ} (w : Var n m → ℕ) (v : Var n m)
    {d : ℕ} (h : w v ≤ d) :
    HasWeightedDegreeAtMost w (MvPolynomial.X v) d := by
  intro e he
  rw [MvPolynomial.support_X] at he
  simp only [Finset.mem_singleton] at he
  subst e
  simpa [weightedExponent] using h

theorem weightedDegree_C {n m : ℕ} (w : Var n m → ℕ) (c : F2) :
    HasWeightedDegreeAtMost w (MvPolynomial.C c : Poly n m) 0 := by
  classical
  by_cases hc : c = 0
  · simp [HasWeightedDegreeAtMost, hc]
  · intro e he
    rw [MvPolynomial.support_C, if_neg hc] at he
    simp only [Finset.mem_singleton] at he
    subst e
    simp [weightedExponent]
theorem certificateGate_degreeInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (i : Fin m) :
    GateDataDegreeInvariant b q
      (gateDataAt b q #[] (.variable (.certificate i))) := by
  let δ := perturbation b q i
  have hδ : δ = liftInputPoly (b i * q i) := rfl
  have hδdegree :
      HasWeightedDegreeAtMost (variableWeight b q) δ
        (certificateWeight b q i) := by
    rw [hδ]
    exact weightedDegree_mono _ _ (Nat.le_max_right _ _)
      (liftInputPoly_weightedDegree b q (b i * q i))
  have hydegree :=
    weightedDegree_X (variableWeight b q) (.certificate i) (le_rfl)
  refine ⟨hydegree, ?_, ?_⟩
  · simpa [gateDataAt, δ, variableWeight] using
      weightedDegree_add (variableWeight b q)
        (MvPolynomial.X (Var.certificate i)) δ hydegree hδdegree
  · intro j
    by_cases hδzero : perturbation b q i = 0
    · have hzero : HasWeightedDegreeAtMost (variableWeight b q) 0
          (certificateWeight b q i) := by
        simp [HasWeightedDegreeAtMost]
      simpa [gateDataAt, δ, hδzero] using hzero
    · by_cases hji : j = i
      · subst j
        have hprod :
            liftInputPoly (b i) * liftInputPoly (q i) = δ := by
          simp [δ, perturbation, liftInputPoly, map_mul]
        simpa [gateDataAt, δ, hδzero, hprod] using hδdegree
      · have hzero : HasWeightedDegreeAtMost (variableWeight b q) 0
            (certificateWeight b q i) := by
          simp [HasWeightedDegreeAtMost]
        simpa [gateDataAt, δ, hδzero, hji] using hzero

theorem certificateGate_quotientIdentity {n m : ℕ}
    (b q : Fin m → InputPoly n) (i : Fin m) :
    QuotientIdentity b (gateDataAt b q #[] (.variable (.certificate i))) := by
  classical
  let δ := perturbation b q i
  by_cases hδ : δ = 0
  · simp [QuotientIdentity, gateDataAt, δ, hδ, poly_add_self_eq_zero]
  · have hsum :
        (∑ j : Fin m,
          liftInputPoly (n := n) (m := m) (b j) *
            (if δ = 0 then 0 else if j = i then
              liftInputPoly (n := n) (m := m) (q i) else 0)) =
          liftInputPoly (n := n) (m := m) (b i) *
            liftInputPoly (n := n) (m := m) (q i) := by
      simp_rw [if_neg hδ]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hmul :
        liftInputPoly (n := n) (m := m) (b i) *
            liftInputPoly (n := n) (m := m) (q i) = δ := by
      simp [δ, perturbation, liftInputPoly, map_mul]
    unfold QuotientIdentity
    change
      (MvPolynomial.X (Var.certificate i) + δ) +
          MvPolynomial.X (Var.certificate i) =
        ∑ j : Fin m,
          liftInputPoly (b j) *
            (if δ = 0 then 0 else if j = i then liftInputPoly (q i) else 0)
    rw [hsum, hmul]
    have h2 : (2 : Poly n m) = 0 := by
      have hc : (2 : F2) = 0 := by decide
      change MvPolynomial.C (2 : F2) = 0
      rw [hc, map_zero]
    ring_nf
    rw [h2]
    simp

theorem gateDataInvariant_of_components {n m : ℕ}
    (b q : Fin m → InputPoly n) (d : GateData n m)
    (hid : QuotientIdentity b d)
    (hinactive : QuotientsVanishWhenInactive b q d)
    (hdegree : GateDataDegreeInvariant b q d) :
    GateDataInvariant b q d :=
  ⟨hid, fun i => ⟨hinactive i, hdegree.2.2 i⟩⟩

theorem certificateGate_inactive {n m : ℕ}
    (b q : Fin m → InputPoly n) (i j : Fin m)
    (hδ : perturbation b q i = 0) :
    (gateDataAt b q #[] (.variable (.certificate i))).quotients j = 0 := by
  simp [gateDataAt, hδ]

theorem certificateGate_fullInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (i : Fin m) :
    GateDataInvariant b q (gateDataAt b q #[] (.variable (.certificate i))) := by
  apply gateDataInvariant_of_components
  · exact certificateGate_quotientIdentity b q i
  · intro j hj
    by_cases hji : j = i
    · subst j
      exact certificateGate_inactive b q i i hj
    · simp [gateDataAt, hji]
  · exact certificateGate_degreeInvariant b q i


theorem inputGate_degreeInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (i : Fin n) :
    GateDataDegreeInvariant b q (gateDataAt b q #[] (.variable (.input i))) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [gateDataAt] using
      weightedDegree_X (variableWeight b q) (.input i) (by simp [variableWeight])
  · simpa [gateDataAt] using
      weightedDegree_X (variableWeight b q) (.input i) (by simp [variableWeight])
  · intro j
    simpa [gateDataAt] using weightedDegree_zero (variableWeight b q) 1

theorem constantGate_degreeInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (c : F2) :
    GateDataDegreeInvariant b q (gateDataAt b q #[] (.constant c)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact weightedDegree_C (variableWeight b q) c
  · exact weightedDegree_C (variableWeight b q) c
  · intro j
    simpa [gateDataAt] using weightedDegree_zero (variableWeight b q) 0

theorem inputGate_fullInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (i : Fin n) :
    GateDataInvariant b q (gateDataAt b q #[] (.variable (.input i))) := by
  apply gateDataInvariant_of_components
  · unfold QuotientIdentity
    simp [gateDataAt, poly_add_self_eq_zero]
  · intro j hj
    simp [gateDataAt]
  · exact inputGate_degreeInvariant b q i

theorem constantGate_fullInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (c : F2) :
    GateDataInvariant b q (gateDataAt b q #[] (.constant c)) := by
  apply gateDataInvariant_of_components
  · unfold QuotientIdentity
    simp [gateDataAt, poly_add_self_eq_zero]
  · intro j hj
    simp [gateDataAt]
  · exact constantGate_degreeInvariant b q c

theorem gateData_add_fullInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (u v : GateData n m)
    (hu : GateDataInvariant b q u) (hv : GateDataInvariant b q v)
    (hdu : GateDataDegreeInvariant b q u) (hdv : GateDataDegreeInvariant b q v) :
    GateDataInvariant b q
      ⟨u.original + v.original, u.shifted + v.shifted,
        fun i => u.quotients i + v.quotients i, max u.degree v.degree⟩ := by
  apply gateDataInvariant_of_components
  · exact gateData_add_quotientIdentity b u v hu.1 hv.1
  · exact gateData_add_inactiveQuotients b q u v
      (fun i hi => hu.2 i |>.1 hi) (fun i hi => hv.2 i |>.1 hi)
  · exact gateData_add_degree b q u v hdu hdv

theorem gateData_mul_fullInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (u v : GateData n m)
    (hu : GateDataInvariant b q u) (hv : GateDataInvariant b q v)
    (hdu : GateDataDegreeInvariant b q u) (hdv : GateDataDegreeInvariant b q v) :
    GateDataInvariant b q
      ⟨u.original * v.original, u.shifted * v.shifted,
        fun i => u.shifted * v.quotients i + v.original * u.quotients i,
        u.degree + v.degree⟩ := by
  apply gateDataInvariant_of_components
  · exact gateData_mul_quotientIdentity b u v hu.1 hv.1
  · exact gateData_mul_inactiveQuotients b q u v
      (fun i hi => hu.2 i |>.1 hi) (fun i hi => hv.2 i |>.1 hi)
  · exact gateData_mul_degree b q u v hdu hdv

def GateDataRecordInvariant {n m : ℕ} (b q : Fin m → InputPoly n)
    (d : GateData n m) : Prop :=
  GateDataInvariant b q d ∧ GateDataDegreeInvariant b q d

theorem zeroGateData_recordInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) :
    GateDataRecordInvariant b q (zeroGateData (n := n) (m := m)) := by
  constructor
  · apply gateDataInvariant_of_components
    · simp [QuotientIdentity, zeroGateData]
    · simp [QuotientsVanishWhenInactive, zeroGateData]
    · exact ⟨weightedDegree_zero _ _, weightedDegree_zero _ _,
        fun _ => by simp [zeroGateData, weightedDegree_zero]⟩
  · exact ⟨weightedDegree_zero _ _, weightedDegree_zero _ _,
      fun _ => by simp [zeroGateData, weightedDegree_zero]⟩

theorem gateDataAt_recordInvariant_of_previous {n m : ℕ}
    (b q : Fin m → InputPoly n) (values : Array (GateData n m))
    (g : Gate n m)
    (hprevious : ∀ k, k < values.size →
      GateDataRecordInvariant b q (values.getD k zeroGateData))
    (hrefs : g.refsBefore values.size) :
    GateDataRecordInvariant b q (gateDataAt b q values g) := by
  cases g with
  | «variable» v =>
      cases v with
      | input i =>
          exact ⟨inputGate_fullInvariant b q i, inputGate_degreeInvariant b q i⟩
      | certificate i =>
          exact ⟨certificateGate_fullInvariant b q i,
            certificateGate_degreeInvariant b q i⟩
  | constant c =>
      exact ⟨constantGate_fullInvariant b q c, constantGate_degreeInvariant b q c⟩
  | add l r =>
      rcases hrefs with ⟨hl, hr⟩
      have hl' := hprevious l hl
      have hr' := hprevious r hr
      constructor
      · simpa [gateDataAt] using
          gateData_add_fullInvariant b q (values.getD l zeroGateData)
            (values.getD r zeroGateData) hl'.1 hr'.1 hl'.2 hr'.2
      · simpa [gateDataAt] using
          gateData_add_degree b q (values.getD l zeroGateData)
            (values.getD r zeroGateData) hl'.2 hr'.2
  | mul l r =>
      rcases hrefs with ⟨hl, hr⟩
      have hl' := hprevious l hl
      have hr' := hprevious r hr
      constructor
      · simpa [gateDataAt] using
          gateData_mul_fullInvariant b q (values.getD l zeroGateData)
            (values.getD r zeroGateData) hl'.1 hr'.1 hl'.2 hr'.2
      · simpa [gateDataAt] using
          gateData_mul_degree b q (values.getD l zeroGateData)
            (values.getD r zeroGateData) hl'.2 hr'.2

theorem gateDataListFold_all_recordInvariants {n m : ℕ}
    (b q : Fin m → InputPoly n) (gs : List (Gate n m))
    (values : Array (GateData n m))
    (hprevious : ∀ k, k < values.size →
      GateDataRecordInvariant b q (values.getD k zeroGateData))
    (htopological : ∀ j, j < gs.length →
      (gs.getD j (.constant 0)).refsBefore (values.size + j)) :
    ∀ k, k < (gs.foldl
      (fun vs g => vs.push (gateDataAt b q vs g)) values).size →
      GateDataRecordInvariant b q
        (Array.getD (gs.foldl (fun vs g => vs.push (gateDataAt b q vs g)) values)
          k zeroGateData) := by
  induction gs generalizing values with
  | nil =>
      simpa using hprevious
  | cons g gs ih =>
      have hg : g.refsBefore values.size := by
        simpa using htopological 0 (by simp)
      let d := gateDataAt b q values g
      let next := values.push d
      have hd : GateDataRecordInvariant b q d :=
        gateDataAt_recordInvariant_of_previous b q values g hprevious hg
      have hnext : ∀ k, k < next.size →
          GateDataRecordInvariant b q (next.getD k zeroGateData) := by
        intro k hk
        rw [Array.size_push] at hk
        by_cases hlt : k < values.size
        · have h := hprevious k hlt
          have hget : next.getD k zeroGateData = values.getD k zeroGateData := by
            simp only [Array.getD_eq_getD_getElem?]
            rw [Array.getElem?_push_lt hlt]
            simp [hlt]
          rw [hget]
          exact h
        · have heq : k = values.size := by omega
          subst k
          simpa [next, Array.getD] using hd
      have htail : ∀ j, j < gs.length →
          (gs.getD j (.constant 0)).refsBefore (next.size + j) := by
        intro j hj
        have h := htopological (j + 1) (by simp; omega)
        simpa [next, Array.size_push, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using h
      simpa [List.foldl_cons, d, next] using
        ih next hnext htail

theorem circuitGateData_all_recordInvariants {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (htopological : C.IsTopological) :
    ∀ k, k < (C.gateData b q).size →
      GateDataRecordInvariant b q ((C.gateData b q).getD k zeroGateData) := by
  have htop : ∀ j, j < C.gates.toList.length →
      (C.gates.toList.getD j (.constant 0)).refsBefore j := by
    intro j hj
    have hj' : j < C.gates.size := by simpa using hj
    simpa using htopological.2 j hj'
  have hfold := gateDataListFold_all_recordInvariants b q C.gates.toList #[]
    (by simp [GateDataRecordInvariant, zeroGateData_recordInvariant])
    (by simpa using htop)
  simpa [Circuit.gateData, Array.foldl_toList] using hfold

theorem gateDataListFold_size {n m : ℕ} (b q : Fin m → InputPoly n)
    (gs : List (Gate n m)) (values : Array (GateData n m)) :
    (gs.foldl (fun vs g => vs.push (gateDataAt b q vs g)) values).size =
      values.size + gs.length := by
  induction gs generalizing values with
  | nil => simp
  | cons g gs ih =>
      simp [List.foldl_cons, ih, Array.size_push]
      omega

theorem circuitGateData_size {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m) :
    (C.gateData b q).size = C.gates.size := by
  simpa [Circuit.gateData, Array.foldl_toList] using
    (gateDataListFold_size b q C.gates.toList #[])

theorem gateDataAt_matchesSource_of_previous {n m : ℕ}
    (b q : Fin m → InputPoly n) (source : Array (Poly n m))
    (values : Array (GateData n m)) (g : Gate n m)
    (hprevious : ∀ k, k < values.size →
      (values.getD k zeroGateData).original = source.getD k 0 ∧
      (values.getD k zeroGateData).shifted =
        MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q)
          (source.getD k 0))
    (hrefs : g.refsBefore values.size) :
    (gateDataAt b q values g).original = evalSourceGate source g ∧
    (gateDataAt b q values g).shifted =
      MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q)
        (evalSourceGate source g) := by
  cases g with
  | «variable» v =>
      cases v with
      | input i =>
          simp [gateDataAt, evalSourceGate, substitutionVariable]
      | certificate i =>
          simp [gateDataAt, evalSourceGate, substitutionVariable]
  | constant c =>
      simp [gateDataAt, evalSourceGate, substitutionVariable]
  | add l r =>
      rcases hrefs with ⟨hl, hr⟩
      have hl' := hprevious l hl
      have hr' := hprevious r hr
      constructor
      · change (values.getD l zeroGateData).original +
          (values.getD r zeroGateData).original =
            source.getD l 0 + source.getD r 0
        rw [hl'.1, hr'.1]
      · change (values.getD l zeroGateData).shifted +
          (values.getD r zeroGateData).shifted =
            MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q)
              (source.getD l 0 + source.getD r 0)
        rw [MvPolynomial.eval₂_add, hl'.2, hr'.2]
  | mul l r =>
      rcases hrefs with ⟨hl, hr⟩
      have hl' := hprevious l hl
      have hr' := hprevious r hr
      constructor
      · change (values.getD l zeroGateData).original *
          (values.getD r zeroGateData).original =
            source.getD l 0 * source.getD r 0
        rw [hl'.1, hr'.1]
      · change (values.getD l zeroGateData).shifted *
          (values.getD r zeroGateData).shifted =
            MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q)
              (source.getD l 0 * source.getD r 0)
        rw [MvPolynomial.eval₂_mul, hl'.2, hr'.2]
theorem array_getD_push_lt {α : Type} (xs : Array α) (x d : α)
    (i : ℕ) (h : i < xs.size) :
    (xs.push x).getD i d = xs.getD i d := by
  simp only [Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_push_lt h]
  simp [h]

theorem array_getD_push_eq {α : Type} (xs : Array α) (x d : α) :
    (xs.push x).getD xs.size d = x := by
  simp [Array.getD]

theorem gateDataListFold_matchesSource {n m : ℕ}
    (b q : Fin m → InputPoly n) (gs : List (Gate n m))
    (source : Array (Poly n m)) (values : Array (GateData n m))
    (hprevious : ∀ k, k < values.size →
      (values.getD k zeroGateData).original = source.getD k 0 ∧
      (values.getD k zeroGateData).shifted =
        MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q)
          (source.getD k 0))
    (hsizes : source.size = values.size)
    (htopological : ∀ j, j < gs.length →
      (gs.getD j (.constant 0)).refsBefore (values.size + j)) :
    ∀ k, k < (gs.foldl
        (fun vs g => vs.push (gateDataAt b q vs g)) values).size →
      (Array.getD (gs.foldl
        (fun vs g => vs.push (gateDataAt b q vs g)) values) k zeroGateData).original =
        Array.getD (gs.foldl (fun vs g => vs.push (evalSourceGate vs g)) source) k 0 ∧
      (Array.getD (gs.foldl
        (fun vs g => vs.push (gateDataAt b q vs g)) values) k zeroGateData).shifted =
        MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q)
          (Array.getD (gs.foldl
            (fun vs g => vs.push (evalSourceGate vs g)) source) k 0) := by
  induction gs generalizing source values with
  | nil =>
      simpa using hprevious
  | cons g gs ih =>
      have hg : g.refsBefore values.size := by
        simpa using htopological 0 (by simp)
      let sourceNext := source.push (evalSourceGate source g)
      let valuesNext := values.push (gateDataAt b q values g)
      have hnew := gateDataAt_matchesSource_of_previous b q source values g
        hprevious hg
      have hpreviousNext : ∀ k, k < valuesNext.size →
          (valuesNext.getD k zeroGateData).original = sourceNext.getD k 0 ∧
          (valuesNext.getD k zeroGateData).shifted =
            MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q)
              (sourceNext.getD k 0) := by
        intro k hk
        rw [Array.size_push] at hk
        by_cases hlt : k < values.size
        · have h := hprevious k hlt
          rw [array_getD_push_lt values _ zeroGateData k hlt,
            array_getD_push_lt source _ 0 k (by omega)]
          exact h
        · have heq : k = values.size := by omega
          subst k
          change (((values.push (gateDataAt b q values g)).getD values.size
              zeroGateData).original =
              Array.getD (source.push (evalSourceGate source g)) values.size 0) ∧
            (((values.push (gateDataAt b q values g)).getD values.size
              zeroGateData).shifted =
              MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q)
                (Array.getD (source.push (evalSourceGate source g)) values.size 0))
          rw [array_getD_push_eq values _ zeroGateData, ← hsizes,
            array_getD_push_eq source _ 0]
          exact hnew
      have htail : ∀ j, j < gs.length →
          (gs.getD j (.constant 0)).refsBefore (valuesNext.size + j) := by
        intro j hj
        have h := htopological (j + 1) (by simp; omega)
        simpa [valuesNext, Array.size_push, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using h
      have hsizesNext : sourceNext.size = valuesNext.size := by
        simp [sourceNext, valuesNext, hsizes]
      simpa [List.foldl_cons, sourceNext, valuesNext] using
        ih sourceNext valuesNext hpreviousNext hsizesNext htail

theorem circuitGateData_matchesOriginalValues {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (htopological : C.IsTopological) :
    ∀ k, k < (C.gateData b q).size →
      ((C.gateData b q).getD k zeroGateData).original =
        (C.originalValues).getD k 0 ∧
      ((C.gateData b q).getD k zeroGateData).shifted =
        MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q)
          ((C.originalValues).getD k 0) := by
  have htop : ∀ j, j < C.gates.toList.length →
      (C.gates.toList.getD j (.constant 0)).refsBefore j := by
    intro j hj
    have hj' : j < C.gates.size := by simpa using hj
    simpa using htopological.2 j hj'
  have hfold := gateDataListFold_matchesSource b q C.gates.toList #[] #[]
    (by simp) (by simp) (by simpa using htop)
  simpa [Circuit.gateData, Circuit.originalValues, Array.foldl_toList] using hfold
theorem circuitGateData_originalValue {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (htopological : C.IsTopological) (j : ℕ)
    (hj : j < C.gates.size) :
    ((C.gateData b q).getD j zeroGateData).original = C.originalValue j := by
  have h := circuitGateData_matchesOriginalValues b q C htopological j
    (by rw [circuitGateData_size]; exact hj)
  exact h.1

theorem circuitGateData_shiftedOriginalValue {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (htopological : C.IsTopological) (j : ℕ)
    (hj : j < C.gates.size) :
    ((C.gateData b q).getD j zeroGateData).shifted =
      Circuit.substitutedOriginalValue b q C j := by
  have h := circuitGateData_matchesOriginalValues b q C htopological j
    (by rw [circuitGateData_size]; exact hj)
  simpa [Circuit.substitutedOriginalValue, Circuit.originalValue] using h.2

def AuxGateArrayTopological {n m : ℕ} (gates : Array (AuxGate n m)) : Prop :=
  ∀ j, j < gates.size → (gates.getD j (.constant 0)).refsBefore j

theorem gateToAux_preservesRefsBefore {n m : ℕ} (g : Gate n m) (j : ℕ) :
    g.refsBefore j → g.toAux.refsBefore j := by
  cases g <;> simp [Gate.refsBefore, Gate.toAux, AuxGate.refsBefore]

theorem circuitAuxGatePrefix_topological {n m : ℕ} (C : Circuit n m)
    (htopological : C.IsTopological) :
    AuxGateArrayTopological (C.gates.map Gate.toAux) := by
  intro j hj
  have h := htopological.2 j (by simpa using hj)
  have hrefs := gateToAux_preservesRefsBefore
    (C.gates.getD j (.constant 0)) j h
  have hmap : (C.gates.map Gate.toAux).getD j (.constant 0) =
      (C.gates.getD j (.constant 0)).toAux := by
    have hbound : j < C.gates.size := by simpa using hj
    cases hopt : C.gates[j]? with
    | none =>
        have hnone := (Array.getElem?_eq_none_iff).mp hopt
        omega
    | some g =>
        simp [Array.getD_eq_getD_getElem?, hopt]
  rw [hmap]
  exact hrefs

theorem auxGateArrayTopological_push {n m : ℕ}
    (gates : Array (AuxGate n m)) (g : AuxGate n m)
    (hprev : AuxGateArrayTopological gates)
    (hnew : g.refsBefore gates.size) :
    AuxGateArrayTopological (gates.push g) := by
  intro j hj
  rw [Array.size_push] at hj
  by_cases hlt : j < gates.size
  · rw [array_getD_push_lt gates g (.constant 0) j hlt]
    exact hprev j hlt
  · have heq : j = gates.size := by omega
    subst j
    rw [array_getD_push_eq gates g (.constant 0)]
    exact hnew


theorem circuitOutputData_recordInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (htopological : C.IsTopological) :
    GateDataRecordInvariant b q (Circuit.outputData b q C) := by
  have h := circuitGateData_all_recordInvariants b q C htopological C.output
    (by rw [circuitGateData_size]; exact htopological.1)
  simpa [Circuit.outputData] using h

theorem circuitOutputData_matchesSource {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (htopological : C.IsTopological) :
    (Circuit.outputData b q C).original = C.originalValue C.output ∧
    (Circuit.outputData b q C).shifted =
      Circuit.substitutedOriginalValue b q C C.output := by
  have h := circuitGateData_matchesOriginalValues b q C htopological C.output
    (by rw [circuitGateData_size]; exact htopological.1)
  simpa [Circuit.outputData, Circuit.originalValue,
    Circuit.substitutedOriginalValue] using h

theorem buildAuxiliary_initialPrefix_topological {n m : ℕ}
    (C : Circuit n m) (htopological : C.IsTopological) :
    AuxGateArrayTopological
      ((C.gates.map Gate.toAux).push (.constant 0)) := by
  apply auxGateArrayTopological_push
  · exact circuitAuxGatePrefix_topological C htopological
  · simp [AuxGate.refsBefore]

theorem listFold_size_eq_of_step {α β : Type} (xs : List β) (state : α)
    (size : α → ℕ) (step : α → β → α) (cost : ℕ)
    (hstep : ∀ s x, size (step s x) = size s + cost) :
    size (xs.foldl step state) = size state + cost * xs.length := by
  induction xs generalizing state with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (step state x), hstep]
      rw [Nat.mul_add, Nat.mul_one]
      omega
theorem listFold_size_le_of_step {α β : Type} (xs : List β) (state : α)
    (size : α → ℕ) (step : α → β → α) (cost : ℕ)
    (hstep : ∀ s x, size (step s x) ≤ size s + cost) :
    size (xs.foldl step state) ≤ size state + cost * xs.length := by
  induction xs generalizing state with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons]
      calc
        size (xs.foldl step (step state x)) ≤
            size (step state x) + cost * xs.length := ih _
        _ ≤ size state + cost + cost * xs.length :=
            Nat.add_le_add_right (hstep state x) _
        _ = size state + cost * (xs.length + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            omega


def inputBuildStep {n m : ℕ} (b q : Fin m → InputPoly n)
    (s : InputBuild n m) (i : Fin m) : InputBuild n m :=
  let bWire := s.gates.size
  let gates := s.gates.push (.inputPolynomial (b i))
  let qWire := gates.size
  let gates := gates.push (.inputPolynomial (q i))
  let productWire := gates.size
  let gates := gates.push (.mul bWire qWire)
  let yWire := gates.size
  let gates := gates.push (.variable (.certificate i))
  let shiftedWire := gates.size
  let gates := gates.push (.add yWire productWire)
  { gates := gates
    bWires := s.bWires.push bWire
    qWires := s.qWires.push qWire
    perturbationWires := s.perturbationWires.push productWire
    shiftedCertificateWires := s.shiftedCertificateWires.push shiftedWire }

theorem inputBuildStep_gateCount {n m : ℕ} (b q : Fin m → InputPoly n)
    (s : InputBuild n m) (i : Fin m) :
    (inputBuildStep b q s i).gates.size = s.gates.size + 5 := by
  simp [inputBuildStep, Array.size_push, Nat.add_assoc]

theorem inputBuildStage_gateCount {n m : ℕ} (b q : Fin m → InputPoly n)
    (gates : Array (AuxGate n m)) :
    (((List.finRange m).foldl (inputBuildStep b q)
      { gates := gates, bWires := #[], qWires := #[],
        perturbationWires := #[], shiftedCertificateWires := #[] }).gates.size) =
      gates.size + 5 * m := by
  have h := listFold_size_eq_of_step (List.finRange m)
    ({ gates := gates, bWires := #[], qWires := #[],
       perturbationWires := #[], shiftedCertificateWires := #[] } : InputBuild n m)
    (fun s => s.gates.size) (inputBuildStep b q) 5
    (inputBuildStep_gateCount b q)
  simpa using h
theorem inputBuildStep_pointerWires {n m : ℕ} (b q : Fin m → InputPoly n)
    (s : InputBuild n m) (i : Fin m) :
    (inputBuildStep b q s i).bWires.getD s.bWires.size 0 = s.gates.size ∧
    (inputBuildStep b q s i).qWires.getD s.qWires.size 0 = s.gates.size + 1 ∧
    (inputBuildStep b q s i).perturbationWires.getD
      s.perturbationWires.size 0 = s.gates.size + 2 ∧
    (inputBuildStep b q s i).shiftedCertificateWires.getD
      s.shiftedCertificateWires.size 0 = s.gates.size + 4 := by
  simp [inputBuildStep, Array.size_push, Nat.add_assoc]

theorem inputBuildStep_oldValues {n m : ℕ} (b q : Fin m → InputPoly n)
    (s : InputBuild n m) (i : Fin m) (k : ℕ)
    (hk : k < s.gates.size) (hb : k < s.bWires.size)
    (hq : k < s.qWires.size) (hp : k < s.perturbationWires.size)
    (hy : k < s.shiftedCertificateWires.size) :
    (inputBuildStep b q s i).gates.getD k (.constant 0) =
        s.gates.getD k (.constant 0) ∧
    (inputBuildStep b q s i).bWires.getD k 0 = s.bWires.getD k 0 ∧
    (inputBuildStep b q s i).qWires.getD k 0 = s.qWires.getD k 0 ∧
    (inputBuildStep b q s i).perturbationWires.getD k 0 =
        s.perturbationWires.getD k 0 ∧
    (inputBuildStep b q s i).shiftedCertificateWires.getD k 0 =
        s.shiftedCertificateWires.getD k 0 := by
  have h1 : k < (s.gates.push (.inputPolynomial (b i))).size := by
    simp [Array.size_push]
    omega
  have h2 : k < ((s.gates.push (.inputPolynomial (b i))).push
      (.inputPolynomial (q i))).size := by
    simp [Array.size_push]
    omega
  have h3 : k < (((s.gates.push (.inputPolynomial (b i))).push
      (.inputPolynomial (q i))).push
      (.mul s.gates.size (s.gates.size + 1))).size := by
    simp [Array.size_push]
    omega
  have h4 : k < ((((s.gates.push (.inputPolynomial (b i))).push
      (.inputPolynomial (q i))).push
      (.mul s.gates.size (s.gates.size + 1))).push
      (.variable (.certificate i))).size := by
    simp [Array.size_push]
    omega
  constructor
  · simp only [inputBuildStep, Array.size_push]
    rw [array_getD_push_lt _ _ _ _ h4,
      array_getD_push_lt _ _ _ _ h3,
      array_getD_push_lt _ _ _ _ h2,
      array_getD_push_lt _ _ _ _ h1,
      array_getD_push_lt s.gates _ _ k hk]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [inputBuildStep] using array_getD_push_lt s.bWires _ 0 k hb
    · simpa [inputBuildStep] using array_getD_push_lt s.qWires _ 0 k hq
    · simpa [inputBuildStep] using
        array_getD_push_lt s.perturbationWires _ 0 k hp
    · simpa [inputBuildStep] using
        array_getD_push_lt s.shiftedCertificateWires _ 0 k hy

theorem inputBuildStep_topological {n m : ℕ} (b q : Fin m → InputPoly n)
    (s : InputBuild n m) (i : Fin m)
    (hprev : AuxGateArrayTopological s.gates) :
    AuxGateArrayTopological (inputBuildStep b q s i).gates := by
  let g₁ := s.gates.push (.inputPolynomial (b i))
  let g₂ := g₁.push (.inputPolynomial (q i))
  let g₃ := g₂.push (.mul s.gates.size (s.gates.size + 1))
  let g₄ := g₃.push (.variable (.certificate i))
  let g₅ := g₄.push (.add (s.gates.size + 3) (s.gates.size + 2))
  have h₁ : AuxGateArrayTopological g₁ := by
    apply auxGateArrayTopological_push _ _ hprev
    simp [AuxGate.refsBefore]
  have h₂ : AuxGateArrayTopological g₂ := by
    apply auxGateArrayTopological_push _ _ h₁
    simp [g₁, AuxGate.refsBefore]
  have h₃ : AuxGateArrayTopological g₃ := by
    apply auxGateArrayTopological_push _ _ h₂
    simp [g₁, g₂, AuxGate.refsBefore]
  
  have h₄ : AuxGateArrayTopological g₄ := by
    apply auxGateArrayTopological_push _ _ h₃
    simp [AuxGate.refsBefore]
  have h₅ : AuxGateArrayTopological g₅ := by
    apply auxGateArrayTopological_push _ _ h₄
    simp [g₁, g₂, g₃, g₄, AuxGate.refsBefore]
  
  simpa [inputBuildStep, g₁, g₂, g₃, g₄, g₅, Array.size_push,
    Nat.add_assoc] using h₅

def InputBuildPointerInvariant {n m : ℕ} (base count : ℕ)
    (s : InputBuild n m) : Prop :=
  s.gates.size = base + 5 * count ∧
  s.bWires.size = count ∧
  s.qWires.size = count ∧
  s.perturbationWires.size = count ∧
  s.shiftedCertificateWires.size = count ∧
  (∀ k, k < count → s.bWires.getD k 0 = base + 5 * k) ∧
  (∀ k, k < count → s.qWires.getD k 0 = base + 5 * k + 1) ∧
  (∀ k, k < count → s.perturbationWires.getD k 0 = base + 5 * k + 2) ∧
  (∀ k, k < count →
    s.shiftedCertificateWires.getD k 0 = base + 5 * k + 4)

theorem inputBuildStep_preservesPointers {n m : ℕ}
    (b q : Fin m → InputPoly n) (base count : ℕ)
    (s : InputBuild n m) (i : Fin m)
    (h : InputBuildPointerInvariant base count s) :
    InputBuildPointerInvariant base (count + 1) (inputBuildStep b q s i) := by
  rcases h with ⟨hsize, hbsize, hqsize, hpsize, hysize,
    hbs, hqs, hps, hys⟩
  have hstepSize :
      (inputBuildStep b q s i).gates.size = base + 5 * (count + 1) := by
    rw [inputBuildStep_gateCount b q s i, hsize]
    omega
  refine ⟨hstepSize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [inputBuildStep, hbsize]
  · simp [inputBuildStep, hqsize]
  · simp [inputBuildStep, hpsize]
  · simp [inputBuildStep, hysize]
  · intro k hk
    by_cases hlt : k < count
    · have hold := inputBuildStep_oldValues b q s i k
        (by rw [hsize]; omega) (by rw [hbsize]; omega)
        (by rw [hqsize]; omega) (by rw [hpsize]; omega)
        (by rw [hysize]; omega)
      rw [hold.2.1]
      exact hbs k hlt
    · have heq : k = count := by omega
      subst k
      have hp := inputBuildStep_pointerWires b q s i
      rw [← hbsize, hp.1, hsize]
      omega
  · intro k hk
    by_cases hlt : k < count
    · have hold := inputBuildStep_oldValues b q s i k
        (by rw [hsize]; omega) (by rw [hbsize]; omega)
        (by rw [hqsize]; omega) (by rw [hpsize]; omega)
        (by rw [hysize]; omega)
      rw [hold.2.2.1]
      exact hqs k hlt
    · have heq : k = count := by omega
      subst k
      have hp := inputBuildStep_pointerWires b q s i
      rw [← hqsize, hp.2.1, hsize]
      omega
  · intro k hk
    by_cases hlt : k < count
    · have hold := inputBuildStep_oldValues b q s i k
        (by rw [hsize]; omega) (by rw [hbsize]; omega)
        (by rw [hqsize]; omega) (by rw [hpsize]; omega)
        (by rw [hysize]; omega)
      rw [hold.2.2.2.1]
      exact hps k hlt
    · have heq : k = count := by omega
      subst k
      have hp := inputBuildStep_pointerWires b q s i
      rw [← hpsize, hp.2.2.1, hsize]
      omega
  · intro k hk
    by_cases hlt : k < count
    · have hold := inputBuildStep_oldValues b q s i k
        (by rw [hsize]; omega) (by rw [hbsize]; omega)
        (by rw [hqsize]; omega) (by rw [hpsize]; omega)
        (by rw [hysize]; omega)
      rw [hold.2.2.2.2]
      exact hys k hlt
    · have heq : k = count := by omega
      subst k
      have hp := inputBuildStep_pointerWires b q s i
      rw [← hysize, hp.2.2.2, hsize]
      omega

theorem inputBuildFold_preservesPointers {n m : ℕ}
    (b q : Fin m → InputPoly n) (xs : List (Fin m))
    (base count : ℕ) (s : InputBuild n m)
    (h : InputBuildPointerInvariant base count s) :
    InputBuildPointerInvariant base (count + xs.length)
      (xs.foldl (inputBuildStep b q) s) := by
  induction xs generalizing count s with
  | nil => simpa using h
  | cons i xs ih =>
      have hstep := inputBuildStep_preservesPointers b q base count s i h
      have htail := ih (count + 1) (inputBuildStep b q s i) hstep
      simpa [List.foldl_cons, List.length_cons, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using htail

theorem inputBuildFold_preservesTopology {n m : ℕ}
    (b q : Fin m → InputPoly n) (xs : List (Fin m))
    (s : InputBuild n m)
    (h : AuxGateArrayTopological s.gates) :
    AuxGateArrayTopological (xs.foldl (inputBuildStep b q) s).gates := by
  induction xs generalizing s with
  | nil => simpa using h
  | cons i xs ih =>
      exact ih (inputBuildStep b q s i)
        (inputBuildStep_topological b q s i h)

theorem inputBuildStage_pointerValues {n m : ℕ}
    (b q : Fin m → InputPoly n) (gates : Array (AuxGate n m)) :
    let start : InputBuild n m :=
      { gates := gates, bWires := #[], qWires := #[],
        perturbationWires := #[], shiftedCertificateWires := #[] }
    let result := (List.finRange m).foldl (inputBuildStep b q) start
    ∀ i : Fin m,
      result.bWires.getD i.val 0 = gates.size + 5 * i.val ∧
      result.qWires.getD i.val 0 = gates.size + 5 * i.val + 1 ∧
      result.perturbationWires.getD i.val 0 = gates.size + 5 * i.val + 2 ∧
      result.shiftedCertificateWires.getD i.val 0 = gates.size + 5 * i.val + 4 := by
  let start : InputBuild n m :=
    { gates := gates, bWires := #[], qWires := #[],
      perturbationWires := #[], shiftedCertificateWires := #[] }
  let result := (List.finRange m).foldl (inputBuildStep b q) start
  have hstart : InputBuildPointerInvariant gates.size 0 start := by
    simp [InputBuildPointerInvariant, start]
  have h := inputBuildFold_preservesPointers b q (List.finRange m)
    gates.size 0 start hstart
  have hresult : InputBuildPointerInvariant gates.size m result := by
    simpa [result, List.length_finRange] using h
  change ∀ i : Fin m,
    result.bWires.getD i.val 0 = gates.size + 5 * i.val ∧
    result.qWires.getD i.val 0 = gates.size + 5 * i.val + 1 ∧
    result.perturbationWires.getD i.val 0 = gates.size + 5 * i.val + 2 ∧
    result.shiftedCertificateWires.getD i.val 0 = gates.size + 5 * i.val + 4
  intro i
  exact ⟨hresult.2.2.2.2.2.1 i.val i.isLt,
    hresult.2.2.2.2.2.2.1 i.val i.isLt,
    hresult.2.2.2.2.2.2.2.1 i.val i.isLt,
    hresult.2.2.2.2.2.2.2.2 i.val i.isLt⟩

theorem inputBuildStage_topological {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (htopological : C.IsTopological) :
    AuxGateArrayTopological
      (((List.finRange m).foldl (inputBuildStep b q)
        { gates := (C.gates.map Gate.toAux).push (.constant 0),
          bWires := #[], qWires := #[], perturbationWires := #[],
          shiftedCertificateWires := #[] }).gates) := by
  apply inputBuildFold_preservesTopology
  exact buildAuxiliary_initialPrefix_topological C htopological

def shiftedBuildStep {n m : ℕ} (C : Circuit n m) (zeroWire : ℕ)
    (inputs : InputBuild n m)
    (s : Array (AuxGate n m) × Array ℕ) (j : ℕ) :
    Array (AuxGate n m) × Array ℕ :=
  let g := C.gates.getD j (.constant 0)
  match g with
  | .variable (.input i) =>
      let wire := s.1.size
      (s.1.push (.variable (.input i)), s.2.push wire)
  | .variable (.certificate i) =>
      (s.1, s.2.push (inputs.shiftedCertificateWires.getD i.val zeroWire))
  | .constant c =>
      let wire := s.1.size
      (s.1.push (.constant c), s.2.push wire)
  | .add l r =>
      let wire := s.1.size
      (s.1.push (.add (s.2.getD l zeroWire) (s.2.getD r zeroWire)),
        s.2.push wire)
  | .mul l r =>
      let wire := s.1.size
      (s.1.push (.mul (s.2.getD l zeroWire) (s.2.getD r zeroWire)),
        s.2.push wire)

theorem shiftedBuildStep_size {n m : ℕ} (C : Circuit n m) (zeroWire : ℕ)
    (inputs : InputBuild n m) (s : Array (AuxGate n m) × Array ℕ) (j : ℕ) :
    (shiftedBuildStep C zeroWire inputs s j).1.size ≤ s.1.size + 1 ∧
    (shiftedBuildStep C zeroWire inputs s j).2.size = s.2.size + 1 := by
  cases hg : C.gates.getD j (.constant 0) with
  | «variable» v =>
      cases v <;> simp [shiftedBuildStep, hg, Array.size_push]
  | constant c => simp [shiftedBuildStep, hg, Array.size_push]
  | add l r => simp [shiftedBuildStep, hg, Array.size_push]
  | mul l r => simp [shiftedBuildStep, hg, Array.size_push]

theorem shiftedBuildStage_size_le {n m : ℕ} (C : Circuit n m)
    (zeroWire : ℕ) (inputs : InputBuild n m)
    (s : Array (AuxGate n m) × Array ℕ) :
    ((List.range C.gates.size).foldl
      (shiftedBuildStep C zeroWire inputs) s).1.size ≤
        s.1.size + C.gates.size := by
  have h := listFold_size_le_of_step (List.range C.gates.size) s
    (fun x => x.1.size) (shiftedBuildStep C zeroWire inputs) 1
    (fun x j => (shiftedBuildStep_size C zeroWire inputs x j).1)
  simpa using h


theorem shiftedBuildStage_outputCount {n m : ℕ} (C : Circuit n m)
    (zeroWire : ℕ) (inputs : InputBuild n m)
    (s : Array (AuxGate n m) × Array ℕ) :
    ((List.range C.gates.size).foldl
      (shiftedBuildStep C zeroWire inputs) s).2.size =
        s.2.size + C.gates.size := by
  have h := listFold_size_eq_of_step (List.range C.gates.size) s
    (fun x => x.2.size) (shiftedBuildStep C zeroWire inputs) 1
    (fun x j => (shiftedBuildStep_size C zeroWire inputs x j).2)
  simpa using h

theorem auxiliaryInputPrefix_gateCount {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m) :
    (((List.finRange m).foldl (inputBuildStep b q)
      { gates := (C.gates.map Gate.toAux).push (.constant 0),
        bWires := #[], qWires := #[], perturbationWires := #[],
        shiftedCertificateWires := #[] }).gates.size) =
      C.gates.size + 1 + 5 * m := by
  simpa [Array.size_map, Array.size_push, Nat.add_assoc] using
    (inputBuildStage_gateCount b q
      ((C.gates.map Gate.toAux).push (.constant 0)))

noncomputable def quotientRowStep {n m : ℕ} (b q : Fin m → InputPoly n)
    (shiftedOutputs : Array ℕ) (qWires : Array ℕ)
    (previousRows : Array (Array ℕ))
    (zeroWire : ℕ) (g : Gate n m) (i : Fin m)
    (row : Array (AuxGate n m) × Array ℕ) :
    Array (AuxGate n m) × Array ℕ :=
  match g, i with
  | .variable (.input _), _ => (row.1, row.2.push zeroWire)
  | .variable (.certificate k), i =>
      if i = k ∧ perturbation b q k ≠ 0 then
        (row.1, row.2.push (qWires.getD k.val zeroWire))
      else (row.1, row.2.push zeroWire)
  | .constant _, _ => (row.1, row.2.push zeroWire)
  | .add l r, i =>
      let leftRow := previousRows.getD l #[]
      let rightRow := previousRows.getD r #[]
      let wire := row.1.size
      (row.1.push (.add (leftRow.getD i.val zeroWire)
        (rightRow.getD i.val zeroWire)), row.2.push wire)
  | .mul l r, i =>
      let leftRow := previousRows.getD l #[]
      let rightRow := previousRows.getD r #[]
      let leftProduct := row.1.size
      let gates := row.1.push (.mul (shiftedOutputs.getD l zeroWire)
        (rightRow.getD i.val zeroWire))
      let rightProduct := gates.size
      let gates := gates.push (.mul r (leftRow.getD i.val zeroWire))
      let wire := gates.size
      (gates.push (.add leftProduct rightProduct), row.2.push wire)

theorem quotientRowStep_size {n m : ℕ} (b q : Fin m → InputPoly n)
    (shiftedOutputs : Array ℕ) (qWires : Array ℕ)
    (previousRows : Array (Array ℕ)) (zeroWire : ℕ) (g : Gate n m)
    (i : Fin m) (row : Array (AuxGate n m) × Array ℕ) :
    (quotientRowStep b q shiftedOutputs qWires previousRows zeroWire g i row).1.size ≤
        row.1.size + 3 ∧
    (quotientRowStep b q shiftedOutputs qWires previousRows zeroWire g i row).2.size =
        row.2.size + 1 := by
  cases g with
  | «variable» v =>
      cases v with
      | input i => simp [quotientRowStep, Array.size_push]
      | certificate k =>
          by_cases h : i = k ∧ perturbation b q k ≠ 0
          · simp [quotientRowStep, h, Array.size_push]
          · simp [quotientRowStep, h, Array.size_push]
  | constant c => simp [quotientRowStep, Array.size_push]
  | add l r => simp [quotientRowStep, Array.size_push]
  | mul l r => simp [quotientRowStep, Array.size_push]

theorem quotientRowBuild_size {n m : ℕ} (b q : Fin m → InputPoly n)
    (shiftedOutputs : Array ℕ) (qWires : Array ℕ)
    (previousRows : Array (Array ℕ)) (zeroWire : ℕ) (g : Gate n m)
    (row : Array (AuxGate n m) × Array ℕ) :
    ((List.finRange m).foldl
      (fun r i => quotientRowStep b q shiftedOutputs qWires previousRows
        zeroWire g i r) row).1.size ≤ row.1.size + 3 * m ∧
    ((List.finRange m).foldl
      (fun r i => quotientRowStep b q shiftedOutputs qWires previousRows
        zeroWire g i r) row).2.size = row.2.size + m := by
  have h₁ := listFold_size_le_of_step (List.finRange m) row
    (fun r => r.1.size)
    (fun r i => quotientRowStep b q shiftedOutputs qWires previousRows
      zeroWire g i r) 3 (fun r i =>
      (quotientRowStep_size b q shiftedOutputs qWires previousRows zeroWire g i r).1)
  have h₂ := listFold_size_eq_of_step (List.finRange m) row
    (fun r => r.2.size)
    (fun r i => quotientRowStep b q shiftedOutputs qWires previousRows
      zeroWire g i r) 1 (fun r i =>
      (quotientRowStep_size b q shiftedOutputs qWires previousRows zeroWire g i r).2)
  exact ⟨by simpa using h₁, by simpa using h₂⟩

noncomputable def quotientBuildStep {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (shiftedOutputs qWires : Array ℕ) (zeroWire : ℕ)
    (s : Array (AuxGate n m) × Array (Array ℕ)) (j : ℕ) :
    Array (AuxGate n m) × Array (Array ℕ) :=
  let g := C.gates.getD j (.constant 0)
  let rowState := (List.finRange m).foldl
    (fun r i => quotientRowStep b q shiftedOutputs qWires s.2 zeroWire g i r)
    (s.1, #[])
  (rowState.1, s.2.push rowState.2)

theorem quotientBuildStep_size {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (shiftedOutputs qWires : Array ℕ) (zeroWire : ℕ)
    (s : Array (AuxGate n m) × Array (Array ℕ)) (j : ℕ) :
    (quotientBuildStep b q C shiftedOutputs qWires zeroWire s j).1.size ≤
        s.1.size + 3 * m ∧
    (quotientBuildStep b q C shiftedOutputs qWires zeroWire s j).2.size =
        s.2.size + 1 := by
  let g := C.gates.getD j (.constant 0)
  let rowState := (List.finRange m).foldl
    (fun r i => quotientRowStep b q shiftedOutputs qWires s.2 zeroWire g i r)
    (s.1, #[])
  have hrow := quotientRowBuild_size b q shiftedOutputs qWires s.2 zeroWire g
    (s.1, #[])
  constructor
  · simpa [quotientBuildStep, g, rowState] using hrow.1
  · simp [quotientBuildStep, g, rowState, Array.size_push]

theorem quotientBuildStage_size_le {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (shiftedOutputs qWires : Array ℕ) (zeroWire : ℕ)
    (s : Array (AuxGate n m) × Array (Array ℕ)) :
    ((List.range C.gates.size).foldl
      (quotientBuildStep b q C shiftedOutputs qWires zeroWire) s).1.size ≤
        s.1.size + (3 * m) * C.gates.size := by
  have h := listFold_size_le_of_step (List.range C.gates.size) s
    (fun x => x.1.size)
    (quotientBuildStep b q C shiftedOutputs qWires zeroWire) (3 * m)
    (fun x j =>
      (quotientBuildStep_size b q C shiftedOutputs qWires zeroWire x j).1)
  simpa using h

theorem quotientBuildStage_outputCount {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (shiftedOutputs qWires : Array ℕ) (zeroWire : ℕ)
    (s : Array (AuxGate n m) × Array (Array ℕ)) :
    ((List.range C.gates.size).foldl
      (quotientBuildStep b q C shiftedOutputs qWires zeroWire) s).2.size =
        s.2.size + C.gates.size := by
  have h := listFold_size_eq_of_step (List.range C.gates.size) s
    (fun x => x.2.size)
    (quotientBuildStep b q C shiftedOutputs qWires zeroWire) 1
    (fun x j =>
      (quotientBuildStep_size b q C shiftedOutputs qWires zeroWire x j).2)
  simpa using h

theorem auxiliaryTotalSize_of_stageBounds {n m : ℕ}
    (inputSize shiftedSize finalSize : ℕ)
    (hinput : inputSize = n + 1 + 5 * m)
    (hshifted : shiftedSize ≤ inputSize + n)
    (hfinal : finalSize ≤ shiftedSize + (3 * m) * n) :
    finalSize ≤ 2 * n + 5 * m + 3 * m * n + 1 := by
  omega


theorem circuitOutputData_invariant_of_all_gates {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (houtput : C.output < C.gates.size)
    (hall : ∀ j, j < C.gates.size →
      GateDataInvariant b q ((C.gateData b q).getD j zeroGateData)) :
    GateDataInvariant b q (Circuit.outputData b q C) := by
  simpa [Circuit.outputData] using hall C.output houtput

end GateSimultaneousDivisionDegree

-- Source module: CircuitActualSize
namespace GateSimultaneousDivisionDegree

noncomputable section

/-- Give names to the exact three folds in the fixed original construction. -/
def auxiliaryInputStage {n m : ℕ} (b q : Fin m → InputPoly n) (C : Circuit n m) : InputBuild n m :=
  (List.finRange m).foldl (inputBuildStep b q)
    { gates := (C.gates.map Gate.toAux).push (.constant 0), bWires := #[], qWires := #[],
      perturbationWires := #[], shiftedCertificateWires := #[] }

def auxiliaryShiftStage {n m : ℕ} (b q : Fin m → InputPoly n) (C : Circuit n m) :
    Array (AuxGate n m) × Array ℕ :=
  let inputs := auxiliaryInputStage b q C
  (List.range C.gates.size).foldl (shiftedBuildStep C C.gates.size inputs) (inputs.gates, #[])

def auxiliaryQuotientStage {n m : ℕ} (b q : Fin m → InputPoly n) (C : Circuit n m) :
    Array (AuxGate n m) × Array (Array ℕ) :=
  let inputs := auxiliaryInputStage b q C
  let shifted := auxiliaryShiftStage b q C
  (List.range C.gates.size).foldl
    (quotientBuildStep b q C shifted.2 inputs.qWires C.gates.size) (shifted.1, #[])

theorem buildAuxiliary_eq_stages {n m : ℕ} (b q : Fin m → InputPoly n) (C : Circuit n m) :
    buildAuxiliary b q C =
      { dag := ⟨(auxiliaryQuotientStage b q C).1⟩
        shiftedOutputs := (auxiliaryShiftStage b q C).2
        quotientOutputs := (auxiliaryQuotientStage b q C).2 } := by
  simp only [buildAuxiliary, Id.run, Array.size_map, auxiliaryInputStage,
    auxiliaryShiftStage, auxiliaryQuotientStage] <;> rfl

/-- Count gates in the original construction, not in a substitute DAG. -/
theorem buildAuxiliary_actual_size {n m : ℕ} (b q : Fin m → InputPoly n) (C : Circuit n m) :
    (buildAuxiliary b q C).dag.gates.size ≤ 2 * C.gates.size + 5 * m +
      3 * m * C.gates.size + 1 := by
  rw [buildAuxiliary_eq_stages]
  let inputs := auxiliaryInputStage b q C
  let shifted := auxiliaryShiftStage b q C
  let final := auxiliaryQuotientStage b q C
  have hi : inputs.gates.size = C.gates.size + 1 + 5 * m := auxiliaryInputPrefix_gateCount b q C
  have hs : shifted.1.size ≤ inputs.gates.size + C.gates.size :=
    shiftedBuildStage_size_le C C.gates.size inputs (inputs.gates, #[])
  have hf : final.1.size ≤ shifted.1.size + 3 * m * C.gates.size :=
    quotientBuildStage_size_le b q C shifted.2 inputs.qWires C.gates.size (shifted.1, #[])
  exact auxiliaryTotalSize_of_stageBounds _ _ _ hi hs hf

end
end GateSimultaneousDivisionDegree

-- Source module: CircuitShiftValues
noncomputable section
namespace GateSimultaneousDivisionDegree

abbrev AuxValues {n m : ℕ} (gates : Array (AuxGate n m)) : Array (Poly n m) :=
  (⟨gates⟩ : ArithmeticDAG n m).values

abbrev AuxRead {n m : ℕ} (gates : Array (AuxGate n m)) (i : ℕ) : Poly n m :=
  (AuxValues gates).getD i 0

theorem auxValues_size {n m : ℕ} (gates : Array (AuxGate n m)) :
    (AuxValues gates).size = gates.size := by
  simpa [AuxValues, ArithmeticDAG.values, Array.foldl_toList] using
    listFold_size_eq_of_step gates.toList (#[] : Array (Poly n m)) Array.size
      (fun values gate => values.push (evalAuxGate values gate)) 1 (by simp)

theorem auxValues_push {n m : ℕ} (gates : Array (AuxGate n m)) (g : AuxGate n m) :
    AuxValues (gates.push g) = (AuxValues gates).push (evalAuxGate (AuxValues gates) g) := by
  simp [AuxValues, ArithmeticDAG.values]

structure AuxExtension {n m : ℕ} (a b : Array (AuxGate n m)) : Prop where
  size_le : a.size ≤ b.size
  keeps : ∀ i, i < a.size → AuxRead b i = AuxRead a i

theorem AuxExtension.refl {n m : ℕ} (a : Array (AuxGate n m)) : AuxExtension a a :=
  ⟨le_rfl, fun _ _ => rfl⟩

theorem AuxExtension.trans {n m : ℕ} {a b c : Array (AuxGate n m)}
    (h₁ : AuxExtension a b) (h₂ : AuxExtension b c) : AuxExtension a c :=
  ⟨h₁.size_le.trans h₂.size_le,
    fun i hi => (h₂.keeps i (hi.trans_le h₁.size_le)).trans (h₁.keeps i hi)⟩

theorem AuxExtension.push {n m : ℕ} (a : Array (AuxGate n m)) (g : AuxGate n m) :
    AuxExtension a (a.push g) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  change (AuxValues (a.push g)).getD i 0 = _
  rw [auxValues_push, array_getD_push_lt]
  rwa [auxValues_size]

theorem auxRead_push_new {n m : ℕ} (a : Array (AuxGate n m)) (g : AuxGate n m) :
    AuxRead (a.push g) a.size = evalAuxGate (AuxValues a) g := by
  change (AuxValues (a.push g)).getD a.size 0 = _
  rw [auxValues_push, ← auxValues_size a]
  exact array_getD_push_eq _ _ _

/-- Process the same source prefix as `Circuit.gateData`, but index its steps. -/
def sourceDataPrefix {n m : ℕ} (b q : Fin m → InputPoly n) (C : Circuit n m) (k : ℕ) :
    Array (GateData n m) :=
  (List.range k).foldl (fun a j => a.push (gateDataAt b q a (C.gates.getD j (.constant 0)))) #[]

theorem sourceDataPrefix_succ {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (k : ℕ) :
    sourceDataPrefix b q C (k + 1) =
    (sourceDataPrefix b q C k).push
      (gateDataAt b q (sourceDataPrefix b q C k) (C.gates.getD k (.constant 0))) := by
  simp [sourceDataPrefix, List.range_succ, List.foldl_append]

theorem sourceDataPrefix_size {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (k : ℕ) : (sourceDataPrefix b q C k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sourceDataPrefix_succ, Array.size_push, ih]

theorem sourceDataPrefix_old {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (k j : ℕ) (h : j < k) :
    (sourceDataPrefix b q C (k + 1)).getD j zeroGateData =
      (sourceDataPrefix b q C k).getD j zeroGateData := by
  rw [sourceDataPrefix_succ]
  exact array_getD_push_lt _ _ _ _ (by rwa [sourceDataPrefix_size])

theorem sourceDataPrefix_new {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (k : ℕ) :
    (sourceDataPrefix b q C (k + 1)).getD k zeroGateData =
      gateDataAt b q (sourceDataPrefix b q C k) (C.gates.getD k (.constant 0)) := by
  rw [sourceDataPrefix_succ]
  have hh := array_getD_push_eq (sourceDataPrefix b q C k)
    (gateDataAt b q (sourceDataPrefix b q C k) (C.gates.getD k (.constant 0))) zeroGateData
  simpa only [sourceDataPrefix_size] using hh

theorem sourceDataPrefix_full {n m : ℕ} (b q : Fin m → InputPoly n) (C : Circuit n m) :
    sourceDataPrefix b q C C.gates.size = C.gateData b q := by
  have hlist : (List.range C.gates.size).map (fun j => C.gates.getD j (.constant 0)) =
      C.gates.toList := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < C.gates.size
    · simp [List.getElem?_range hj, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
    · have hn : (List.range C.gates.size)[j]? = none := by
        rw [List.getElem?_eq_none_iff, List.length_range]; omega
      have ha : C.gates[j]? = none := Array.getElem?_eq_none_iff.mpr (by omega)
      simpa [List.getElem?_map, hn] using ha.symm
  rw [sourceDataPrefix, Circuit.gateData, ← Array.foldl_toList, ← hlist, List.foldl_map]

structure ShiftInvariant {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (inputs : InputBuild n m) (k : ℕ)
    (s : Array (AuxGate n m) × Array ℕ) : Prop where
  extension : AuxExtension inputs.gates s.1
  topology : AuxGateArrayTopological s.1
  count : s.2.size = k
  wires : ∀ j, j < k →
    s.2.getD j C.gates.size < s.1.size ∧
      AuxRead s.1 (s.2.getD j C.gates.size) = (sourceDataPrefix b q C k |>.getD j zeroGateData).shifted

private theorem shiftInvariant_next {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (inputs : InputBuild n m) (k : ℕ)
    (s : Array (AuxGate n m) × Array ℕ) (a : Array (AuxGate n m)) (wire : ℕ)
    (h : ShiftInvariant b q C inputs k s) (hExt : AuxExtension s.1 a)
    (hTop : AuxGateArrayTopological a) (hWire : wire < a.size)
    (hValue : AuxRead a wire =
      (gateDataAt b q (sourceDataPrefix b q C k) (C.gates.getD k (.constant 0))).shifted) :
    ShiftInvariant b q C inputs (k + 1) (a, s.2.push wire) := by
  refine ⟨h.extension.trans hExt, hTop, by simp [h.count], ?_⟩
  intro j hj
  by_cases hPrev : j < k
  · have hw := h.wires j hPrev
    have hPrev' : j < s.2.size := by rwa [h.count]
    simp only [array_getD_push_lt _ _ _ _ hPrev', sourceDataPrefix_old _ _ _ _ _ hPrev]
    exact ⟨hw.1.trans_le hExt.size_le, (hExt.keeps _ hw.1).trans hw.2⟩
  · have heq : j = k := by omega
    subst j
    have hidx := array_getD_push_eq s.2 wire C.gates.size
    rw [h.count] at hidx
    simp only [hidx, sourceDataPrefix_new]
    exact ⟨hWire, hValue⟩

private theorem shiftInvariant_step {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (inputs : InputBuild n m) (k : ℕ)
    (s : Array (AuxGate n m) × Array ℕ) (h : ShiftInvariant b q C inputs k s)
    (ht : (C.gates.getD k (.constant 0)).refsBefore k)
    (hInputs : ∀ i : Fin m,
      inputs.shiftedCertificateWires.getD i.val C.gates.size < inputs.gates.size ∧
      AuxRead inputs.gates (inputs.shiftedCertificateWires.getD i.val C.gates.size) =
        substitutionVariable b q (.certificate i)) :
    ShiftInvariant b q C inputs (k + 1) (shiftedBuildStep C C.gates.size inputs s k) := by
  have withPush (g : AuxGate n m) (hRefs : g.refsBefore s.1.size)
      (hVal : evalAuxGate (AuxValues s.1) g =
        (gateDataAt b q (sourceDataPrefix b q C k) (C.gates.getD k (.constant 0))).shifted) :=
    shiftInvariant_next b q C inputs k s (s.1.push g) s.1.size h
      (AuxExtension.push _ _) (auxGateArrayTopological_push _ _ h.topology hRefs)
      (by simp) ((auxRead_push_new _ _).trans hVal)
  cases hg : C.gates.getD k (.constant 0) with
  | «variable» v =>
    cases v with
    | input i =>
      simpa only [shiftedBuildStep, hg] using
        withPush (.variable (.input i)) (by trivial) (by simp [hg, evalAuxGate, gateDataAt])
    | certificate i =>
      have hi := hInputs i
      simp only [shiftedBuildStep, hg]
      apply shiftInvariant_next b q C inputs k s s.1 _ h (AuxExtension.refl _) h.topology
        (hi.1.trans_le h.extension.size_le)
      rw [h.extension.keeps _ hi.1, hi.2, hg]
      rfl
  | constant c =>
    simpa only [shiftedBuildStep, hg] using
      withPush (.constant c) (by trivial) (by simp [hg, evalAuxGate, gateDataAt])
  | add l r =>
    rw [hg] at ht
    have hl := h.wires l ht.1
    have hr := h.wires r ht.2
    simp only [shiftedBuildStep, hg]
    exact withPush (.add (s.2.getD l C.gates.size) (s.2.getD r C.gates.size)) ⟨hl.1, hr.1⟩ (by
      simp only [hg, evalAuxGate, gateDataAt, AuxRead, hl.2, hr.2])
  | mul l r =>
    rw [hg] at ht
    have hl := h.wires l ht.1
    have hr := h.wires r ht.2
    simp only [shiftedBuildStep, hg]
    exact withPush (.mul (s.2.getD l C.gates.size) (s.2.getD r C.gates.size)) ⟨hl.1, hr.1⟩ (by
      simp only [hg, evalAuxGate, gateDataAt, AuxRead, hl.2, hr.2])

theorem auxiliaryShiftStage_invariant {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (hC : C.IsTopological)
    (hInputs : ∀ i : Fin m,
      (auxiliaryInputStage b q C).shiftedCertificateWires.getD i.val C.gates.size <
        (auxiliaryInputStage b q C).gates.size ∧
      AuxRead (auxiliaryInputStage b q C).gates
        ((auxiliaryInputStage b q C).shiftedCertificateWires.getD i.val C.gates.size) =
        substitutionVariable b q (.certificate i)) :
    ShiftInvariant b q C (auxiliaryInputStage b q C) C.gates.size (auxiliaryShiftStage b q C) := by
  let inp := auxiliaryInputStage b q C
  have hi : ∀ k ≤ C.gates.size,
      ShiftInvariant b q C inp k
        ((List.range k).foldl (shiftedBuildStep C C.gates.size inp) (inp.gates, #[])) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨AuxExtension.refl _, inputBuildStage_topological b q C hC, rfl,
        fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact shiftInvariant_step b q C inp k _ (ih (by omega)) (hC.2 k (by omega)) hInputs
  exact hi _ le_rfl

end GateSimultaneousDivisionDegree

-- Source module: CircuitQuotientValues
noncomputable section
namespace GateSimultaneousDivisionDegree

abbrev WireFact {n m : ℕ} (a : Array (AuxGate n m)) (i : ℕ) (p : Poly n m) : Prop :=
  i < a.size ∧ AuxRead a i = p

private theorem extendWire {n m : ℕ} {a b : Array (AuxGate n m)}
    (hExt : AuxExtension a b) {i : ℕ} {p : Poly n m} (h : WireFact a i p) :
    WireFact b i p :=
  ⟨h.1.trans_le hExt.size_le, (hExt.keeps _ h.1).trans h.2⟩

private theorem emitAux {n m : ℕ} (a : Array (AuxGate n m)) (g : AuxGate n m)
    (hTop : AuxGateArrayTopological a) (hRefs : g.refsBefore a.size) {p : Poly n m}
    (hp : evalAuxGate (AuxValues a) g = p) :
    AuxExtension a (a.push g) ∧ AuxGateArrayTopological (a.push g) ∧
      WireFact (a.push g) a.size p :=
  ⟨AuxExtension.push _ _, auxGateArrayTopological_push _ _ hTop hRefs,
    by simp, (auxRead_push_new _ _).trans hp⟩

private theorem emitQuotientCell {n m : ℕ} (b q : Fin m → InputPoly n)
    (shifted qWires : Array ℕ) (previous : Array (Array ℕ)) (z k : ℕ)
    (g : Gate n m) (data : Array (GateData n m)) (i : Fin m)
    (row : Array (AuxGate n m) × Array ℕ)
    (hTop : AuxGateArrayTopological row.1) (hRefs : g.refsBefore k)
    (hZero : WireFact row.1 z 0)
    (hQ : ∀ j : Fin m, WireFact row.1 (qWires.getD j.val z) (liftInputPoly (q j)))
    (hOrg : ∀ j < k, WireFact row.1 j (data.getD j zeroGateData).original)
    (hShift : ∀ j < k, WireFact row.1 (shifted.getD j z) (data.getD j zeroGateData).shifted)
    (hPrev : ∀ j < k, WireFact row.1 ((previous.getD j #[]).getD i.val z)
      ((data.getD j zeroGateData).quotients i)) :
    let next := quotientRowStep b q shifted qWires previous z g i row
    ∃ o, next.2 = row.2.push o ∧ AuxExtension row.1 next.1 ∧
      AuxGateArrayTopological next.1 ∧
      WireFact next.1 o ((gateDataAt b q data g).quotients i) := by
  cases g with
  | «variable» v =>
    cases v with
    | input j =>
      exact ⟨z, rfl, AuxExtension.refl _, hTop, hZero⟩
    | certificate j =>
      by_cases heq : i = j
      · subst i
        by_cases hδ : perturbation b q j = 0
        · simpa [quotientRowStep, gateDataAt, hδ] using
            (show ∃ o, row.2.push z = row.2.push o ∧ AuxExtension row.1 row.1 ∧
              AuxGateArrayTopological row.1 ∧ WireFact row.1 o 0 from
              ⟨z, rfl, AuxExtension.refl _, hTop, hZero⟩)
        · simpa [quotientRowStep, gateDataAt, hδ] using
            (show ∃ o, row.2.push (qWires.getD j.val z) = row.2.push o ∧
              AuxExtension row.1 row.1 ∧ AuxGateArrayTopological row.1 ∧
              WireFact row.1 o (liftInputPoly (q j)) from
              ⟨qWires.getD j.val z, rfl, AuxExtension.refl _, hTop, hQ j⟩)
      · by_cases hδ : perturbation b q j = 0 <;>
          simpa [quotientRowStep, gateDataAt, heq, hδ] using
            (show ∃ o, row.2.push z = row.2.push o ∧ AuxExtension row.1 row.1 ∧
              AuxGateArrayTopological row.1 ∧ WireFact row.1 o 0 from
              ⟨z, rfl, AuxExtension.refl _, hTop, hZero⟩)
  | constant c =>
    exact ⟨z, rfl, AuxExtension.refl _, hTop, hZero⟩
  | add l r =>
    have hl := hPrev l hRefs.1
    have hr := hPrev r hRefs.2
    let gate : AuxGate n m := .add ((previous.getD l #[]).getD i.val z)
      ((previous.getD r #[]).getD i.val z)
    have h := emitAux row.1 gate hTop ⟨hl.1, hr.1⟩
      ((show evalAuxGate (AuxValues row.1) gate = (gateDataAt b q data (.add l r)).quotients i by
        simp only [gate, evalAuxGate, gateDataAt, hl.2, hr.2]))
    exact ⟨row.1.size, rfl, h.1, h.2.1, h.2.2⟩
  | mul l r =>
    have hl := hPrev l hRefs.1
    have hr := hPrev r hRefs.2
    have hs := hShift l hRefs.1
    have ho := hOrg r hRefs.2
    let left : AuxGate n m := .mul (shifted.getD l z) ((previous.getD r #[]).getD i.val z)
    let right : AuxGate n m := .mul r ((previous.getD l #[]).getD i.val z)
    let a := row.1
    let a₁ := a.push left
    let a₂ := a₁.push right
    let add : AuxGate n m := .add a.size a₁.size
    have hLeft := emitAux a left hTop ⟨hs.1, hr.1⟩
      (show evalAuxGate (AuxValues a) left =
        (data.getD l zeroGateData).shifted * (data.getD r zeroGateData).quotients i by
        change AuxRead row.1 (shifted.getD l z) * AuxRead row.1 ((previous.getD r #[]).getD i.val z) = _
        rw [hs.2, hr.2])
    have hOrg₁ := extendWire hLeft.1 ho
    have hPrev₁ := extendWire hLeft.1 hl
    have hRight := emitAux a₁ right hLeft.2.1 ⟨hOrg₁.1, hPrev₁.1⟩
      (show evalAuxGate (AuxValues a₁) right =
        (data.getD r zeroGateData).original * (data.getD l zeroGateData).quotients i by
        change AuxRead (a.push left) r * AuxRead (a.push left) ((previous.getD l #[]).getD i.val z) = _
        rw [hOrg₁.2, hPrev₁.2])
    have hL := extendWire hRight.1 hLeft.2.2
    have hR := hRight.2.2
    have hAdd := emitAux a₂ add hRight.2.1 ⟨hL.1, hR.1⟩
      (show evalAuxGate (AuxValues a₂) add = (gateDataAt b q data (.mul l r)).quotients i by
        change AuxRead (a₁.push right) a.size + AuxRead (a₁.push right) a₁.size = _
        rw [hL.2, hR.2] <;> rfl)
    exact ⟨a₂.size, rfl, hLeft.1.trans (hRight.1.trans hAdd.1), hAdd.2.1, hAdd.2.2⟩

private theorem foldl_finRange_indexed {α : Type} {m : ℕ}
    (step : α → Fin m → α) (P : ℕ → α → Prop) (init : α)
    (hinit : P 0 init) (hstep : ∀ a (j : Fin m), P j.val a → P (j.val + 1) (step a j)) :
    P m ((List.finRange m).foldl step init) := by
  have go : ∀ (xs : List (Fin m)) (k : ℕ) (a : α),
      (∀ j : Fin xs.length, xs[j.val].val = k + j.val) → P k a → P (k + xs.length) (xs.foldl step a) := by
    intro xs
    induction xs with
    | nil => intro k a _ ha; simpa using ha
    | cons x xs ih =>
      intro k a hx ha
      have hhead : x.val = k := by simpa using hx ⟨0, by simp⟩
      have htail (j : Fin xs.length) : xs[j.val].val = (k + 1) + j.val := by
        have hh := hx ⟨j.val + 1, by simpa using Nat.succ_lt_succ j.isLt⟩
        simpa [Nat.add_assoc, Nat.add_comm 1] using hh
      have hs := hstep a x (by rwa [hhead])
      rw [hhead] at hs
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1) (step a x) htail hs
  have h := go (List.finRange m) 0 init (fun j => by simp) hinit
  simpa using h

private structure RowInvariant {n m : ℕ} (start : Array (AuxGate n m)) (z : ℕ)
    (expected : Fin m → Poly n m) (k : ℕ) (row : Array (AuxGate n m) × Array ℕ) : Prop where
  extension : AuxExtension start row.1
  topology : AuxGateArrayTopological row.1
  count : row.2.size = k
  wires : ∀ i : Fin m, i.val < k → WireFact row.1 (row.2.getD i.val z) (expected i)

private theorem quotientRowBuild_invariant {n m : ℕ} (b q : Fin m → InputPoly n)
    (shifted qWires : Array ℕ) (previous : Array (Array ℕ)) (z k : ℕ)
    (g : Gate n m) (data : Array (GateData n m)) (start : Array (AuxGate n m))
    (hTop : AuxGateArrayTopological start) (hRefs : g.refsBefore k)
    (hZero : WireFact start z 0)
    (hQ : ∀ j : Fin m, WireFact start (qWires.getD j.val z) (liftInputPoly (q j)))
    (hOrg : ∀ j < k, WireFact start j (data.getD j zeroGateData).original)
    (hShift : ∀ j < k, WireFact start (shifted.getD j z) (data.getD j zeroGateData).shifted)
    (hPrev : ∀ j < k, ∀ i : Fin m, WireFact start ((previous.getD j #[]).getD i.val z)
      ((data.getD j zeroGateData).quotients i)) :
    RowInvariant start z (gateDataAt b q data g).quotients m
      ((List.finRange m).foldl
        (fun row i => quotientRowStep b q shifted qWires previous z g i row) (start, #[])) := by
  apply foldl_finRange_indexed
  · exact ⟨AuxExtension.refl _, hTop, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · intro row i h
    let next := quotientRowStep b q shifted qWires previous z g i row
    obtain ⟨o, hpush, hExt, hTopo, hVal⟩ :=
      emitQuotientCell b q shifted qWires previous z k g data i row h.topology hRefs
        (extendWire h.extension hZero) (fun j => extendWire h.extension (hQ j))
        (fun j hj => extendWire h.extension (hOrg j hj))
        (fun j hj => extendWire h.extension (hShift j hj))
        (fun j hj => extendWire h.extension (hPrev j hj i))
    change RowInvariant start z (gateDataAt b q data g).quotients (i.val + 1) next
    refine ⟨h.extension.trans hExt, hTopo, by rw [hpush, Array.size_push, h.count], ?_⟩
    intro j hj
    by_cases hlt : j.val < i.val
    · rw [hpush, array_getD_push_lt _ _ _ _ (by rwa [h.count])]
      exact extendWire hExt (h.wires j hlt)
    · have he : j = i := Fin.ext (by omega)
      subst j
      have hi := array_getD_push_eq row.2 o z
      rw [h.count] at hi
      rwa [hpush, hi]

theorem sourceDataPrefix_preserves {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) {j k t : ℕ} (hj : j < k) (hk : k ≤ t) :
    (sourceDataPrefix b q C k).getD j zeroGateData =
      (sourceDataPrefix b q C t).getD j zeroGateData := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases heq : k = t + 1
    · subst k; rfl
    · have hkt : k ≤ t := by omega
      rw [sourceDataPrefix_old b q C t j (by omega)]
      exact ih hkt

structure QuotientInvariant {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (base : Array (AuxGate n m)) (k : ℕ)
    (s : Array (AuxGate n m) × Array (Array ℕ)) : Prop where
  extension : AuxExtension base s.1
  topology : AuxGateArrayTopological s.1
  count : s.2.size = k
  rowCount : ∀ j < k, (s.2.getD j #[]).size = m
  wires : ∀ j < k, ∀ i : Fin m,
    WireFact s.1 ((s.2.getD j #[]).getD i.val C.gates.size)
      ((sourceDataPrefix b q C k).getD j zeroGateData |>.quotients i)

private theorem quotientInvariant_next {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (base : Array (AuxGate n m)) (k : ℕ)
    (s : Array (AuxGate n m) × Array (Array ℕ))
    (r : Array (AuxGate n m) × Array ℕ)
    (h : QuotientInvariant b q C base k s)
    (hrow : RowInvariant s.1 C.gates.size
      (gateDataAt b q (sourceDataPrefix b q C k) (C.gates.getD k (.constant 0))).quotients m r) :
    QuotientInvariant b q C base (k + 1) (r.1, s.2.push r.2) := by
  have hOld : ∀ j < k, (s.2.push r.2).getD j #[] = s.2.getD j #[] :=
    fun j hj => array_getD_push_lt _ _ _ _ (by rwa [h.count])
  have hNew : (s.2.push r.2).getD k #[] = r.2 := by
    have he := array_getD_push_eq s.2 r.2 #[]
    rwa [h.count] at he
  refine ⟨h.extension.trans hrow.extension, hrow.topology, by simp [h.count], ?_, ?_⟩
  · intro j hj
    change ((s.2.push r.2).getD j #[]).size = m
    by_cases hlt : j < k
    · rw [hOld j hlt]; exact h.rowCount j hlt
    · have he : j = k := by omega
      rw [he, hNew]; exact hrow.count
  · intro j hj i
    change WireFact r.1 (((s.2.push r.2).getD j #[]).getD i.val C.gates.size)
      (((sourceDataPrefix b q C (k + 1)).getD j zeroGateData).quotients i)
    by_cases hlt : j < k
    · rw [hOld j hlt, sourceDataPrefix_old b q C k j hlt]
      exact extendWire hrow.extension (h.wires j hlt i)
    · have he : j = k := by omega
      rw [he, hNew, sourceDataPrefix_new]
      exact hrow.wires i i.isLt

theorem auxiliaryQuotientStage_invariant {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (hC : C.IsTopological)
    (hs : ShiftInvariant b q C (auxiliaryInputStage b q C) C.gates.size (auxiliaryShiftStage b q C))
    (hz : WireFact (auxiliaryInputStage b q C).gates C.gates.size 0)
    (hq : ∀ i : Fin m, WireFact (auxiliaryInputStage b q C).gates
      ((auxiliaryInputStage b q C).qWires.getD i.val C.gates.size) (liftInputPoly (q i)))
    (ho : ∀ j < C.gates.size, WireFact (auxiliaryInputStage b q C).gates j (C.originalValue j)) :
    QuotientInvariant b q C (auxiliaryShiftStage b q C).1 C.gates.size
      (auxiliaryQuotientStage b q C) := by
  let shifted := auxiliaryShiftStage b q C
  let inputs := auxiliaryInputStage b q C
  let z := C.gates.size
  let step := quotientBuildStep b q C shifted.2 inputs.qWires z
  have hi : ∀ k ≤ z, QuotientInvariant b q C shifted.1 k
      ((List.range k).foldl step (shifted.1, #[])) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨AuxExtension.refl _, hs.topology, rfl,
        fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let prev := (List.range k).foldl step (shifted.1, #[])
      have hp : QuotientInvariant b q C shifted.1 k prev := ih (by omega)
      have hpre := hs.extension.trans hp.extension
      have horig : ∀ j < k, WireFact prev.1 j
          ((sourceDataPrefix b q C k).getD j zeroGateData).original := by
        intro j hj
        have hjz : j < z := by omega
        rw [sourceDataPrefix_preserves b q C hj (show k ≤ z by omega)]
        rw [show sourceDataPrefix b q C z = C.gateData b q from sourceDataPrefix_full b q C]
        rw [circuitGateData_originalValue b q C hC j hjz]
        exact extendWire hpre (ho j hjz)
      have hshift : ∀ j < k, WireFact prev.1 (shifted.2.getD j z)
          ((sourceDataPrefix b q C k).getD j zeroGateData).shifted := by
        intro j hj
        rw [sourceDataPrefix_preserves b q C hj (show k ≤ z by omega)]
        exact extendWire hp.extension (hs.wires j (by omega))
      have hrow := quotientRowBuild_invariant b q shifted.2 inputs.qWires prev.2 z k
        (C.gates.getD k (.constant 0)) (sourceDataPrefix b q C k) prev.1 hp.topology
        (hC.2 k (by omega)) (extendWire hpre hz) (fun i => extendWire hpre (hq i))
        horig hshift hp.wires
      exact quotientInvariant_next b q C shifted.1 k prev _ hp hrow
  exact hi z le_rfl

end GateSimultaneousDivisionDegree

-- Source module: CircuitInputValues
namespace GateSimultaneousDivisionDegree

noncomputable section

theorem auxiliaryValues_push {n m : ℕ} (gs : Array (AuxGate n m))
    (g : AuxGate n m) :
    (ArithmeticDAG.mk (gs.push g)).values =
      (ArithmeticDAG.mk gs).values.push
        (evalAuxGate (ArithmeticDAG.mk gs).values g) := by
  simp [ArithmeticDAG.values]

theorem auxiliaryValues_size {n m : ℕ} (gs : Array (AuxGate n m)) :
    (ArithmeticDAG.mk gs).values.size = gs.size := by
  have hlist : ∀ (xs : List (AuxGate n m)) (values : Array (Poly n m)),
      (xs.foldl (fun vs gate => vs.push (evalAuxGate vs gate)) values).size =
        values.size + xs.length := by
    intro xs
    induction xs with
    | nil => intro values; simp
    | cons g xs ih =>
        intro values
        simp only [List.foldl_cons, List.length_cons]
        rw [ih]
        simp only [Array.size_push]
        omega
  simpa [ArithmeticDAG.values, Array.foldl_toList] using hlist gs.toList #[]

theorem aux_values_push_new {n m : ℕ} (gs : Array (AuxGate n m))
    (g : AuxGate n m) :
    (ArithmeticDAG.mk (gs.push g)).values.getD gs.size 0 =
      evalAuxGate (ArithmeticDAG.mk gs).values g := by
  rw [auxiliaryValues_push]
  have hs := auxiliaryValues_size gs
  rw [← hs]
  exact array_getD_push_eq _ _ _

theorem aux_values_push_old {n m : ℕ} (gs : Array (AuxGate n m))
    (g : AuxGate n m) (k : ℕ) (hk : k < gs.size) :
    (ArithmeticDAG.mk (gs.push g)).values.getD k 0 =
      (ArithmeticDAG.mk gs).values.getD k 0 := by
  rw [auxiliaryValues_push]
  have hs := auxiliaryValues_size gs
  have hk' : k < (ArithmeticDAG.mk gs).values.size := by omega
  exact array_getD_push_lt _ _ _ _ hk'

theorem auxiliaryValues_push5_old {n m : ℕ}
    (gs : Array (AuxGate n m)) (a b c d e : AuxGate n m)
    (k : ℕ) (hk : k < gs.size) :
    (ArithmeticDAG.mk (((((gs.push a).push b).push c).push d).push e)).values.getD k 0 =
      (ArithmeticDAG.mk gs).values.getD k 0 := by
  have h1 : k < (gs.push a).size := by simp [Array.size_push]; omega
  have h2 : k < ((gs.push a).push b).size := by simp [Array.size_push]; omega
  have h3 : k < (((gs.push a).push b).push c).size := by simp [Array.size_push]; omega
  have h4 : k < ((((gs.push a).push b).push c).push d).size := by
    simp [Array.size_push]
    omega
  calc
    _ = (ArithmeticDAG.mk ((((gs.push a).push b).push c).push d)).values.getD k 0 :=
      aux_values_push_old ((((gs.push a).push b).push c).push d) e k h4
    _ = (ArithmeticDAG.mk (((gs.push a).push b).push c)).values.getD k 0 :=
      aux_values_push_old (((gs.push a).push b).push c) d k h3
    _ = (ArithmeticDAG.mk ((gs.push a).push b)).values.getD k 0 :=
      aux_values_push_old ((gs.push a).push b) c k h2
    _ = (ArithmeticDAG.mk (gs.push a)).values.getD k 0 :=
      aux_values_push_old (gs.push a) b k h1
    _ = (ArithmeticDAG.mk gs).values.getD k 0 :=
      aux_values_push_old gs a k hk

theorem inputBuildStep_oldAuxValues {n m : ℕ}
    (b q : Fin m → InputPoly n) (s : InputBuild n m) (i : Fin m)
    (k : ℕ) (hk : k < s.gates.size) :
    (ArithmeticDAG.mk (inputBuildStep b q s i).gates).values.getD k 0 =
      (ArithmeticDAG.mk s.gates).values.getD k 0 := by
  let gb : AuxGate n m := .inputPolynomial (b i)
  let gq : AuxGate n m := .inputPolynomial (q i)
  let gp : AuxGate n m := .mul s.gates.size (s.gates.push gb).size
  let gy : AuxGate n m := .variable (.certificate i)
  let gshift : AuxGate n m :=
    .add ((s.gates.push gb).push gq |>.push gp).size
      ((s.gates.push gb).push gq).size
  let a1 := s.gates.push gb
  let a2 := a1.push gq
  let a3 := a2.push gp
  let a4 := a3.push gy
  let a5 := a4.push gshift
  have hbuild : (inputBuildStep b q s i).gates = a5 := by
    simp [inputBuildStep, a1, a2, a3, a4, a5, gb, gq, gp, gy, gshift,
      Array.size_push]
  rw [hbuild]
  exact auxiliaryValues_push5_old s.gates gb gq gp gy gshift k hk

theorem initialAuxiliaryValues_eq_original_push_zero {n m : ℕ}
    (C : Circuit n m) :
    (ArithmeticDAG.mk ((C.gates.map Gate.toAux).push (.constant 0))).values =
      C.originalValues.push 0 := by
  have hlist : ∀ (xs : List (Gate n m)) (values : Array (Poly n m)),
      (xs.map Gate.toAux).foldl
          (fun vs gate => vs.push (evalAuxGate vs gate)) values =
        xs.foldl
          (fun vs gate => vs.push (evalSourceGate vs gate)) values := by
    intro xs
    induction xs with
    | nil => intro values; rfl
    | cons g xs ih =>
        intro values
        simp only [List.map_cons, List.foldl_cons]
        have hstart : values.push (evalAuxGate values (Gate.toAux g)) =
            values.push (evalSourceGate values g) := by
          cases g <;> rfl
        rw [hstart, ih]
  have hfold := hlist C.gates.toList #[]
  have harray : (C.gates.map Gate.toAux).foldl
      (fun values gate => values.push (evalAuxGate values gate)) #[] =
    C.gates.foldl
      (fun values gate => values.push (evalSourceGate values gate)) #[] := by
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    simpa [Array.toList_map] using hfold
  simp only [ArithmeticDAG.values, Circuit.originalValues]
  rw [Array.foldl_push, harray]
  simp [evalAuxGate]
theorem inputBuildStep_actualValues {n m : ℕ}
    (b q : Fin m → InputPoly n) (s : InputBuild n m) (i : Fin m) :
    (ArithmeticDAG.mk (inputBuildStep b q s i).gates).values.getD
        (s.gates.size + 1) 0 = liftInputPoly (q i) ∧
    (ArithmeticDAG.mk (inputBuildStep b q s i).gates).values.getD
        (s.gates.size + 4) 0 =
          substitutionVariable b q (.certificate i) := by
  let gb : AuxGate n m := .inputPolynomial (b i)
  let gq : AuxGate n m := .inputPolynomial (q i)
  let gp : AuxGate n m := .mul s.gates.size (s.gates.push gb).size
  let gy : AuxGate n m := .variable (.certificate i)
  let gshift : AuxGate n m :=
    .add ((s.gates.push gb).push gq |>.push gp).size
      ((s.gates.push gb).push gq).size
  let a1 := s.gates.push gb
  let a2 := a1.push gq
  let a3 := a2.push gp
  let a4 := a3.push gy
  let a5 := a4.push gshift
  have hbuild : (inputBuildStep b q s i).gates = a5 := by
    simp [inputBuildStep, a1, a2, a3, a4, a5, gb, gq, gp, gy, gshift,
      Array.size_push]
  have hb1 : (ArithmeticDAG.mk a1).values.getD s.gates.size 0 =
      liftInputPoly (b i) := by
    rw [aux_values_push_new]
    rfl
  have hq2 : (ArithmeticDAG.mk a2).values.getD a1.size 0 =
      liftInputPoly (q i) := by
    rw [aux_values_push_new]
    rfl
  have hbase_lt : s.gates.size < a1.size := by
    simp [a1, gb, Array.size_push]
  have hb2 : (ArithmeticDAG.mk a2).values.getD s.gates.size 0 =
      liftInputPoly (b i) := by
    rw [aux_values_push_old a1 gq s.gates.size hbase_lt]
    exact hb1
  have hprod3 : (ArithmeticDAG.mk a3).values.getD a2.size 0 =
      liftInputPoly (b i) * liftInputPoly (q i) := by
    rw [aux_values_push_new]
    change (ArithmeticDAG.mk a2).values.getD s.gates.size 0 *
      (ArithmeticDAG.mk a2).values.getD a1.size 0 = _
    rw [hb2, hq2]
  have hcert4 : (ArithmeticDAG.mk a4).values.getD a3.size 0 =
      MvPolynomial.X (.certificate i) := by
    rw [aux_values_push_new]
    rfl
  have hprod_lt : a2.size < a3.size := by
    simp [a3, Array.size_push]
  have hprod4 : (ArithmeticDAG.mk a4).values.getD a2.size 0 =
      liftInputPoly (b i) * liftInputPoly (q i) := by
    rw [aux_values_push_old a3 gy a2.size hprod_lt]
    exact hprod3
  have hq_lt2 : a1.size < a2.size := by simp [a2, Array.size_push]
  have hq_lt3 : a1.size < a3.size := by
    simp [a3, a2, Array.size_push]
  have hq_lt4 : a1.size < a4.size := by
    simp [a4, a3, a2, Array.size_push]
    omega
  have hq_lt5 : a1.size < a5.size := by
    simp [a5, a4, a3, a2, Array.size_push]
    omega
  have hq5 : (ArithmeticDAG.mk a5).values.getD a1.size 0 =
      liftInputPoly (q i) := by
    calc
      _ = (ArithmeticDAG.mk a4).values.getD a1.size 0 :=
        aux_values_push_old a4 gshift a1.size hq_lt4
      _ = (ArithmeticDAG.mk a3).values.getD a1.size 0 :=
        aux_values_push_old a3 gy a1.size hq_lt3
      _ = (ArithmeticDAG.mk a2).values.getD a1.size 0 :=
        aux_values_push_old a2 gp a1.size hq_lt2
      _ = liftInputPoly (q i) := hq2
  have hshift5 : (ArithmeticDAG.mk a5).values.getD a4.size 0 =
      substitutionVariable b q (.certificate i) := by
    rw [aux_values_push_new]
    change (ArithmeticDAG.mk a4).values.getD a3.size 0 +
      (ArithmeticDAG.mk a4).values.getD a2.size 0 = _
    rw [hcert4, hprod4]
    simp [substitutionVariable, perturbation, liftInputPoly, map_mul]
  rw [hbuild]
  constructor
  · simpa [a1, a2, a3, a4, a5, Array.size_push] using hq5
  · simpa [a1, a2, a3, a4, a5, Array.size_push] using hshift5

def InputBuildActualValuesInvariant {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m) (count : ℕ)
    (s : InputBuild n m) : Prop :=
  (∀ k, k < C.gates.size →
    (ArithmeticDAG.mk s.gates).values.getD k 0 = C.originalValue k) ∧
  (ArithmeticDAG.mk s.gates).values.getD C.gates.size 0 = 0 ∧
  (∀ i : Fin m, i.val < count →
    (ArithmeticDAG.mk s.gates).values.getD (s.qWires.getD i.val 0) 0 =
      liftInputPoly (q i)) ∧
  (∀ i : Fin m, i.val < count →
    (ArithmeticDAG.mk s.gates).values.getD
      (s.shiftedCertificateWires.getD i.val 0) 0 =
        substitutionVariable b q (.certificate i))

theorem inputBuildStep_preservesActualValues {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (base count : ℕ) (s : InputBuild n m) (i : Fin m)
    (hbase : C.gates.size < base)
    (hptr : InputBuildPointerInvariant base count s)
    (hsem : InputBuildActualValuesInvariant b q C count s)
    (hi : i.val = count) :
    InputBuildActualValuesInvariant b q C (count + 1)
      (inputBuildStep b q s i) := by
  rcases hptr with ⟨hsize, hbsize, hqsize, hpsize, hysize,
    hbwire, hqwire, hpwire, hywire⟩
  rcases hsem with ⟨hsource, hzero, hqsem, hysem⟩
  have hptr' := inputBuildStep_preservesPointers b q base count s i
    ⟨hsize, hbsize, hqsize, hpsize, hysize, hbwire, hqwire, hpwire, hywire⟩
  rcases hptr' with ⟨hsize', hbsize', hqsize', hpsize', hysize',
    hbwire', hqwire', hpwire', hywire'⟩
  have hnew := inputBuildStep_pointerWires b q s i
  have hqnew : (inputBuildStep b q s i).qWires.getD count 0 =
      s.gates.size + 1 := by
    simpa [hqsize] using hnew.2.1
  have hynew : (inputBuildStep b q s i).shiftedCertificateWires.getD count 0 =
      s.gates.size + 4 := by
    simpa [hysize] using hnew.2.2.2
  have hvalues := inputBuildStep_actualValues b q s i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [inputBuildStep_oldAuxValues b q s i k (by rw [hsize]; omega)]
    exact hsource k hk
  · rw [inputBuildStep_oldAuxValues b q s i C.gates.size
      (by rw [hsize]; omega)]
    exact hzero
  · intro j hj
    by_cases hjold : j.val < count
    · have hold := inputBuildStep_oldValues b q s i j.val
        (by rw [hsize]; omega) (by rw [hbsize]; omega)
        (by rw [hqsize]; omega) (by rw [hpsize]; omega)
        (by rw [hysize]; omega)
      have hwire : s.qWires.getD j.val 0 < s.gates.size := by
        rw [hqwire j hjold, hsize]
        omega
      rw [hold.2.2.1]
      rw [inputBuildStep_oldAuxValues b q s i
        (s.qWires.getD j.val 0) hwire]
      exact hqsem j hjold
    · have hji : j = i := Fin.ext (by omega)
      subst j
      have hqnew' : (inputBuildStep b q s i).qWires.getD i.val 0 =
          s.gates.size + 1 := by
        simpa [hi] using hqnew
      rw [hqnew']
      exact hvalues.1
  · intro j hj
    by_cases hjold : j.val < count
    · have hold := inputBuildStep_oldValues b q s i j.val
        (by rw [hsize]; omega) (by rw [hbsize]; omega)
        (by rw [hqsize]; omega) (by rw [hpsize]; omega)
        (by rw [hysize]; omega)
      have hwire : s.shiftedCertificateWires.getD j.val 0 < s.gates.size := by
        rw [hywire j hjold, hsize]
        omega
      rw [hold.2.2.2.2]
      rw [inputBuildStep_oldAuxValues b q s i
        (s.shiftedCertificateWires.getD j.val 0) hwire]
      exact hysem j hjold
    · have hji : j = i := Fin.ext (by omega)
      subst j
      have hynew' : (inputBuildStep b q s i).shiftedCertificateWires.getD i.val 0 =
          s.gates.size + 4 := by
        simpa [hi] using hynew
      rw [hynew']
      exact hvalues.2

def InputBuildSequentialFrom {m : ℕ} : ℕ → List (Fin m) → Prop
  | _, [] => True
  | count, i :: xs =>
      i.val = count ∧ InputBuildSequentialFrom (count + 1) xs

theorem inputBuildSequentialFrom_mapSucc {m : ℕ} (count : ℕ)
    (xs : List (Fin m)) :
    InputBuildSequentialFrom (count + 1) (xs.map Fin.succ) =
      InputBuildSequentialFrom count xs := by
  induction xs generalizing count with
  | nil => rfl
  | cons i xs ih =>
      apply propext
      change (i.val + 1 = count + 1 ∧
          InputBuildSequentialFrom (count + 1 + 1) (xs.map Fin.succ)) ↔
        (i.val = count ∧ InputBuildSequentialFrom (count + 1) xs)
      constructor
      · rintro ⟨hi, ht⟩
        rw [ih (count + 1)] at ht
        exact ⟨by omega, ht⟩
      · rintro ⟨hi, ht⟩
        rw [← ih (count + 1)] at ht
        exact ⟨by omega, ht⟩

theorem inputBuildSequentialFrom_finRange {m : ℕ} :
    InputBuildSequentialFrom 0 (List.finRange m) := by
  induction m with
  | zero => simp [InputBuildSequentialFrom]
  | succ m ih =>
      rw [List.finRange_succ]
      change (0 : Fin (m + 1)).val = 0 ∧
        InputBuildSequentialFrom 1 ((List.finRange m).map Fin.succ)
      constructor
      · rfl
      · rw [inputBuildSequentialFrom_mapSucc]
        exact ih

theorem inputBuildFold_preservesActualValues {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m)
    (xs : List (Fin m)) (base count : ℕ) (s : InputBuild n m)
    (hbase : C.gates.size < base)
    (hptr : InputBuildPointerInvariant base count s)
    (hsem : InputBuildActualValuesInvariant b q C count s)
    (hseq : InputBuildSequentialFrom count xs) :
    InputBuildPointerInvariant base (count + xs.length)
      (xs.foldl (inputBuildStep b q) s) ∧
    InputBuildActualValuesInvariant b q C (count + xs.length)
      (xs.foldl (inputBuildStep b q) s) := by
  induction xs generalizing count s with
  | nil =>
      simpa using And.intro hptr hsem
  | cons i xs ih =>
      have hptrStep := inputBuildStep_preservesPointers b q base count s i hptr
      have hsemStep := inputBuildStep_preservesActualValues b q C base count s i
        hbase hptr hsem hseq.1
      have htail := ih (count + 1) (inputBuildStep b q s i)
        hptrStep hsemStep hseq.2
      simpa [List.foldl_cons, List.length_cons, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using htail

theorem auxiliaryInputStage_actualValues {n m : ℕ}
    (b q : Fin m → InputPoly n) (C : Circuit n m) :
    let result := auxiliaryInputStage b q C
    (∀ k, k < C.gates.size →
      (ArithmeticDAG.mk result.gates).values.getD k 0 = C.originalValue k) ∧
    (ArithmeticDAG.mk result.gates).values.getD C.gates.size 0 = 0 ∧
    (∀ i : Fin m,
      (ArithmeticDAG.mk result.gates).values.getD
        (result.qWires.getD i.val 0) 0 = liftInputPoly (q i)) ∧
    (∀ i : Fin m,
      (ArithmeticDAG.mk result.gates).values.getD
        (result.shiftedCertificateWires.getD i.val 0) 0 =
          substitutionVariable b q (.certificate i)) ∧
    (∀ i : Fin m, result.bWires.getD i.val 0 < result.gates.size) ∧
    (∀ i : Fin m, result.qWires.getD i.val 0 < result.gates.size) ∧
    (∀ i : Fin m, result.perturbationWires.getD i.val 0 < result.gates.size) ∧
    (∀ i : Fin m, result.shiftedCertificateWires.getD i.val 0 <
      result.gates.size) := by
  let start : InputBuild n m :=
    { gates := (C.gates.map Gate.toAux).push (.constant 0),
      bWires := #[], qWires := #[], perturbationWires := #[],
      shiftedCertificateWires := #[] }
  let base := C.gates.size + 1
  have hbase : C.gates.size < base := by simp [base]
  have hptr : InputBuildPointerInvariant base 0 start := by
    simp [InputBuildPointerInvariant, start, base, Array.size_map,
      Array.size_push]
  have hstartValues :
      (ArithmeticDAG.mk start.gates).values = C.originalValues.push 0 := by
    simpa [start] using initialAuxiliaryValues_eq_original_push_zero C
  have hsourceSize : C.originalValues.size = C.gates.size := by
    have hs := congrArg Array.size (initialAuxiliaryValues_eq_original_push_zero C)
    have hv := auxiliaryValues_size
      ((C.gates.map Gate.toAux).push (AuxGate.constant 0))
    rw [hv] at hs
    simp [Array.size_map, Array.size_push] at hs
    omega
  have hsem : InputBuildActualValuesInvariant b q C 0 start := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hstartValues]
      exact array_getD_push_lt C.originalValues 0 0 k
        (by rw [hsourceSize]; exact hk)
    · rw [hstartValues, ← hsourceSize]
      exact array_getD_push_eq C.originalValues 0 0
    · intro i hi
      omega
    · intro i hi
      omega
  have hfold := inputBuildFold_preservesActualValues b q C
    (List.finRange m) base 0 start hbase hptr hsem
    inputBuildSequentialFrom_finRange
  let result := auxiliaryInputStage b q C
  have hresult :
      result = (List.finRange m).foldl (inputBuildStep b q) start := by
    rfl
  have hfinalPtr : InputBuildPointerInvariant base m result := by
    rcases hfold with ⟨hp, _⟩
    simpa [hresult, List.length_finRange] using hp
  have hfinalSem : InputBuildActualValuesInvariant b q C m result := by
    rcases hfold with ⟨_, hs⟩
    simpa [hresult, List.length_finRange] using hs
  rcases hfinalPtr with ⟨hsize, hbsize, hqsize, hpsize, hysize,
    hbwire, hqwire, hpwire, hywire⟩
  rcases hfinalSem with ⟨hsource, hzero, hqsem, hysem⟩
  refine ⟨hsource, hzero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hqsem i (by omega)
  · intro i
    exact hysem i (by omega)
  · intro i
    rw [hbwire i (by omega), hsize]
    omega
  · intro i
    rw [hqwire i (by omega), hsize]
    omega
  · intro i
    rw [hpwire i (by omega), hsize]
    omega
  · intro i
    rw [hywire i (by omega), hsize]
    omega


end
end GateSimultaneousDivisionDegree

-- Source module: CircuitMain
noncomputable section
namespace GateSimultaneousDivisionDegree

private theorem getD_at_index {α : Type} (a : Array α) (i : ℕ) (hi : i < a.size) (d : α) :
    a.getD i d = a[i] := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

private theorem array_mem_getD {α : Type} {a : Array α} {x : α} (h : x ∈ a.toList) (d : α) :
    ∃ j, j < a.size ∧ a.getD j d = x := by
  obtain ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
  exact ⟨j, hj, (getD_at_index a j hj d).trans he⟩

private theorem exact_main_from_input {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (hC : C.IsTopological)
    (hz : WireFact (auxiliaryInputStage b q C).gates C.gates.size 0)
    (hq : ∀ i : Fin m, WireFact (auxiliaryInputStage b q C).gates
      ((auxiliaryInputStage b q C).qWires.getD i.val C.gates.size) (liftInputPoly (q i)))
    (ho : ∀ j < C.gates.size, WireFact (auxiliaryInputStage b q C).gates j (C.originalValue j))
    (hshiftInputs : ∀ i : Fin m, WireFact (auxiliaryInputStage b q C).gates
      ((auxiliaryInputStage b q C).shiftedCertificateWires.getD i.val C.gates.size)
      (substitutionVariable b q (.certificate i))) :
    let A := buildAuxiliary b q C
    A.dag.IsTopological A.outputPointers ∧
    (∀ j, j < C.gates.size → GateDataInvariant b q ((C.gateData b q).getD j zeroGateData)) ∧
    GateDataInvariant b q (C.outputData b q) ∧
    (∀ j, j < C.gates.size → ((C.gateData b q).getD j zeroGateData).original = C.originalValue j) ∧
    (∀ j, j < C.gates.size → ((C.gateData b q).getD j zeroGateData).shifted = C.substitutedOriginalValue b q j) ∧
    (∀ j, j < C.gates.size → A.shiftedValue j = ((C.gateData b q).getD j zeroGateData).shifted) ∧
    (∀ j, j < C.gates.size → ∀ i : Fin m,
      A.quotientValue j i = ((C.gateData b q).getD j zeroGateData).quotients i) ∧
    A.dag.gates.size ≤ 2 * C.gates.size + 5 * m + 3 * m * C.gates.size + 1 := by
  let sh := auxiliaryShiftStage b q C
  let qs := auxiliaryQuotientStage b q C
  let z := C.gates.size
  have hs := auxiliaryShiftStage_invariant b q C hC hshiftInputs
  have hv := auxiliaryQuotientStage_invariant b q C hC hs hz hq ho
  have hShiftWire (j : ℕ) (hj : j < z) : WireFact qs.1 (sh.2.getD j z)
      ((C.gateData b q).getD j zeroGateData).shifted := by
    have h := hs.wires j hj
    rw [sourceDataPrefix_full] at h
    exact ⟨h.1.trans_le hv.extension.size_le, (hv.extension.keeps _ h.1).trans h.2⟩
  have hQuotWire (j : ℕ) (hj : j < z) (i : Fin m) : WireFact qs.1
      ((qs.2.getD j #[]).getD i.val z) (((C.gateData b q).getD j zeroGateData).quotients i) := by
    have h := hv.wires j hj i
    rwa [sourceDataPrefix_full] at h
  have hTop : (buildAuxiliary b q C).dag.IsTopological (buildAuxiliary b q C).outputPointers := by
    rw [buildAuxiliary_eq_stages]
    refine ⟨hv.topology, ?_⟩
    intro o h
    change o ∈ sh.2.toList ++ qs.2.toList.flatMap Array.toList at h
    change o < qs.1.size
    rcases List.mem_append.mp h with hh | hh
    · obtain ⟨j, hj, he⟩ := array_mem_getD hh z
      rw [hs.count] at hj
      exact he ▸ (hShiftWire j hj).1
    · obtain ⟨r, hr, hor⟩ := List.mem_flatMap.mp hh
      obtain ⟨j, hj, he⟩ := array_mem_getD hr (#[] : Array ℕ)
      rw [hv.count] at hj
      rw [← he] at hor
      obtain ⟨i, hi, hio⟩ := array_mem_getD hor z
      rw [hv.rowCount j hj] at hi
      exact hio ▸ (hQuotWire j hj ⟨i, hi⟩).1
  have hS (j : ℕ) (hj : j < z) : (buildAuxiliary b q C).shiftedValue j =
      ((C.gateData b q).getD j zeroGateData).shifted := by
    rw [buildAuxiliary_eq_stages]
    change AuxRead qs.1 (sh.2.getD j 0) = _
    have hIdx : j < sh.2.size := by rwa [hs.count]
    rw [getD_at_index _ _ hIdx 0, ← getD_at_index _ _ hIdx z]
    exact (hShiftWire j hj).2
  have hQ (j : ℕ) (hj : j < z) (i : Fin m) : (buildAuxiliary b q C).quotientValue j i =
      ((C.gateData b q).getD j zeroGateData).quotients i := by
    rw [buildAuxiliary_eq_stages]
    let r := qs.2.getD j #[]
    change AuxRead qs.1 (r.getD i.val 0) = _
    have hIdx : i.val < r.size := by
      change i.val < (qs.2.getD j #[]).size
      rw [hv.rowCount j hj]
      exact i.isLt
    rw [getD_at_index _ _ hIdx 0, ← getD_at_index _ _ hIdx z]
    exact (hQuotWire j hj i).2
  refine ⟨hTop, ?_, (circuitOutputData_recordInvariant b q C hC).1,
    circuitGateData_originalValue b q C hC, circuitGateData_shiftedOriginalValue b q C hC,
    hS, hQ, buildAuxiliary_actual_size b q C⟩
  intro j hj
  exact (circuitGateData_all_recordInvariants b q C hC j (by rwa [circuitGateData_size])).1

/-- All observations refer to the original `buildAuxiliary` execution. -/
theorem gate_simultaneous_division_complete : MainClaim := by
  intro n m b q C hC
  let I := auxiliaryInputStage b q C
  let initial : InputBuild n m :=
    { gates := (C.gates.map Gate.toAux).push (.constant 0), bWires := #[], qWires := #[],
      perturbationWires := #[], shiftedCertificateWires := #[] }
  have hptr₀ : InputBuildPointerInvariant (C.gates.size + 1) 0 initial := by
    simp [InputBuildPointerInvariant, initial]
  have hptr : InputBuildPointerInvariant (C.gates.size + 1) m I := by
    have hh := inputBuildFold_preservesPointers b q (List.finRange m)
      (C.gates.size + 1) 0 initial hptr₀
    change InputBuildPointerInvariant (C.gates.size + 1) m I at ⊢
    unfold I auxiliaryInputStage
    change InputBuildPointerInvariant (C.gates.size + 1) m
      ((List.finRange m).foldl (inputBuildStep b q) initial)
    simpa only [List.length_finRange, Nat.zero_add] using hh
  rcases auxiliaryInputStage_actualValues b q C with
    ⟨hOrig, hZero, hQ, hShift, _, hQB, _, hShiftB⟩
  have hz : C.gates.size < I.gates.size := by
    rw [hptr.1]
    omega
  apply exact_main_from_input b q C hC
  · exact ⟨hz, hZero⟩
  · intro i
    have hi : i.val < I.qWires.size := by rw [hptr.2.2.1]; exact i.isLt
    have he := (getD_at_index I.qWires i.val hi C.gates.size).trans
      (getD_at_index I.qWires i.val hi 0).symm
    show WireFact I.gates (I.qWires.getD i.val C.gates.size) _
    rw [he]
    exact ⟨hQB i, hQ i⟩
  · exact fun j hj => ⟨hj.trans hz, hOrig j hj⟩
  · intro i
    have hi : i.val < I.shiftedCertificateWires.size := by rw [hptr.2.2.2.2.1]; exact i.isLt
    have he := (getD_at_index I.shiftedCertificateWires i.val hi C.gates.size).trans
      (getD_at_index I.shiftedCertificateWires i.val hi 0).symm
    show WireFact I.gates (I.shiftedCertificateWires.getD i.val C.gates.size) _
    rw [he]
    exact ⟨hShiftB i, hShift i⟩

end GateSimultaneousDivisionDegree

theorem solution : GateSimultaneousDivisionDegree.MainClaim :=
  GateSimultaneousDivisionDegree.gate_simultaneous_division_complete

#print axioms solution
