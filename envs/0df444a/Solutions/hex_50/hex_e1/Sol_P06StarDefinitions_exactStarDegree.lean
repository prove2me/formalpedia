-- Prove2me | solution 1 for P06StarDefinitions.exactStarDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T20:30:57.931892+00:00
-- url     : https://prove2.me/submissions/9371dedd-8858-4df5-8c25-7653f8fbe05a

import Definitions.hex_4a.hex_2f.Def_T69P06StarDefinitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Init.Omega

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace P06StarDefinitions
open MvPolynomial
/-- Specialize the source variables to x = pᵢ = 1 and leave the star variables free.
The two placeholder slots paired with yᵢ receive yᵢ; all others receive zero. -/
def starPoint {m : ℕ} (y : Fin m → F2) : Sum (SourceVar m) (AxiomTag m) → F2
  | .inl .x => 1
  | .inl (.y i) => y i
  | .inl (.p _) => 1
  | .inr (.starBranch i) => y i
  | .inr (.prefixZImpliesNotY i) => y i
  | .inr _ => 0

def sourceStarPoint {m : ℕ} (y : Fin m → F2) : SourceVar m → F2
  | .x => 1
  | .y i => y i
  | .p _ => 1

def zeroStarPoint {m : ℕ} (y : Fin m → F2) : Sum (SourceVar m) (AxiomTag m) → F2
  | .inl v => sourceStarPoint y v
  | .inr _ => 0

theorem eval_zeroPlaceholder_star {m : ℕ} (y : Fin m → F2) (C : IPSInput m) :
    MvPolynomial.eval (sourceStarPoint y) (zeroPlaceholderSubstitution C) =
      MvPolynomial.eval₂ (RingHom.id F2) (zeroStarPoint y) C := by
  change MvPolynomial.eval (sourceStarPoint y)
      (MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim (fun v : SourceVar m => (X v : SourcePoly m))
          (fun _ => (0 : SourcePoly m))) C) =
    MvPolynomial.eval₂ (RingHom.id F2) (zeroStarPoint y) C
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff :
      (MvPolynomial.eval (sourceStarPoint y)).comp MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  have hvars :
      (MvPolynomial.eval (sourceStarPoint y)) ∘
          (Sum.elim (fun v : SourceVar m => (X v : SourcePoly m))
            (fun _ => (0 : SourcePoly m))) = zeroStarPoint y := by
    funext v
    cases v with
    | inl v => simp [zeroStarPoint, MvPolynomial.eval_X]
    | inr a => simp [zeroStarPoint]
  rw [hcoeff, hvars]

/-!
The source-value point is the restriction of `starPoint` to source variables.
-/

theorem sourceStarPoint_apply {m : ℕ} (y : Fin m → F2) (v : SourceVar m) :
    sourceStarPoint y v = starPoint y (.inl v) := by
  cases v <;> rfl

theorem starPoint_axiom_agree {m : ℕ} (y : Fin m → F2) (hy : ∃ i, y i ≠ 0)
    (a : AxiomTag m) :
    MvPolynomial.eval (sourceStarPoint y) (axiomPolynomial m a) = starPoint y (.inr a) := by
  classical
  obtain ⟨i, hi⟩ := hy
  have hone (j : Fin m) : y j = 0 ∨ y j = 1 := by
    have hv := ZMod.val_lt (y j)
    by_cases h : (y j).val = 0
    · left
      exact (ZMod.val_eq_zero (y j)).mp h
    · right
      apply ZMod.val_injective 2
      rw [ZMod.val_one_eq_one_mod, Nat.one_mod]
      have : (y j).val = 1 := by omega
      exact this
  have hprod : (∏ j : Fin m, (1 + y j)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hone i with hzero | honei
    · exact (hi hzero).elim
    · rw [honei]
      exact ZModModule.add_self 1
  have hprefix (k : Fin (m + 1)) :
      MvPolynomial.eval (sourceStarPoint y) (prefixState m k) = 1 := by
    cases k using Fin.cases
    · simp [prefixState]
    · simp [prefixState, sourceStarPoint, MvPolynomial.eval_X]
  cases a with
  | unitX =>
      simp [axiomPolynomial, sourceStarPoint, starPoint]
      exact ZModModule.add_self 1
  | starBranch j => simp [axiomPolynomial, sourceStarPoint, starPoint]
  | wideFallback => simp [axiomPolynomial, sourceStarPoint, starPoint, hprod]
  | prefixZImpliesPrevious j =>
      simp [axiomPolynomial, sourceStarPoint, starPoint, hprefix]
      exact ZModModule.add_self 1
  | prefixZImpliesNotY j => simp [axiomPolynomial, sourceStarPoint, starPoint]
  | prefixPreviousAndNotYImpliesZ j =>
      simp [axiomPolynomial, sourceStarPoint, starPoint, hprefix]
      rw [ZModModule.add_self 1]
      simp
  | boolean v => simp [axiomPolynomial, sourceStarPoint, starPoint, bool_eval]
where
  bool_eval (a : F2) : a ^ 2 + a = 0 := by
    fin_cases a <;> decide


theorem eval_axiomSubstitution_star {m : ℕ} (y : Fin m → F2)
    (hy : ∃ i, y i ≠ 0) (C : IPSInput m) :
    MvPolynomial.eval (sourceStarPoint y) (axiomSubstitution C) =
      MvPolynomial.eval₂ (RingHom.id F2) (starPoint y) C := by
  unfold axiomSubstitution
  change MvPolynomial.eval (sourceStarPoint y)
      (MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim (fun v : SourceVar m => (X v : SourcePoly m))
          (axiomPolynomial m)) C) =
    MvPolynomial.eval₂ (RingHom.id F2) (starPoint y) C
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff :
      (MvPolynomial.eval (sourceStarPoint y)).comp MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  have hvars :
      (MvPolynomial.eval (sourceStarPoint y)) ∘
          (Sum.elim (fun v : SourceVar m => (X v : SourcePoly m))
            (axiomPolynomial m)) = starPoint y := by
    funext v
    cases v with
    | inl v => cases v <;> simp [sourceStarPoint, starPoint, MvPolynomial.eval_X]
    | inr a => exact starPoint_axiom_agree y hy a
  rw [hcoeff, hvars]
theorem star_refutation_pointwise {m : ℕ} (C : IPSInput m)
    (hC : isIPSCertificate C) (y : Fin m → F2) :
    MvPolynomial.eval₂ (RingHom.id F2) (starPoint y) C =
      if ∀ i, y i = 0 then 0 else 1 := by
  classical
  by_cases hzero : ∀ i, y i = 0
  · have hz := congrArg (MvPolynomial.eval (sourceStarPoint y)) hC.1
    rw [eval_zeroPlaceholder_star] at hz
    have hsource : MvPolynomial.eval₂ (RingHom.id F2) (zeroStarPoint y) C = 0 := by
      simpa using hz
    have hpoints : zeroStarPoint y = starPoint y := by
      funext v
      cases v with
      | inl v => cases v <;> simp [zeroStarPoint, starPoint, sourceStarPoint, hzero]
      | inr a => cases a <;> simp [zeroStarPoint, starPoint, hzero]
    rw [← hpoints]
    simpa [hzero] using hsource
  · have hnonzero : ∃ i, y i ≠ 0 := by
      by_contra h
      push Not at h
      exact hzero h
    have hi := congrArg (MvPolynomial.eval (sourceStarPoint y)) hC.2
    rw [eval_axiomSubstitution_star y hnonzero C] at hi
    simpa [hzero] using hi

/-- The OR function has odd support on a nonempty Boolean cube. -/
theorem star_sum_or (m : ℕ) (hm : 1 ≤ m) :
    (∑ y : Fin m → F2, if ∀ i, y i = 0 then (0 : F2) else 1) = 1 := by
  classical
  have hzero (y : Fin m → F2) : (∀ i, y i = 0) ↔ y = 0 := by
    constructor
    · intro hy
      funext i
      exact hy i
    · intro hy i
      rw [hy]
      simp
  have hcardNat :
      (Finset.univ.filter fun y : Fin m → F2 => y ≠ 0).card =
        ∑ y : Fin m → F2, if y ≠ 0 then 1 else 0 := by
    simpa using (Finset.card_filter (fun y : Fin m → F2 => y ≠ 0) Finset.univ)
  have hcard :
      (∑ y : Fin m → F2, if y ≠ 0 then (1 : F2) else 0) =
        ((Finset.univ.filter fun y : Fin m → F2 => y ≠ 0).card : F2) := by
    rw [hcardNat, Nat.cast_sum]
    simp
  have hcount : (Finset.univ.filter fun y : Fin m → F2 => y ≠ 0).card = 2 ^ m - 1 := by
    rw [Finset.filter_ne' Finset.univ 0]
    simp [Fintype.card_fun, F2]
  have hcast : ((2 ^ m - 1 : ℕ) : F2) = 1 := by
    have hle : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.natCast_self]
    simp [show m ≠ 0 by omega, ZModModule.neg_eq_self]
  have hsum :
      (∑ y : Fin m → F2, if ∀ i, y i = 0 then (0 : F2) else 1) =
        ∑ y : Fin m → F2, if y ≠ 0 then (1 : F2) else 0 := by
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hnot : ¬∀ i, y i = 0 := fun hall => hy0 ((hzero y).mp hall)
      simp [hy0, hnot]
  calc
    _ = ∑ y : Fin m → F2, if y ≠ 0 then (1 : F2) else 0 := hsum
    _ = ((Finset.univ.filter fun y : Fin m → F2 => y ≠ 0).card : F2) := hcard
    _ = ((2 ^ m - 1 : ℕ) : F2) := by rw [hcount]
    _ = 1 := hcast

/-- Every monomial of degree less than m misses all three slots in some star group. -/
theorem monomial_missing_star_slots {m : ℕ} (C : IPSInput m)
    (e : (Sum (SourceVar m) (AxiomTag m)) →₀ ℕ) (he : e ∈ C.support)
    (hdeg : C.totalDegree < m) :
    ∃ i : Fin m, e (.inl (.y i)) = 0 ∧
      e (.inr (.starBranch i)) = 0 ∧ e (.inr (.prefixZImpliesNotY i)) = 0 := by
  classical
  let slot (p : Fin m × Fin 3) : Sum (SourceVar m) (AxiomTag m) :=
    match p.2.val with
    | 0 => .inl (.y p.1)
    | 1 => .inr (.starBranch p.1)
    | _ => .inr (.prefixZImpliesNotY p.1)
  have htotal : (e.sum fun _ k => k) ≤ C.totalDegree := MvPolynomial.le_totalDegree he
  have hinj : Function.Injective slot := by
    intro a b hab
    rcases a with ⟨i, j⟩
    rcases b with ⟨i', j'⟩
    fin_cases j <;> fin_cases j' <;> simp [slot] at hab ⊢ <;> aesop
  by_contra hnone
  push Not at hnone
  have hlow : m ≤ ∑ i : Fin m,
      (e (.inl (.y i)) + e (.inr (.starBranch i)) + e (.inr (.prefixZImpliesNotY i))) := by
    calc
      m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m,
          (e (.inl (.y i)) + e (.inr (.starBranch i)) + e (.inr (.prefixZImpliesNotY i))) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := hnone i
        omega
  have hslots :
      (∑ p : Fin m × Fin 3, e (slot p)) =
        ∑ i : Fin m,
          (e (.inl (.y i)) + e (.inr (.starBranch i)) + e (.inr (.prefixZImpliesNotY i))) := by
    rw [Fintype.sum_prod_type]
    simp [slot, Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm]
  have hbound : (∑ p : Fin m × Fin 3, e (slot p)) ≤ e.sum fun _ k => k := by
    calc
      (∑ p : Fin m × Fin 3, e (slot p)) =
          ∑ v ∈ Finset.univ.image slot, e v := by
            rw [Finset.sum_image (fun a ha b hb h => hinj h)]
      _ ≤ ∑ v ∈ (Finset.univ : Finset (Sum (SourceVar m) (AxiomTag m))), e v :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun _ _ => Finset.mem_univ _)
      _ = e.sum (fun _ k => k) := by
        symm
        exact Finsupp.sum_fintype e (fun _ k => k) (by intro _; rfl)
  have hpair : m ≤ e.sum (fun _ k => k) := by
    calc
      m ≤ ∑ i : Fin m,
          (e (.inl (.y i)) + e (.inr (.starBranch i)) + e (.inr (.prefixZImpliesNotY i))) := hlow
      _ = ∑ p : Fin m × Fin 3, e (slot p) := hslots.symm
      _ ≤ e.sum (fun _ k => k) := hbound
  omega

theorem star_missing_slot_sum_zero {m : ℕ} (i : Fin m) (e : (Sum (SourceVar m) (AxiomTag m)) →₀ ℕ)
    (c : F2) (hsource : e (.inl (.y i)) = 0)
    (hbranch : e (.inr (.starBranch i)) = 0)
    (hprefix : e (.inr (.prefixZImpliesNotY i)) = 0) :
    (∑ y : Fin m → F2, MvPolynomial.eval₂ (RingHom.id F2) (starPoint y)
      (MvPolynomial.monomial e c)) = 0 := by
  classical
  let flip (y : Fin m → F2) := Function.update y i (y i + 1)
  have hinvol (y : Fin m → F2) : flip (flip y) = y := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [flip]
      calc
        (y i + 1) + 1 = y i + (1 + 1) := by ac_rfl
        _ = y i := by rw [ZModModule.add_self 1]; simp
    · simp [flip, hji]
  have hne (y : Fin m → F2) : flip y ≠ y := by
    intro h
    have hv := congrArg (fun f : Fin m → F2 => f i) h
    have hone : (1 : F2) = 0 := by
      have hv' : y i + 1 = y i + 0 := by simpa [flip] using hv
      exact add_left_cancel hv'
    exact one_ne_zero hone
  have hmon (y : Fin m → F2) :
      MvPolynomial.eval₂ (RingHom.id F2) (starPoint (flip y))
          (MvPolynomial.monomial e c) =
        MvPolynomial.eval₂ (RingHom.id F2) (starPoint y)
          (MvPolynomial.monomial e c) := by
    rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
    congr 1
    apply Finsupp.prod_congr
    intro v hv
    cases v with
    | inl v =>
        cases v with
        | x => simp [starPoint, flip]
        | p j => simp [starPoint, flip]
        | y j =>
            by_cases hji : j = i
            · subst j
              have hne' := Finsupp.mem_support_iff.mp hv
              rw [hsource] at hne'
              exact (hne' rfl).elim
            · simp [starPoint, flip, hji]
    | inr a =>
        cases a with
        | unitX => simp [starPoint, flip]
        | starBranch j =>
            by_cases hji : j = i
            · subst j
              have hne' := Finsupp.mem_support_iff.mp hv
              rw [hbranch] at hne'
              exact (hne' rfl).elim
            · simp [starPoint, flip, hji]
        | prefixZImpliesNotY j =>
            by_cases hji : j = i
            · subst j
              have hne' := Finsupp.mem_support_iff.mp hv
              rw [hprefix] at hne'
              exact (hne' rfl).elim
            · simp [starPoint, flip, hji]
        | wideFallback => simp [starPoint, flip]
        | prefixZImpliesPrevious j => simp [starPoint, flip]
        | prefixPreviousAndNotYImpliesZ j => simp [starPoint, flip]
        | boolean v => simp [starPoint, flip]
  apply Finset.sum_ninvolution (g := flip)
  · intro y
    rw [hmon]
    exact ZModModule.add_self _
  · intro y hy hnot
    exact hne y hnot
  · intro y
    exact Finset.mem_univ _
  · intro y
    exact hinvol y

theorem star_degree_lower_bound :
    ∀ m : ℕ, 1 ≤ m → ∀ C : IPSInput m, isIPSCertificate C →
      m ≤ jointSemanticDegree C := by
  intro m hm C hC
  classical
  by_contra hnot
  have hdeg : C.totalDegree < m := Nat.lt_of_not_ge hnot
  have hsumOne :
      (∑ y : Fin m → F2, MvPolynomial.eval₂ (RingHom.id F2) (starPoint y) C) = 1 := by
    simpa only [star_refutation_pointwise C hC] using star_sum_or m hm
  have hsumZero :
      (∑ y : Fin m → F2, MvPolynomial.eval₂ (RingHom.id F2) (starPoint y) C) = 0 := by
    rw [MvPolynomial.as_sum C]
    simp only [MvPolynomial.eval₂_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e he
    have hmono := monomial_missing_star_slots C e he hdeg
    obtain ⟨i, hsource, hbranch, hprefix⟩ := hmono
    exact star_missing_slot_sum_zero i e (MvPolynomial.coeff e C) hsource hbranch hprefix
  rw [hsumZero] at hsumOne
  exact zero_ne_one hsumOne

#print axioms star_degree_lower_bound
private def ltSet (m : ℕ) (i : Fin (m + 1)) : Finset (Fin m) :=
  Finset.univ.filter (fun j => j.val < i.val)

private theorem ltSet_step (m : ℕ) (i : Fin m) :
    ltSet m i.succ = insert i (ltSet m i.castSucc) := by
  ext j
  simp only [ltSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  simp only [Fin.ext_iff]
  change j.val < i.val + 1 ↔ j.val = i.val ∨ j.val < i.val
  omega

private noncomputable def prefixGateFn (m : ℕ) (i : Fin (m + 1)) : IPSInput m :=
  ∏ j ∈ ltSet m i, (1 + X (Sum.inl (SourceVar.y j)))

private noncomputable def accumulatorFn (m : ℕ) (i : Fin (m + 1)) : IPSInput m :=
  X (Sum.inr AxiomTag.unitX) + X (Sum.inr AxiomTag.wideFallback) +
    ∑ j ∈ ltSet m i,
      X (Sum.inr (AxiomTag.starBranch j)) * prefixGateFn m j.castSucc

private theorem prefixGateFn_zero (m : ℕ) : prefixGateFn m 0 = 1 := by
  simp [prefixGateFn, ltSet]

private theorem prefixGateFn_step (m : ℕ) (i : Fin m) :
    prefixGateFn m i.succ = prefixGateFn m i.castSucc *
      (1 + X (Sum.inl (SourceVar.y i))) := by
  rw [prefixGateFn, ltSet_step, Finset.prod_insert]
  · simp [prefixGateFn]
    ring
  · intro hi
    have := Finset.mem_filter.mp hi
    simp [ltSet] at hi

private theorem accumulatorFn_zero (m : ℕ) :
    accumulatorFn m 0 = X (Sum.inr AxiomTag.unitX) + X (Sum.inr AxiomTag.wideFallback) := by
  simp [accumulatorFn, ltSet]

private theorem accumulatorFn_step (m : ℕ) (i : Fin m) :
    accumulatorFn m i.succ = accumulatorFn m i.castSucc +
      X (Sum.inr (AxiomTag.starBranch i)) * prefixGateFn m i.castSucc := by
  rw [accumulatorFn, accumulatorFn, ltSet_step, Finset.sum_insert]
  · simp [add_assoc, add_left_comm, add_comm]
  · intro hi
    have := Finset.mem_filter.mp hi
    simp [ltSet] at hi

noncomputable def prefixCertificateDAG (m : ℕ) : PrefixCertificateDAG m where
  prefixGate := prefixGateFn m
  accumulator := accumulatorFn m
  prefixZero := prefixGateFn_zero m
  prefixStep := prefixGateFn_step m
  accumulatorZero := accumulatorFn_zero m
  accumulatorStep := accumulatorFn_step m


theorem prefixCertificateDAG_gateCount_le (m : ℕ) :
    (prefixCertificateDAG m).gateCount ≤ 4 * m + 2 := by
  simp [PrefixCertificateDAG.gateCount]

theorem prefixCertificateDAG_zeroSubstitution (m : ℕ) :
    zeroPlaceholderSubstitution (prefixCertificateDAG m).output = 0 := by
  simp [PrefixCertificateDAG.output, prefixCertificateDAG, accumulatorFn,
    zeroPlaceholderSubstitution]

private noncomputable def actualPrefix (m : ℕ) (i : Fin (m + 1)) : SourcePoly m :=
  ∏ j ∈ ltSet m i, (1 + X (SourceVar.y j))

private theorem axiomSubstitution_prefixGate (m : ℕ) (i : Fin (m + 1)) :
    axiomSubstitution (prefixGateFn m i) = actualPrefix m i := by
  simp [axiomSubstitution, prefixGateFn, actualPrefix]

private theorem actualPrefix_zero (m : ℕ) : actualPrefix m 0 = 1 := by
  simp [actualPrefix, ltSet]

private theorem actualPrefix_step (m : ℕ) (i : Fin m) :
    actualPrefix m i.succ =
      actualPrefix m i.castSucc * (1 + X (SourceVar.y i)) := by
  rw [actualPrefix, ltSet_step, Finset.prod_insert]
  · rw [actualPrefix]
    ring
  · intro hi
    simp [ltSet] at hi

private noncomputable def actualBranchSum (m : ℕ) (i : Fin (m + 1)) : SourcePoly m :=
  ∑ j ∈ ltSet m i,
    X SourceVar.x * X (SourceVar.y j) * actualPrefix m j.castSucc

private theorem actualBranchSum_telescopes (m : ℕ) (i : Fin (m + 1)) :
    actualBranchSum m i = X SourceVar.x * (1 + actualPrefix m i) := by
  induction i using Fin.induction with
  | zero =>
    have hplus : (1 : SourcePoly m) + 1 = 0 := by
      calc
        (1 : SourcePoly m) + 1 = C ((1 : F2) + 1) := by simp
        _ = 0 := by rw [show (1 : F2) + 1 = 0 by decide, C_0]
    simp [actualBranchSum, actualPrefix, ltSet, hplus]
  | succ i ih =>
    rw [actualBranchSum, ltSet_step, Finset.sum_insert]
    · rw [actualPrefix_step]
      change X SourceVar.x * X (SourceVar.y i) *
          actualPrefix m i.castSucc + actualBranchSum m i.castSucc =
        X SourceVar.x *
          (1 + actualPrefix m i.castSucc * (1 + X (SourceVar.y i)))
      rw [ih]
      ring
    · intro hi
      simp [ltSet] at hi

private theorem axiomSubstitution_accumulator (m : ℕ) (i : Fin (m + 1)) :
    axiomSubstitution (accumulatorFn m i) =
      axiomPolynomial m AxiomTag.unitX + axiomPolynomial m AxiomTag.wideFallback +
        actualBranchSum m i := by
  simp [axiomSubstitution, accumulatorFn, actualBranchSum, prefixGateFn,
    actualPrefix, axiomPolynomial]
private theorem actualPrefix_last (m : ℕ) :
    actualPrefix m (Fin.last m) = ∏ j : Fin m, (1 + X (SourceVar.y j)) := by
  simp [actualPrefix, ltSet]

theorem prefixCertificateDAG_axiomSubstitution (m : ℕ) :
    axiomSubstitution (prefixCertificateDAG m).output = 1 := by
  rw [PrefixCertificateDAG.output, prefixCertificateDAG,
    axiomSubstitution_accumulator, actualBranchSum_telescopes, actualPrefix_last]
  simp [axiomPolynomial]
  have htwo : (2 : SourcePoly m) = 0 := by
    calc
      (2 : SourcePoly m) = C (2 : F2) := (map_natCast C 2).symm
      _ = C 0 := congrArg C (show (2 : F2) = 0 by decide)
      _ = 0 := C_0
  ring_nf
  rw [htwo]
  simp

private theorem prefixGate_degree (m : ℕ) (i : Fin (m + 1)) :
    (prefixGateFn m i).totalDegree ≤ i.val := by
  calc
    (prefixGateFn m i).totalDegree ≤
        ∑ j ∈ ltSet m i, (1 + X (Sum.inl (SourceVar.y j))).totalDegree :=
      totalDegree_finsetProd _ _
    _ ≤ ∑ j ∈ ltSet m i, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hdeg : (1 + X (Sum.inl (SourceVar.y j)) : IPSInput m).totalDegree ≤ 1 := by
        calc
          _ ≤ max (MvPolynomial.totalDegree (1 : IPSInput m))
              (MvPolynomial.totalDegree (X (Sum.inl (SourceVar.y j)))) :=
            totalDegree_add _ _
          _ ≤ 1 := by simp
      exact hdeg
    _ = (ltSet m i).card := by simp
    _ = i.val := by
      simp [ltSet, Fin.card_filter_val_lt, Nat.min_eq_right i.is_le]

private theorem branchTerm_degree (m : ℕ) (j : Fin m) :
    ((X (Sum.inr (AxiomTag.starBranch j)) *
      prefixGateFn m j.castSucc : IPSInput m)).totalDegree ≤ j.val + 1 := by
  calc
    _ ≤ (X (Sum.inr (AxiomTag.starBranch j))).totalDegree +
        (prefixGateFn m j.castSucc).totalDegree := totalDegree_mul _ _
    _ ≤ j.val + 1 := by
      have hp := prefixGate_degree m j.castSucc
      simp only [Fin.val_castSucc] at hp
      have hx : MvPolynomial.totalDegree
          (X (Sum.inr (AxiomTag.starBranch j)) : IPSInput m) = 1 := by
        simp
      omega

theorem prefixCertificateDAG_degree_le (m : ℕ) (hm : 1 ≤ m) :
    jointSemanticDegree (prefixCertificateDAG m).output ≤ m := by
  change (accumulatorFn m (Fin.last m)).totalDegree ≤ m
  rw [accumulatorFn]
  have hsum :
      MvPolynomial.totalDegree
        (∑ j ∈ ltSet m (Fin.last m),
          X (Sum.inr (AxiomTag.starBranch j)) * prefixGateFn m j.castSucc : IPSInput m)
        ≤ m := by
    apply totalDegree_finsetSum_le
    intro j hj
    have hjval := (Finset.mem_filter.mp hj).2
    exact (branchTerm_degree m j).trans (by omega)
  have hbase :
      MvPolynomial.totalDegree
        (X (Sum.inr AxiomTag.unitX) + X (Sum.inr AxiomTag.wideFallback) : IPSInput m)
        ≤ 1 := by
    calc
      _ ≤ max (X (Sum.inr AxiomTag.unitX)).totalDegree
          (X (Sum.inr AxiomTag.wideFallback)).totalDegree := totalDegree_add _ _
      _ = 1 := by simp
  calc
    _ ≤ max
        (MvPolynomial.totalDegree
          (X (Sum.inr AxiomTag.unitX) + X (Sum.inr AxiomTag.wideFallback) : IPSInput m))
        (MvPolynomial.totalDegree
          (∑ j ∈ ltSet m (Fin.last m),
            X (Sum.inr (AxiomTag.starBranch j)) * prefixGateFn m j.castSucc : IPSInput m)) :=
      totalDegree_add _ _
    _ ≤ max 1 m :=
      max_le (by omega) (le_trans hsum (Nat.le_max_right 1 m))
    _ ≤ m := max_le (by omega) le_rfl

theorem prefixCertificateDAG_upper (m : ℕ) (hm : 1 ≤ m) :
    isIPSCertificate (prefixCertificateDAG m).output ∧
      jointSemanticDegree (prefixCertificateDAG m).output ≤ m ∧
      (prefixCertificateDAG m).gateCount ≤ 4 * m + 2 := by
  exact ⟨⟨prefixCertificateDAG_zeroSubstitution m,
    prefixCertificateDAG_axiomSubstitution m⟩,
    prefixCertificateDAG_degree_le m hm,
    prefixCertificateDAG_gateCount_le m⟩

end P06StarDefinitions

theorem solution : P06StarDefinitions.exactStarDegreeStatement := by
  intro m hm
  have hlower := P06StarDefinitions.star_degree_lower_bound m hm
  have hupper := P06StarDefinitions.prefixCertificateDAG_upper m hm
  refine ⟨hlower, P06StarDefinitions.prefixCertificateDAG m, hupper.1, ?_, hupper.2.2⟩
  exact Nat.le_antisymm hupper.2.1 (hlower _ hupper.1)
