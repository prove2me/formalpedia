-- Prove2me | solution 1 for P06_TwoSignatureQuotientCompactIPS
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T19:07:03.208364+00:00
-- url     : https://prove2.me/submissions/93c5a2f0-c825-453d-b2ea-ff58b49af871

import Definitions.hex_a2.hex_55.Def_P06_TwoSignatureCompactQuotientModel
import Theorems.hex_9a.hex_b5.Thm_P06_TwoSignatureQuotient2SAT
import Theorems.hex_24.hex_86.Thm_P06_TwoSatCompactIPSCertificate

noncomputable section
open scoped Classical
open BalancedImplicationsLinearMass

namespace ExplicitSignatureQuotient
theorem formula_width {n : ℕ} (U : Fin n → Bool → Prop)
    (B : Fin n → Bool → Fin n → Bool → Prop) :
    ∀ c ∈ forbiddenFormula U B, c.card ≤ 2 := by
  intro c hc
  simp only [forbiddenFormula, List.mem_append, List.mem_map] at hc
  rcases hc with h | h
  · obtain ⟨p, _, rfl⟩ := h
    simp [unaryClause]
  · obtain ⟨p, _, rfl⟩ := h
    exact Finset.card_le_two

theorem unary_satisfied {n : ℕ} (a : Fin n → Bool) (p : Fin n × Bool) :
    (∃ l ∈ unaryClause p, a l.1 = l.2) ↔ a p.1 ≠ p.2 := by
  rcases p with ⟨i, b⟩
  cases h : a i <;> cases b <;> simp [unaryClause, h]

theorem pair_satisfied {n : ℕ} (a : Fin n → Bool) (p : PairIndex n) :
    (∃ l ∈ pairClause p, a l.1 = l.2) ↔ a p.1.1 ≠ p.1.2 ∨ a p.2.1 ≠ p.2.2 := by
  rcases p with ⟨⟨i, b⟩, ⟨j, d⟩⟩
  cases hi : a i <;> cases hj : a j <;> cases b <;> cases d <;> simp [pairClause, hi, hj]

theorem formula_sat_iff {n : ℕ} (U : Fin n → Bool → Prop)
    (B : Fin n → Bool → Fin n → Bool → Prop) (a : Fin n → Bool) :
    TwoSatImplicationPaths.IsSatisfying (forbiddenFormula U B) a ↔
      (∀ i b, U i b → a i ≠ b) ∧
      (∀ i b j d, B i b j d → a i ≠ b ∨ a j ≠ d) := by
  constructor
  · intro h
    constructor
    · intro i b hu
      apply (unary_satisfied a (i,b)).1
      apply h (unaryClause (i,b))
      simp only [forbiddenFormula, List.mem_append, List.mem_map]
      left
      refine ⟨(i,b), ?_, rfl⟩
      simpa only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] using hu
    · intro i b j d hb
      apply (pair_satisfied a ((i,b),(j,d))).1
      apply h (pairClause ((i,b),(j,d)))
      simp only [forbiddenFormula, List.mem_append, List.mem_map]
      right
      refine ⟨((i,b),(j,d)), ?_, rfl⟩
      simpa only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] using hb
  · rintro ⟨hu, hb⟩ c hc
    simp only [forbiddenFormula, List.mem_append, List.mem_map] at hc
    rcases hc with h | h
    · obtain ⟨p, hp, rfl⟩ := h
      have hp' : U p.1 p.2 := by simpa using hp
      exact (unary_satisfied a p).2 (hu p.1 p.2 hp')
    · obtain ⟨p, hp, rfl⟩ := h
      have hp' : B p.1.1 p.1.2 p.2.1 p.2.2 := by simpa using hp
      exact (pair_satisfied a p).2 (hb p.1.1 p.1.2 p.2.1 p.2.2 hp')


theorem quotient_formula_sat_iff {V I : Type*} [Fintype I]
    (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
    (wide : I → List (TwoSignatureReduction.Literal V))
    (code : I → TwoSignatureReduction.Literal V → Bool)
    (a : Fin (Fintype.card I) → Bool) :
    TwoSatImplicationPaths.IsSatisfying (quotientFormula h wide code) a ↔
      TwoSignatureReduction.Quotient2CNFSat h wide code (fun i => a (Fintype.equivFin I i)) := by
  rw [quotientFormula, formula_sat_iff]
  unfold TwoSignatureReduction.Quotient2CNFSat
  constructor
  · rintro ⟨hu, hb⟩
    constructor
    · intro i b hbad
      have hforbid := hu (Fintype.equivFin I i) b (by simpa using hbad)
      simpa using hforbid
    · intro i j hij b d hbad
      have hforbid := hb (Fintype.equivFin I i) b (Fintype.equivFin I j) d
        (by simpa using And.intro hij hbad)
      simpa using hforbid
  · rintro ⟨hu, hb⟩
    constructor
    · intro k b hbad
      have hforbid := hu ((Fintype.equivFin I).symm k) b hbad
      simpa using hforbid
    · intro k b l d hbad
      have hforbid := hb ((Fintype.equivFin I).symm k) ((Fintype.equivFin I).symm l)
        hbad.1 b d hbad.2
      simpa using hforbid

theorem wide_sat_iff_formula_sat {V I : Type*} [Fintype I] [DecidableEq V]
    (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
    (wide : I → List (TwoSignatureReduction.Literal V))
    (hbase : ∃ x : V → Bool, TwoSignatureReduction.BinaryCoreSat h x)
    (code : I → TwoSignatureReduction.Literal V → Bool)
    (hfaith : TwoSignatureReduction.SignatureFaithfulCode h wide code) :
    TwoSignatureReduction.WideFormulaSat h wide ↔
      ∃ a, TwoSatImplicationPaths.IsSatisfying (quotientFormula h wide code) a := by
  rw [P06_TwoSignatureQuotient2SAT h wide hbase code hfaith]
  constructor
  · rintro ⟨bit, hbit⟩
    refine ⟨fun k => bit ((Fintype.equivFin I).symm k), ?_⟩
    apply (quotient_formula_sat_iff h wide code _).2
    simpa using hbit
  · rintro ⟨a, ha⟩
    exact ⟨fun i => a (Fintype.equivFin I i),
      (quotient_formula_sat_iff h wide code a).1 ha⟩

/-- An unsatisfiable two-signature instance has a compact certificate for
its explicit equisatisfiable 2-CNF quotient, not yet for the original formula. -/
theorem quotient_compact_certificate :
    ∃ C : ℕ, ∀ {V I : Type*} [Fintype I] [DecidableEq V]
      (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
      (wide : I → List (TwoSignatureReduction.Literal V))
      (hbase : ∃ x : V → Bool, TwoSignatureReduction.BinaryCoreSat h x)
      (code : I → TwoSignatureReduction.Literal V → Bool),
      TwoSignatureReduction.SignatureFaithfulCode h wide code →
      (TwoSignatureReduction.WideFormulaSat h wide ↔
        ∃ a, TwoSatImplicationPaths.IsSatisfying (quotientFormula h wide code) a) ∧
      (¬ TwoSignatureReduction.WideFormulaSat h wide →
        ∃ c : ArithmeticCircuit (Fintype.card I) (quotientFormula h wide code).length,
          IsPlaceholderLinearIPSCertificate
            (TwoSatIndexedBridge.indexedFormula (quotientFormula h wide code))
            (sourceDegreeBound (2 * Fintype.card I)) c.output ∧
          c.gateCount ≤ C * (Fintype.card I + 1)) := by
  obtain ⟨C, hcert⟩ := P06_TwoSatCompactIPSCertificate
  refine ⟨C, ?_⟩
  intro V I _ _ h wide hbase code hfaith
  have hequiv := wide_sat_iff_formula_sat h wide hbase code hfaith
  refine ⟨hequiv, ?_⟩
  intro hunsat
  apply hcert (quotientFormula h wide code)
  · unfold quotientFormula
    exact formula_width _ _
  · intro hs
    exact hunsat (hequiv.mpr hs)


end ExplicitSignatureQuotient

theorem solution : ExplicitSignatureQuotient.Statement :=
  ExplicitSignatureQuotient.quotient_compact_certificate

#print axioms solution
