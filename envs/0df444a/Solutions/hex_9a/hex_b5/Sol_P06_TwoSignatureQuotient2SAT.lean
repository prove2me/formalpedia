-- Prove2me | solution 1 for P06_TwoSignatureQuotient2SAT
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T08:57:49.745022+00:00
-- url     : https://prove2.me/submissions/2fe196da-7760-4016-b8ff-f2bf6fbe2209

import Definitions.hex_9f.hex_9f.Def_P06_TwoSignatureQuotientModel

namespace TwoSignatureReduction

theorem majorityBool_true_iff (a b c : Bool) :
    majorityBool a b c = true ↔
      (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨
      (b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem majorityBool_neg (a b c : Bool) :
    majorityBool (!a) (!b) (!c) = !majorityBool a b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem literalValue_majority {V : Type*} (x y z : V → Bool)
    (l : Literal V) :
    literalValue (majorityAssignment x y z) l =
      majorityBool (literalValue x l) (literalValue y l) (literalValue z l) := by
  rcases l with ⟨v, polarity⟩
  cases polarity <;> simp [literalValue, majorityAssignment, majorityBool_neg]

theorem majority_clause (a₁ a₂ a₃ b₁ b₂ b₃ : Bool)
    (h₁ : a₁ = true ∨ b₁ = true)
    (h₂ : a₂ = true ∨ b₂ = true)
    (h₃ : a₃ = true ∨ b₃ = true) :
    majorityBool a₁ a₂ a₃ = true ∨ majorityBool b₁ b₂ b₃ = true := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;>
    cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp_all [majorityBool]

theorem binaryCoreSat_majority {V : Type*}
    (h : List (Literal V × Literal V)) (x y z : V → Bool)
    (hx : BinaryCoreSat h x) (hy : BinaryCoreSat h y)
    (hz : BinaryCoreSat h z) :
    BinaryCoreSat h (majorityAssignment x y z) := by
  intro clause hclause
  have hmaj := majority_clause
    (literalValue x clause.1) (literalValue y clause.1) (literalValue z clause.1)
    (literalValue x clause.2) (literalValue y clause.2) (literalValue z clause.2)
    (hx clause hclause) (hy clause hclause) (hz clause hclause)
  simpa [literalValue_majority] using hmaj

theorem coreCompatible_symmetric {V : Type*}
    (h : List (Literal V × Literal V)) (p q : Literal V) :
    CoreCompatible h p q → CoreCompatible h q p := by
  rintro ⟨x, hcore, hp, hq⟩
  exact ⟨x, hcore, hq, hp⟩

theorem notCoreCompatible_symmetric {V : Type*}
    (h : List (Literal V × Literal V)) (p q : Literal V) :
    (¬ CoreCompatible h p q ↔ ¬ CoreCompatible h q p) := by
  constructor
  · intro hbad hgood
    exact hbad (coreCompatible_symmetric h q p hgood)
  · intro hbad hgood
    exact hbad (coreCompatible_symmetric h p q hgood)

theorem pairwiseCompatible_jointlySatisfiable {V : Type*}
    (h : List (Literal V × Literal V))
    (hbase : ∃ x : V → Bool, BinaryCoreSat h x)
    (S : Finset (Literal V))
    (hpw : ∀ p, p ∈ S → ∀ q, q ∈ S → CoreCompatible h p q) :
    JointlySatisfiable h S := by
  classical
  let P : Finset (Literal V) → Prop := fun T =>
    (∀ p, p ∈ T → ∀ q, q ∈ T → CoreCompatible h p q) →
      JointlySatisfiable h T
  have aux : ∀ T, P T := by
    intro T
    refine Finset.strongInduction (p := P) ?_ T
    intro U ih hpwU
    by_cases hsmall : U.card ≤ 2
    · have hcases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
      rcases hcases with hz | hone | htwo
      · have hU : U = ∅ := Finset.card_eq_zero.mp hz
        obtain ⟨x, hx⟩ := hbase
        refine ⟨x, hx, ?_⟩
        intro p hp
        simp [hU] at hp
      · obtain ⟨a, hU⟩ := Finset.card_eq_one.mp hone
        obtain ⟨x, hx, hpa, _⟩ := hpwU a (by simp [hU]) a (by simp [hU])
        refine ⟨x, hx, ?_⟩
        intro p hp
        have : p = a := by simpa [hU] using hp
        simpa [this] using hpa
      · obtain ⟨a, b, hab, hU⟩ := Finset.card_eq_two.mp htwo
        obtain ⟨x, hx, hpa, hpb⟩ := hpwU a (by simp [hU]) b (by simp [hU])
        refine ⟨x, hx, ?_⟩
        intro p hp
        have hp' : p = a ∨ p = b := by simpa [hU] using hp
        rcases hp' with rfl | rfl
        · exact hpa
        · exact hpb
    · have hbig : 2 < U.card := by omega
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
        Finset.two_lt_card.mp hbig
      have hpwA : ∀ p, p ∈ U.erase a → ∀ q, q ∈ U.erase a →
          CoreCompatible h p q := by
        intro p hp q hq
        exact hpwU p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq)
      have hpwB : ∀ p, p ∈ U.erase b → ∀ q, q ∈ U.erase b →
          CoreCompatible h p q := by
        intro p hp q hq
        exact hpwU p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq)
      have hpwC : ∀ p, p ∈ U.erase c → ∀ q, q ∈ U.erase c →
          CoreCompatible h p q := by
        intro p hp q hq
        exact hpwU p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq)
      obtain ⟨xa, hxa, hxaAll⟩ :=
        ih (U.erase a) (Finset.erase_ssubset ha) hpwA
      obtain ⟨xb, hxb, hxbAll⟩ :=
        ih (U.erase b) (Finset.erase_ssubset hb) hpwB
      obtain ⟨xc, hxc, hxcAll⟩ :=
        ih (U.erase c) (Finset.erase_ssubset hc) hpwC
      let x := majorityAssignment xa xb xc
      refine ⟨x, binaryCoreSat_majority h xa xb xc hxa hxb hxc, ?_⟩
      intro p hp
      rw [literalValue_majority]
      by_cases hpa : p = a
      · subst p
        have hxb' := hxbAll a (Finset.mem_erase.mpr ⟨hab, ha⟩)
        have hxc' := hxcAll a (Finset.mem_erase.mpr ⟨hac, ha⟩)
        exact (majorityBool_true_iff _ _ _).2
          (Or.inr (Or.inr ⟨hxb', hxc'⟩))
      · by_cases hpb : p = b
        · subst p
          have hxa' := hxaAll b (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
          have hxc' := hxcAll b (Finset.mem_erase.mpr ⟨hbc, hb⟩)
          exact (majorityBool_true_iff _ _ _).2
            (Or.inr (Or.inl ⟨hxa', hxc'⟩))
        · by_cases hpc : p = c
          · subst p
            have hxa' := hxaAll c (Finset.mem_erase.mpr ⟨hac.symm, hc⟩)
            have hxb' := hxbAll c (Finset.mem_erase.mpr ⟨hbc.symm, hc⟩)
            exact (majorityBool_true_iff _ _ _).2 (Or.inl ⟨hxa', hxb'⟩)
          · have hpa' : p ≠ a := hpa
            have hpb' : p ≠ b := hpb
            have hpc' : p ≠ c := hpc
            have hxa' := hxaAll p (Finset.mem_erase.mpr ⟨hpa', hp⟩)
            have hxb' := hxbAll p (Finset.mem_erase.mpr ⟨hpb', hp⟩)
            exact (majorityBool_true_iff _ _ _).2 (Or.inl ⟨hxa', hxb'⟩)
  exact aux S hpw

theorem positionSignature_unary_invariant {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (i : I) (p p' : Literal V)
    (hsig : PositionSignature h wide i p = PositionSignature h wide i p') :
    (¬ CoreUnaryPossible h p ↔ ¬ CoreUnaryPossible h p') := by
  exact Iff.of_eq (congrFun hsig none)

theorem positionSignature_pair_invariant {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (i j : I) (p p' q : Literal V) (hji : j ≠ i) (hq : q ∈ wide j)
    (hsig : PositionSignature h wide i p = PositionSignature h wide i p') :
    (¬ CoreCompatible h p q ↔ ¬ CoreCompatible h p' q) := by
  have hcoord := congrFun hsig (some (j, q))
  have hiff := Iff.of_eq hcoord
  simpa [PositionSignature, hji, hq] using hiff

theorem actualSignatureInvariance {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (code : I → Literal V → Bool)
    (hfaith : SignatureFaithfulCode h wide code) :
    (∀ i p p', p ∈ wide i → p' ∈ wide i → code i p = code i p' →
      (¬ CoreUnaryPossible h p ↔ ¬ CoreUnaryPossible h p')) ∧
    (∀ i p p' j q q', i ≠ j → p ∈ wide i → p' ∈ wide i →
      code i p = code i p' → q ∈ wide j → q' ∈ wide j →
      code j q = code j q' →
      (¬ CoreCompatible h p q ↔ ¬ CoreCompatible h p' q')) := by
  constructor
  · intro i p p' hp hp' hcode
    exact positionSignature_unary_invariant h wide i p p'
      ((hfaith i p p' hp hp').mp hcode)
  · intro i p p' j q q' hij hp hp' hcode hq hq' hcodeq
    have hsigi : PositionSignature h wide i p = PositionSignature h wide i p' :=
      (hfaith i p p' hp hp').mp hcode
    have hsigj : PositionSignature h wide j q = PositionSignature h wide j q' :=
      (hfaith j q q' hq hq').mp hcodeq
    have hpq := positionSignature_pair_invariant h wide i j p p' q
      hij.symm hq hsigi
    have hqp := positionSignature_pair_invariant h wide j i q q' p'
      hij hp' hsigj
    exact hpq.trans ((notCoreCompatible_symmetric h p' q).trans
      (hqp.trans (notCoreCompatible_symmetric h q' p')))

theorem binaryQuotientChoice_iff {I P : Type*}
    (avail : I → P → Prop) (signature : I → P → Bool)
    (unaryBad : I → P → Prop) (pairBad : I → P → I → P → Prop)
    (hUnary : ∀ i p q, avail i p → avail i q →
      signature i p = signature i q → (unaryBad i p ↔ unaryBad i q))
    (hPair : ∀ i p p' j q q', i ≠ j → avail i p → avail i p' →
      signature i p = signature i p' → avail j q → avail j q' →
      signature j q = signature j q' →
      (pairBad i p j q ↔ pairBad i p' j q')) :
    OriginalChoice avail signature unaryBad pairBad ↔
      BinaryQuotientChoice avail signature unaryBad pairBad := by
  constructor
  · rintro ⟨pick, ⟨hpick, hpairs⟩⟩
    refine ⟨fun i => signature i (pick i), ?_, ?_, ?_⟩
    · intro i
      exact ⟨pick i, (hpick i).1, rfl⟩
    · intro i p hav hsig
      have hbad := (hpick i).2
      intro hpbad
      exact hbad ((hUnary i p (pick i) hav (hpick i).1 hsig).mp hpbad)
    · intro i p j q hij hip his hjq hjs
      intro hpbad
      exact hpairs i j hij ((hPair i p (pick i) j q (pick j) hij hip
        (hpick i).1 his hjq (hpick j).1 hjs).mp hpbad)
  · rintro ⟨bit, hrep, hunary, hpairs⟩
    classical
    let pick : I → P := fun i => Classical.choose (hrep i)
    have hpick : ∀ i, avail i (pick i) ∧ signature i (pick i) = bit i :=
      fun i => Classical.choose_spec (hrep i)
    refine ⟨pick, ?_⟩
    constructor
    · intro i
      refine ⟨(hpick i).1, ?_⟩
      exact hunary i (pick i) (hpick i).1 (hpick i).2
    · intro i j hij
      exact hpairs i (pick i) j (pick j) hij (hpick i).1 (hpick i).2
        (hpick j).1 (hpick j).2

theorem binaryChoice_iff_quotient2CNFSat {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (code : I → Literal V → Bool)
    (hfaith : SignatureFaithfulCode h wide code) :
    BinaryQuotientChoice (fun i p => p ∈ wide i) code
      (fun _ p => ¬ CoreUnaryPossible h p)
      (fun _ p _ q => ¬ CoreCompatible h p q) ↔
    ∃ bit, Quotient2CNFSat h wide code bit := by
  classical
  constructor
  · rintro ⟨bit, hrep, hunary, hpairs⟩
    refine ⟨bit, ?_⟩
    constructor
    · intro i b hforbid hbit
      obtain ⟨p, hp, hcode⟩ := hrep i
      have hgood : CoreUnaryPossible h p :=
        Classical.not_not.mp (hunary i p hp hcode)
      exact hforbid ⟨p, hp, hcode.trans hbit, hgood⟩
    · intro i j hij b d hforbid
      obtain ⟨p, q, hp, hpc, hq, hqd, hbad⟩ := hforbid
      by_cases hbi : bit i = b
      · by_cases hdj : bit j = d
        · have hpairGood := hpairs i p j q hij hp (hpc.trans hbi.symm)
            hq (hqd.trans hdj.symm)
          exact False.elim (hbad (Classical.not_not.mp hpairGood))
        · exact Or.inr hdj
      · exact Or.inl hbi
  · rintro ⟨bit, hQ⟩
    have hrep : ∀ i, ∃ p, p ∈ wide i ∧
        code i p = bit i ∧ CoreUnaryPossible h p := by
      intro i
      by_contra hn
      have hforbid : UnaryClassForbidden h wide code i (bit i) := hn
      exact (hQ.1 i (bit i) hforbid) rfl
    refine ⟨bit, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨p, hp, hcode, hgood⟩ := hrep i
      exact ⟨p, hp, hcode⟩
    · intro i p hp hcode
      obtain ⟨p', hp', hcode', hgood⟩ := hrep i
      have hsig := (hfaith i p p' hp hp').mp (hcode.trans hcode'.symm)
      have hInv := positionSignature_unary_invariant h wide i p p' hsig
      intro hbad
      exact (hInv.mp hbad) hgood
    · intro i p j q hij hp hcode hq hcodeq
      intro hbad
      have hforbid : PairClassForbidden h wide code i j
          (code i p) (code j q) := ⟨p, q, hp, rfl, hq, rfl, hbad⟩
      have hneq := hQ.2 i j hij (code i p) (code j q) hforbid
      exact hneq.elim (fun h => h hcode.symm) (fun h => h hcodeq.symm)

theorem originalChoice_iff_wideFormulaSat {V I : Type*}
    [Fintype I] [DecidableEq V]
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (code : I → Literal V → Bool)
    (hbase : ∃ x : V → Bool, BinaryCoreSat h x) :
    OriginalChoice (fun i p => p ∈ wide i) code
      (fun _ p => ¬ CoreUnaryPossible h p)
      (fun _ p _ q => ¬ CoreCompatible h p q) ↔
    WideFormulaSat h wide := by
  classical
  constructor
  · rintro ⟨pick, ⟨hpick, hpairs⟩⟩
    let S : Finset (Literal V) := Finset.univ.image pick
    have hpair : ∀ p, p ∈ S → ∀ q, q ∈ S → CoreCompatible h p q := by
      intro p hp q hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      by_cases hij : i = j
      · subst j
        have hpossible : CoreUnaryPossible h (pick i) :=
          Classical.not_not.mp (hpick i).2
        obtain ⟨x, hx, hlit⟩ := hpossible
        exact ⟨x, hx, hlit, hlit⟩
      · exact Classical.not_not.mp (hpairs i j hij)
    obtain ⟨x, hx, hchosen⟩ :=
      pairwiseCompatible_jointlySatisfiable h hbase S hpair
    refine ⟨x, hx, ?_⟩
    intro i
    exact ⟨pick i, (hpick i).1, hchosen (pick i)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  · rintro ⟨x, hx, hwide⟩
    let pick : I → Literal V := fun i => Classical.choose (hwide i)
    have hpick : ∀ i, pick i ∈ wide i ∧ literalValue x (pick i) = true :=
      fun i => Classical.choose_spec (hwide i)
    refine ⟨pick, ?_⟩
    constructor
    · intro i
      refine ⟨(hpick i).1, ?_⟩
      exact not_not_intro ⟨x, hx, (hpick i).2⟩
    · intro i j hij
      exact not_not_intro ⟨x, hx, (hpick i).2, (hpick j).2⟩

theorem actualBinaryQuotientChoice_iff {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (code : I → Literal V → Bool)
    (hfaith : SignatureFaithfulCode h wide code) :
    OriginalChoice (fun i p => p ∈ wide i) code
      (fun _ p => ¬ CoreUnaryPossible h p)
      (fun _ p _ q => ¬ CoreCompatible h p q) ↔
    BinaryQuotientChoice (fun i p => p ∈ wide i) code
      (fun _ p => ¬ CoreUnaryPossible h p)
      (fun _ p _ q => ¬ CoreCompatible h p q) := by
  obtain ⟨hUnary, hPair⟩ := actualSignatureInvariance h wide code hfaith
  exact binaryQuotientChoice_iff
    (fun i p => p ∈ wide i) code
    (fun _ p => ¬ CoreUnaryPossible h p)
    (fun _ p _ q => ¬ CoreCompatible h p q) hUnary hPair

theorem wideFormulaSat_iff_quotient2CNFSat {V I : Type*}
    [Fintype I] [DecidableEq V]
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (hbase : ∃ x : V → Bool, BinaryCoreSat h x)
    (code : I → Literal V → Bool)
    (hfaith : SignatureFaithfulCode h wide code) :
    WideFormulaSat h wide ↔ ∃ bit, Quotient2CNFSat h wide code bit := by
  have hchoice := originalChoice_iff_wideFormulaSat h wide code hbase
  have hquot := actualBinaryQuotientChoice_iff h wide code hfaith
  exact hchoice.symm.trans (hquot.trans
    (binaryChoice_iff_quotient2CNFSat h wide code hfaith))

theorem twoSignature_reduces_to_quotient2SAT {V I : Type*}
    [Fintype I] [DecidableEq V]
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (hbase : ∃ x : V → Bool, BinaryCoreSat h x)
    (htwo : AtMostTwoSignatures h wide) :
    WideFormulaSat h wide ↔
      ∃ code bit, SignatureFaithfulCode h wide code ∧
        Quotient2CNFSat h wide code bit := by
  obtain ⟨code, hfaith⟩ := htwo
  constructor
  · intro hsat
    obtain ⟨bit, hQ⟩ :=
      (wideFormulaSat_iff_quotient2CNFSat h wide hbase code hfaith).mp hsat
    exact ⟨code, bit, hfaith, hQ⟩
  · rintro ⟨code, bit, hfaith, hQ⟩
    exact (wideFormulaSat_iff_quotient2CNFSat
      h wide hbase code hfaith).mpr ⟨bit, hQ⟩

end TwoSignatureReduction

theorem solution {V I : Type*} [Fintype I] [DecidableEq V]
    (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
    (wide : I → List (TwoSignatureReduction.Literal V))
    (hbase : ∃ x : V → Bool, TwoSignatureReduction.BinaryCoreSat h x)
    (code : I → TwoSignatureReduction.Literal V → Bool)
    (hfaith : TwoSignatureReduction.SignatureFaithfulCode h wide code) :
    TwoSignatureReduction.WideFormulaSat h wide ↔
      ∃ bit, TwoSignatureReduction.Quotient2CNFSat h wide code bit := by
  exact TwoSignatureReduction.wideFormulaSat_iff_quotient2CNFSat h wide hbase code hfaith

theorem quotient_empty_clause {V I : Type*}
    (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
    (wide : I → List (TwoSignatureReduction.Literal V))
    (code : I → TwoSignatureReduction.Literal V → Bool)
    (i : I) (hempty : wide i = []) :
    ¬ ∃ bit, TwoSignatureReduction.Quotient2CNFSat h wide code bit := by
  rintro ⟨bit, hunit, _⟩
  have hforbid : TwoSignatureReduction.UnaryClassForbidden h wide code i (bit i) := by
    simp [TwoSignatureReduction.UnaryClassForbidden, hempty]
  exact (hunit i (bit i) hforbid) rfl

theorem quotient_no_clauses {V I : Type*} [IsEmpty I]
    (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
    (wide : I → List (TwoSignatureReduction.Literal V))
    (code : I → TwoSignatureReduction.Literal V → Bool) :
    ∃ bit, TwoSignatureReduction.Quotient2CNFSat h wide code bit := by
  refine ⟨fun i => isEmptyElim i, ?_, ?_⟩ <;> intro i <;> exact isEmptyElim i

#print axioms solution
#print axioms quotient_empty_clause
#print axioms quotient_no_clauses
