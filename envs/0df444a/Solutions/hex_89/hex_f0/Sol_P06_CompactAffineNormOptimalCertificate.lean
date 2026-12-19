-- Prove2me | solution 1 for P06_CompactAffineNormOptimalCertificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T18:42:36.374265+00:00
-- url     : https://prove2.me/submissions/32c3ca02-fea3-4f3a-aa94-5a732d4b29e5

import Definitions.hex_b3.hex_0d.Def_P06_AffineNormOptimalCombinedModel
import Theorems.hex_dc.hex_00.Thm_P06_AffineNormOptimalDegreeCertificate

open P06CompactNormCircuit P06CompactNormCircuit.Internal P06TwoTreeCircuit
  P06AffineCoefficient MvPolynomial

private theorem compactBooleanNormCircuit
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : ℕ}
    (hn : 0 < n)
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    ∃ c : FiniteDAG (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E)
        (c.eval (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) X) =
          P06AffineBoolean.normPolynomial b ∧
      c.size ≤ (1 + (n + 1) * (3 + 4 * (n + 1))) *
        (Module.finrank (ZMod 2) E + Module.finrank (ZMod 2) E *
          (3 + 6 * (Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) E))) := by
  refine ⟨affineNormCoordinateCircuit b, ?_, ?_⟩
  · let A : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
      Matrix.of fun i j => (b j) ^ (2 ^ i.val)
    let source := affineProductSource A
    let D := normCoordinates E
    let one := normOneCoordinate E
    let hone : D.basis one = 1 := (normalizedSystem (ZMod 2) E).property
    have hsource : source.eval (algebraMap E (MvPolynomial (Fin n) E)) X =
        P06AffineBoolean.normPolynomial b := by
      rw [affineProductSource_polynomial]
      rfl
    obtain ⟨q, hq, _⟩ := P06_AffineNormOptimalDegreeCertificate hn b
    have hqsource :
        MvPolynomial.map (algebraMap (ZMod 2) E) q =
          source.eval (algebraMap E (MvPolynomial (Fin n) E)) X := by
      rw [hsource]
      exact hq
    have hcoeff : ∀ d : Fin n →₀ ℕ,
        ∃ c : ZMod 2,
          coeff d (source.nodes.run MvPolynomial.C MvPolynomial.X source.output) =
            algebraMap (ZMod 2) E c := by
      intro d
      have hc := congrArg (coeff d) hqsource
      rw [MvPolynomial.coeff_map] at hc
      exact ⟨coeff d q, by
        simpa [FiniteDAG.eval, FiniteDAG.evalAt] using hc.symm⟩
    have hdesc := translateCoordinateProgram_descent D one hone
      source.nodes source.output hcoeff
    change MvPolynomial.map (algebraMap (ZMod 2) E)
      ((affineNormCoordinateCircuit b).eval
        (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) X) = _
    simp only [affineNormCoordinateCircuit]
    change MvPolynomial.map (algebraMap (ZMod 2) E)
      ((translateCoordinateProgram D
        (scalarCoordinateInputs D one hone (Fin n)) source.nodes).program.run
          MvPolynomial.C MvPolynomial.X
          ((translateCoordinateProgram D
            (scalarCoordinateInputs D one hone (Fin n)) source.nodes).output source.output one)) = _
    rw [← hsource]
    simpa [FiniteDAG.eval, FiniteDAG.evalAt] using hdesc
  · exact affineNormCoordinateCircuit_size_le b

/-- Compile the affine norm and combine it with the public exact-degree
certificate. The polynomial computed by the circuit is the same descended
polynomial q; the witness S is existential and has no circuit-size claim. -/
theorem solution
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : ℕ}
    (hn : 0 < n)
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    ∃ c : FiniteDAG (Fin n) (ZMod 2),
    ∃ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E) q =
        P06AffineBoolean.normPolynomial b ∧
      c.eval (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2))
        MvPolynomial.X = q ∧
      c.size ≤ (1 + (n + 1) * (3 + 4 * (n + 1))) *
        (Module.finrank (ZMod 2) E + Module.finrank (ZMod 2) E *
          (3 + 6 * (Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) E))) ∧
      let p : MvPolynomial (Fin n) (ZMod 2) := q - 1
      p ≠ 0 ∧ Definitions.Def_P06BooleanLift.VanishesOnBooleanPoints p ∧
      (∃ S : MvPolynomial (Definitions.Def_P06BooleanLift.SourceVars n)
          (ZMod 2),
        Definitions.Def_P06BooleanLift.IsCertificate p S ∧ S.totalDegree = n) ∧
      (∀ T : MvPolynomial (Definitions.Def_P06BooleanLift.SourceVars n)
          (ZMod 2),
        Definitions.Def_P06BooleanLift.IsCertificate p T → n ≤ T.totalDegree) := by
  obtain ⟨c, hc, hcsize⟩ := compactBooleanNormCircuit hn b
  obtain ⟨q, hq, hp0, hpvan, ⟨S, hcert, hdegree⟩, hlower⟩ :=
    P06_AffineNormOptimalDegreeCertificate hn b
  have heq : c.eval
      (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2))
      MvPolynomial.X = q := by
    apply MvPolynomial.map_injective (algebraMap (ZMod 2) E)
      (algebraMap (ZMod 2) E).injective
    exact hc.trans hq.symm
  exact ⟨c, q, hq, heq, hcsize, hp0, hpvan, ⟨S, hcert, hdegree⟩, hlower⟩

#print axioms solution
