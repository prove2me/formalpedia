-- Prove2me | solution 1 for MainTheorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:17:48.235884+00:00
-- url     : https://prove2.me/submissions/293d92a0-f274-4fd8-8cdb-a58efa77e98d

module
public import Definitions.hex_c2.hex_fd.Def_PHarmonicPoly_HomogeneousCase
public import Definitions.hex_a0.hex_8a.Def_PHarmonicPoly_TopComponent
public import Definitions.hex_cc.hex_94.Def_PHarmonicPoly_TopComponentNeZero
public import Definitions.hex_7b.hex_8e.Def_PHarmonicPoly_AffineOfTotalDegreeLeOne
public import Definitions.hex_ab.hex_71.Def_PHarmonicPoly_EpOpEvalPoly
public import Definitions.hex_e2.hex_57.Def_PHarmonicPoly_MainTheorem
public import Theorems.hex_a2.hex_de.Thm_AffineOfTotalDegreeLeOne
public import Theorems.hex_46.hex_58.Thm_EpOpEvalPoly
public import Theorems.hex_e6.hex_55.Thm_HomogeneousCase
public import Theorems.hex_ba.hex_6b.Thm_TopComponent
public import Theorems.hex_be.hex_0c.Thm_TopComponentNeZero


set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
theorem _root_.solution {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : (n : ℝ) - 1 / 13 ≤ p)
    (P : MvPolynomial (Fin n) ℝ)
    (hE : ∀ x : EuclideanSpace ℝ (Fin n),
      EpOp p (fun y : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => y i) P) x = 0) :
    ∃ (w : EuclideanSpace ℝ (Fin n)) (c : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      MvPolynomial.eval (fun i => x i) P = inner ℝ w x + c := by
  have halg : EpAlg p P = 0 := by
    refine MvPolynomial.funext (fun v => ?_)
    have hx := hE (WithLp.toLp 2 v)
    rw [EpOpEvalPoly p P (WithLp.toLp 2 v)] at hx
    simpa using hx
  rcases le_or_gt P.totalDegree 1 with hd | hd
  · exact AffineOfTotalDegreeLeOne hd
  · exfalso
    have hP : P ≠ 0 := by
      intro h
      rw [h] at hd
      simp at hd
    exact HomogeneousCase hn hd hp (TopComponentNeZero hP)
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _) (TopComponent p hd halg)
