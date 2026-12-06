-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc1.orbInt_adSpan_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:04:06.741003+00:00
-- url     : https://prove2.me/submissions/49b5538c-1dd6-42ea-80c4-e28edafcef2e

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_bb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffPolynomialConjugationDerivMemShapeSpan
import Definitions.hex_84.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoeffShapeSmoothCompactSupportStatement
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGContinuousInv
import Definitions.hex_82.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryLieAlgebraMemIffEntriesStatement
import Definitions.hex_28.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryGroupHaarIsMulRightInvariantStatement
import Definitions.hex_76.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralZeroOfDerivativeAlongConjCurve
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbIntAdSpanEqZero
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_89.hex_c0.Thm_GlobalTheory_Orb_IsProperOrbit_hasOrbInt
import Theorems.hex_4d.hex_f2.Thm_GlobalTheory_Orb_hasOrbInt_zero_of_hasDerivAt_conj
import Theorems.hex_93.hex_82.Thm_GlobalTheory_Orb_isProperOrbit_realUJ
import Theorems.hex_4d.hex_5a.Thm_GlobalTheory_PsCo_Pc1_B_cutoffPolynomial_conjugation_deriv_mem_shapeSpan
import Theorems.hex_7a.hex_32.Thm_GlobalTheory_T_indefiniteUnitaryGroup_haar_isMulRightInvariant
import Theorems.hex_b0.hex_d4.Thm_GlobalTheory_T_indefiniteUnitaryLieAlgebra_mem_iff_entries
import Theorems.hex_cf.hex_75.Thm_GlobalTheory_T_pseudoCoeffShape_smooth_compactSupport
import Theorems.hex_a4.hex_4c.Thm_GlobalTheory_expG_continuous_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.PsCo.Pc1
open Formalism.REAL (UJ KG toM expG inG)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1
theorem solution : GlobalTheory.PsCo.Pc1.StOrbAd := by
  intro n ε μ _ s hs dt _ _ φ hφ
  haveI : μ.IsMulRightInvariant := GlobalTheory.T.indefiniteUnitaryGroup_haar_isMulRightInvariant n ε μ
  have hp := isProperOrbit_realUJ hs
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨Z, H, P, hZ, hH, rfl⟩ := hφ
    have hZ' : inG ε Z := (GlobalTheory.T.indefiniteUnitaryLieAlgebra_mem_iff_entries n ε Z).2 hZ
    obtain ⟨hc, hinv⟩ := GlobalTheory.expG_continuous_inv n ε Z hZ'
    obtain ⟨hsh, hd⟩ := GlobalTheory.PsCo.Pc1.B.cutoffPolynomial_conjugation_deriv_mem_shapeSpan n ε Z H P hZ hH
    have hb : bas ε H P ∈ ShapeM ε P.totalDegree := Submodule.subset_span ⟨H, P, hH, le_rfl, rfl⟩
    obtain ⟨-, -, h1, h2⟩ := GlobalTheory.T.pseudoCoeffShape_smooth_compactSupport n ε _ _ hb
    obtain ⟨-, -, h3, h4⟩ := GlobalTheory.T.pseudoCoeffShape_smooth_compactSupport n ε _ _ hsh
    refine hasOrbInt_zero_of_hasDerivAt_conj (UJ ε) μ s hp dt (fun t => expG ε Z t) hc _ _ h1 h2 h3 h4 fun g u => ?_
    have e : ∀ v : ℝ, toM ((expG ε Z v)⁻¹ * g * expG ε Z v) =
        NormedSpace.exp (-((v : ℂ) • Z)) * toM g * NormedSpace.exp ((v : ℂ) • Z) := fun v => by
      rw [← hinv v, ← Formalism.REAL.toM_expG ε Z v hZ']
      rfl
    simp only [e]
    exact hd (toM g) u
  | zero =>
    have h := (hp.hasOrbInt (dh := μ) (dt := dt) (f := fun _ => (0 : ℂ)) continuous_const HasCompactSupport.zero).smul 0
    rw [zero_mul, zero_smul] at h
    exact h
  | add φ ψ _ _ h1 h2 =>
    have h := h1.add h2
    rw [add_zero] at h
    exact h
  | smul a φ _ h1 =>
    have h := h1.smul a
    rw [mul_zero] at h
    exact h
