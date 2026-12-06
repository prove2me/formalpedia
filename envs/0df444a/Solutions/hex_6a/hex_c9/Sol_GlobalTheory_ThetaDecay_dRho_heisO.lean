-- Prove2me | solution 1 for GlobalTheory.ThetaDecay.dRho_heisO
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:02:25.478795+00:00
-- url     : https://prove2.me/submissions/b1a79352-cb55-4d2f-9fc5-3a9dd20ace2f

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_bd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionsSquareIntegrableHeisenbergUnitary
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStru
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_OrientedFormLaws_symplOH_laws
import Theorems.hex_67.hex_0c.Thm_GlobalTheory_ThetaDecay_psi_symplOH_lineAt
import Theorems.hex_72.hex_e6.Thm_GlobalTheory_ThetaSquare_symplOH_zero_right
import Theorems.hex_ae.hex_87.Thm_GlobalTheory_ThetaSquare_thetaFunctions_squareIntegrable_heisenbergUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaDecay
variable {D : D7}
theorem solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {θ : InfFam D} (hθ : IsInfFam θ)
    {V W : HSp D} (τ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin V.rank) ℂ) (ξ : WO V W) {H : WO V W → ℂ}
    (hH : IsThetaFunO ψ V W H) :
    dRho (heisO ψ V W) θ τ z (heisO ψ V W ξ H) =
      heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z H) +
        (-(2 * Real.pi * Complex.I) * (symplAt V W τ z (compAt θ τ ξ) : ℂ)) • heisO ψ V W ξ H := by
  have hA := (GlobalTheory.ThetaSquare.thetaFunctions_squareIntegrable_heisenbergUnitary D V W).2 ψ hψ
  have hU := hA.2.1
  have hDS := ((hA.2.2 θ hθ).1 τ z).1 H hH
  obtain ⟨l1, l2, l3, -, -⟩ := GlobalTheory.OrientedFormLaws.symplOH_laws D V W
  have skew : ∀ x y, symplOH V W y x = -symplOH V W x y := fun x y => by
    have e := l3 (x + y)
    rw [l1, l2, l2, l3 x, l3 y] at e
    linear_combination e
  set a := symplAt V W τ z (compAt θ τ ξ) with ha
  set c : ℂ := -(2 * Real.pi * Complex.I) * (a : ℂ) with hc
  funext x
  let g : ℝ → ℂ := fun t => heisO ψ V W ξ (heisO ψ V W (lineAt θ τ z t) H) x
  have hfun : (fun t : ℝ => heisO ψ V W (lineAt θ τ z t) (heisO ψ V W ξ H) x) =
      fun t : ℝ => Complex.exp (c * (t : ℂ)) * g t := by
    funext t
    simp only [g]
    rw [hU.1 (lineAt θ τ z t) ξ H, hU.1 ξ (lineAt θ τ z t) H, add_comm (lineAt θ τ z t) ξ, skew ξ,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, AddChar.map_neg_eq_inv,
      psi_symplOH_lineAt hψ hθ V W ξ τ z t, ← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [hc]
    push_cast
    ring
  have hg : HasDerivAt g (ψ (symplOH V W x ξ) * dRho (heisO ψ V W) θ τ z H (x + ξ)) 0 :=
    (hDS (x + ξ)).const_mul _
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (Complex.exp (c * ((0 : ℝ) : ℂ)) * (c * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul c).cexp
  have hg0 : g 0 = heisO ψ V W ξ H x := by
    simp only [g, map_zero]
    unfold heisO
    rw [GlobalTheory.ThetaSquare.symplOH_zero_right, AddChar.map_zero_eq_one, one_mul, add_zero]
  show deriv (fun t : ℝ => heisO ψ V W (lineAt θ τ z t) (heisO ψ V W ξ H) x) 0 = _
  rw [hfun]
  refine (hexp.mul hg).deriv.trans ?_
  rw [hg0]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  show _ = ψ (symplOH V W x ξ) * dRho (heisO ψ V W) θ τ z H (x + ξ) + _
  ring
