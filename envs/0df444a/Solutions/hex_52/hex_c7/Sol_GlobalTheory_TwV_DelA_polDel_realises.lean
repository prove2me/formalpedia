-- Prove2me | solution 1 for GlobalTheory.TwV.DelA.polDel_realises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:11.413667+00:00
-- url     : https://prove2.me/submissions/6f505019-4ffe-42b2-a624-f5d8218789fc

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_20.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPolynomialOddDegreeOfRealisesFramePolyStatement
import Definitions.hex_1b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetTwistedFrameOperatorIdentityDenominatorStatement
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialOfRealisingValue
import Theorems.hex_cb.hex_4a.Thm_GlobalTheory_TwV_DelA_trDY_smul
import Theorems.hex_23.hex_1f.Thm_GlobalTheory_TwV_DelA_polDY_smul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8b.hex_ae.Thm_Formalism_L2_G_Pend_polDel_eq
import Theorems.hex_d3.hex_1a.Thm_GlobalTheory_T_detTwistedFrame_operatorIdentity_denominator
import Theorems.hex_98.hex_87.Thm_GlobalTheory_T_modelPolynomial_oddDegree_of_realisesFramePoly
import Theorems.hex_28.hex_82.Thm_GlobalTheory_TwV_DelA_rkS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
namespace GlobalTheory.TwV.DelA
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (ι : ℂ →+* Kc) (j : ℕ) (hN : RankTie X D j) (ν : D.what₂.Tau → Fin (D.R.N j) → ℕ), NuIs X D pos j ν → ∀ (Q : MvPolynomial (GL3Theta.FrV D (D.R.N j)) ℂ), Q ∈ WtPol ℂ ν → ∀ (r : ℂ) (Gc : XR (X.Pj j) ℂ) (G : (X.Pj j).Xsp), Realises X D pos j (rkS X D hN) (wT X D pos j) (r • Q) Gc → MvPolynomial.map (algebraMap X.G.Kf Kc) G = MvPolynomial.map ι Gc → ∀ (s : D.what₂.Tau → ℂ), (∀ τ, s τ ≠ 0) → GoodG X Kc j G ∧ OddDeg X j G ∧ ∀ n, MvPolynomial.coeff n (polDel X Kc j G) = ι (r * cOp X D pos j s) • MvPolynomial.coeff n (trDY X Kc j D (eIdx X D pos j hN) (phi0 X D pos ι j) (polDY D s Q (N' := D.R.N (j + 1)))) := by
  intro p _ X D pos Kc _ _ ι j hN ν hν Q hQ r Gc G hR hG s hs
  have hQr : r • Q ∈ WtPol ℂ ν := Submodule.smul_mem _ r hQ
  have hop := GlobalTheory.T.detTwistedFrame_operatorIdentity_denominator X D pos Kc ι j hN ν hν (r • Q) hQr Gc G hR hG s hs
  refine ⟨⟨_, hop⟩, GlobalTheory.T.modelPolynomial_oddDegree_of_realisesFramePoly X D pos Kc ι j hN ν hν (r • Q) hQr Gc G hR hG, fun n => ?_⟩
  rw [polDel_eq X Kc j G _ hop, polDY_smul, trDY_smul, Formalism.L2.G.Pend.cD, RingHom.comp_apply,
    MvPolynomial.coeff_C_mul, ← Algebra.smul_def, MvPolynomial.coeff_smul, smul_smul, map_mul, mul_comm]
end GlobalTheory.TwV.DelA
