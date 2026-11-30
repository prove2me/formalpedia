-- Prove2me | solution 1 for GlobalTheory.Proof.DirectionalDerivative.jetInt_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:12.877408+00:00
-- url     : https://prove2.me/submissions/2580079e-110a-4865-96c0-6ac59af0933d

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Theorems.hex_6b.hex_11.Thm_GlobalTheory_Proof_DirectionalDerivative_jetsIntegral_linAt
import Theorems.hex_04.hex_b8.Thm_GlobalTheory_Proof_DirectionalDerivative_jetsInt_const
import Theorems.hex_d5.hex_b6.Thm_GlobalTheory_Proof_DirectionalDerivative_keeps_coordChange
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a5.hex_2a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PolynomialIntegralityJets_not_mem_S
import Theorems.hex_b9.hex_27.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PolynomialIntegralityJets_polyIntegral_applyAt0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
namespace GlobalTheory.Proof.DirectionalDerivative
theorem _root_.solution (D : D7) (Dx : DivX D) (Tw : TwForms D) (E : KerEnt D Dx Tw)
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
    (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ))
    (hInt : B.IntP χ) (hComb : GL3Theta.kerComb D cc δ (B.eNat χ)) :
    JetInt_at D Dx Tw E cc δ B χ O := by
  intro _ u μ hLev hKer w hw hd hSer i hi c c'
  have hj : JetsIntegral (E.Th u μ w i c c') := by
    obtain ⟨P, hP, hTh⟩ := hSer
    obtain ⟨c0, hc0, hE⟩ := hTh i hi c c'
    have hev : ∀ j, Even (D.R.N j) := fun j => D.R.k_even.add ((D.R.t_odd.add_one).mul_left j)
    have hAdm : admitted D _ _ ((O u μ).lat i c).1 ((O u μ).lat (i + 1) c').1 :=
      ⟨hev _, hev _, ((O u μ).lat i c).2, ((O u μ).lat (i + 1) c').2⟩
    have hC := hComb _ _ _ _ _ _ hAdm ((hKer i hi).1 c c') _ (E.lam w) ((not_mem_S hLev w).1 hw)
    have hJ := ((hInt _ (E.lam w) _ _ _ _ hAdm).1 hd _ hC).2.1
    obtain ⟨M, _, hM, hdg⟩ := (O u μ).dgen_gen
    rw [hE]
    exact jetsIntegral_linAt _ _ (fun _ h => jetsInt_const D _ _ h)
      (fun x => keeps_coordChange D (E.lam w) M hM _ hdg c0 hc0 ((O u μ).lat i c).2.1
        (hP i hi.le c) (hP (i + 1) hi c') x) _ hJ
  exact ⟨hj, fun P => polyIntegral_applyAt0 _ _ _ _ hj P, fun I => polyIntegral_applyAt0 _ _ _ _ hj _⟩
end GlobalTheory.Proof.DirectionalDerivative
