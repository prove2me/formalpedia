-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.spectral_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:48:18.293841+00:00
-- url     : https://prove2.me/submissions/e25e6a65-433a-4957-8227-a9d42e12a7ba

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_a5.hex_b4.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mulVec_uh
import Theorems.hex_55.hex_ad.Thm_Formalism_FourierDecayAlt_P_Qx8_capRep_lin
import Theorems.hex_6d.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx8_capRep_intertwine
import Theorems.hex_16.hex_8f.Thm_Formalism_FourierDecayAlt_P_Qx8_geom_at
import Theorems.hex_e9.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx8_first_projection_preserves_ok
import Theorems.hex_b0.hex_14.Thm_Formalism_FourierDecayAlt_P_Qx8_second_projection_preserves_ok
import Theorems.hex_8b.hex_fd.Thm_Formalism_FourierDecayAlt_P_Qx8_xC_match
import Theorems.hex_95.hex_12.Thm_Formalism_FourierDecayAlt_P_Qx8_kill_lemma
import Theorems.hex_a8.hex_27.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_sub
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.M
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution (hC : CapelliIdentityEntry) (hRT : RightTypeAction) (hBr : Branching)
    {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
    [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ)
    (π : Mx P.k P.r → (Wp →L[ℂ] Wp)) (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (D : Set (Mx P.k P.r))
    (hPl : IsPlace P z z' π π') (hD : IsDom P.k P.r z z' (Fin.last P.r) D) (hGG : ∀ g ∈ D, GGl P.k P.r z z' g ≠ 0)
    {g : Mx P.k P.r} (hg : g ∈ Glev P.k P.r (Fin.last P.r) ∩ D) :
    ∃ S : M.Ty (P1 P) → Submodule ℂ Wq, (⨆ σ, S σ = ⊤) ∧
      (∀ J' ∈ FFl P.k P.r z z' π π' (Fin.last P.r) D, ∀ σ, ∀ v ∈ S σ, ∀ Y : ℂ,
        tL P.k P.r z z' (Fin.last P.r) Y 1 1 J' g v = ((GGl P.k P.r z z' g : ℂ) * M.xC (P1 P) σ Y) • J' g v) ∧
      (∀ J' ∈ FFl P.k P.r z z' π π' (Fin.last P.r) D, ∀ σ,
        (¬ ∃ ρ : M.Ty P, ∀ Y, M.xC P ρ Y = M.xC (P1 P) σ Y) → ∀ v ∈ S σ, J' g v = 0) := by
  obtain ⟨hOK, hz, hz', hTz, hTz', hπ, hπ'⟩ := id hPl
  obtain ⟨-, hrep, hcont, -, -, -⟩ := id hπ
  obtain ⟨-, hrep', hcont', -, -, -⟩ := id hπ'
  have hTpos : 0 < Tz P.k P.r z := by rw [hTz]; exact hOK.T_pos
  have hTpos' : 0 < Tz P.k P.r z' := by rw [hTz']; exact hOK.T'_pos
  obtain ⟨e', e'', Bs, ⟨he1, he2, he3⟩, ⟨hf1, hf2, hf3⟩, hB1, hB2, hB3⟩ :=
    geom_at hOK.k_pos hz hz' hTpos hTpos' hg.1 (hGG g hg.2)
  obtain ⟨S, hInt, -, hcap⟩ := hBr Wq (P1 P) (first_projection_preserves_ok hOK) rfl z' e' π' hz' hTpos' hπ' he1 he2 he3
  obtain ⟨S₂, hInt₂, -, hcap₂⟩ := hBr Wp (P2 P) (second_projection_preserves_ok hOK) rfl z e'' π hz hTpos hπ hf1 hf2 hf3
  have hcapY : ∀ (σ : M.Ty (P1 P)) (Y : ℂ), ∀ v ∈ S σ,
      capRep P.k P.r π' Bs (Y + ((P.k : ℂ) - 2) / 2) v = M.xC (P1 P) σ Y • v := by
    intro σ Y v hv
    have := hcap Bs hB1 σ (Y + ((P.k : ℂ) - 2) / 2) v hv
    rw [show Y + ((P.k : ℂ) - 2) / 2 - (((P1 P).k : ℂ) - 2) / 2 = Y from add_sub_cancel_right _ _] at this
    exact this
  have hcapY₂ : ∀ (τ : M.Ty (P2 P)) (Y : ℂ), ∀ v ∈ S₂ τ,
      capRep P.k P.r π (fun a => g *ᵥ Bs a) (Y + ((P.k : ℂ) - 2) / 2) v = M.xC (P2 P) τ Y • v := by
    intro τ Y v hv
    have := hcap₂ (fun a => g *ᵥ Bs a) hB3 τ (Y + ((P.k : ℂ) - 2) / 2) v hv
    rw [show Y + ((P.k : ℂ) - 2) / 2 - (((P2 P).k : ℂ) - 2) / 2 = Y from add_sub_cancel_right _ _] at this
    exact this
  refine ⟨S, hInt.submodule_iSup_eq_top, ?_, ?_⟩
  · intro J' hJ' σ v hv Y
    rw [hC _ P.k P.r z z' D J' hz hz' hD.1 hJ'.1 g hg (hGG g hg.2) Bs hB2 Y]
    show (GGl P.k P.r z z' g : ℂ) • (capR P.k P.r Bs (Y + ((P.k : ℂ) - 2) / 2) J' g v) = _
    rw [hRT Wp Wq P.k P.r (P.k - 1) z z' π π' D hz hz' hD hrep' hcont' J' hJ' g hg Bs
      (frame_sub hB1 (by simp)) _ v, hcapY σ Y v hv, map_smul, smul_smul]
  · intro J' hJ' σ hno v hv
    have hginv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul _ (WeylGroupFacts.isUnit_of_uh hg.1.1)
    have hint : ∀ h' ∈ UWset P.k P.r z', h' *ᵥ (g⁻¹ *ᵥ z) = g⁻¹ *ᵥ z → ∀ v, J' g (π' h' v) =
        π (g * h' * g⁻¹) (J' g v) := by
      intro h' hh' hy v
      have hconj : g * h' * g⁻¹ ∈ UWset P.k P.r z := by
        have hgi : g⁻¹ ∈ UH (Hpk P.k P.r) := WeylGroupFacts.uh_inv hg.1.1
        refine ⟨WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul hg.1.1 hh'.1) hgi, fun c => ?_, ?_⟩
        · have hc := hg.1.2 c (by simp)
          have i1 : g⁻¹ *ᵥ bvec (eI P.k P.r c) = bvec (eI P.k P.r c) := by
            conv_lhs => rw [← hc.1]
            rw [Matrix.mulVec_mulVec, hginv, Matrix.one_mulVec]
          have i2 : g⁻¹ *ᵥ bvec (esI P.k P.r c) = bvec (esI P.k P.r c) := by
            conv_lhs => rw [← hc.2]
            rw [Matrix.mulVec_mulVec, hginv, Matrix.one_mulVec]
          constructor
          · rw [← Matrix.mulVec_mulVec, i1, ← Matrix.mulVec_mulVec, (hh'.2.1 c).1, hc.1]
          · rw [← Matrix.mulVec_mulVec, i2, ← Matrix.mulVec_mulVec, (hh'.2.1 c).2, hc.2]
        · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, inv_mulVec_uh hg.1.1]
      have a1 := hJ'.2.2.2 g hg 1 (uw_one z) h' hh'
      have a2 := hJ'.2.2.2 g hg (g * h' * g⁻¹) hconj 1 (uw_one z')
      rw [one_mul, hrep.1] at a1
      rw [mul_one, Matrix.mul_assoc, hginv, Matrix.mul_one, hrep'.1] at a2
      have a3 := a1.symm.trans a2
      exact congrFun (congrArg DFunLike.coe a3) v
    have hY : ∀ τ : M.Ty (P2 P), ∃ Y, M.xC (P1 P) σ Y ≠ M.xC (P2 P) τ Y := by
      intro τ
      by_contra hcon
      push_neg at hcon
      exact hno (xC_match hOK σ τ hcon)
    choose Yτ hYτ using hY
    refine kill_lemma S₂ hInt₂.submodule_iSup_eq_top
      (fun τ => capRep P.k P.r π (fun a => g *ᵥ Bs a) (Yτ τ + ((P.k : ℂ) - 2) / 2))
      (fun τ => capRep_lin hB3 (z := z) (by simp) hrep hcont _)
      (fun τ τ' => M.xC (P2 P) τ' (Yτ τ)) (fun τ τ' w hw => hcapY₂ τ' (Yτ τ) w hw)
      (fun τ => M.xC (P1 P) σ (Yτ τ)) (fun τ => ?_) hYτ
    rw [← capRep_intertwine hB2 hrep' hcont' hg.1.1 (J' g) hint, hcapY σ _ v hv, map_smul]
end Formalism.FourierDecayAlt.P.Qx8
