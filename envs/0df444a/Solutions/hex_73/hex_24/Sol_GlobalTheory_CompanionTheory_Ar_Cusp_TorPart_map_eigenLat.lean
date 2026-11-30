-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.map_eigenLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:36:24.651377+00:00
-- url     : https://prove2.me/submissions/7173d862-194e-4e8b-9c9a-98cdbe081660

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_d2.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_theta_apply
import Theorems.hex_e0.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_theta_injective
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_thetaO_apply
import Theorems.hex_4f.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_map_baseChangeLat
import Theorems.hex_3b.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_eigProj_eigProj
import Theorems.hex_51.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_phi_apply
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
variable [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution [NumberField L] (hcard : Fintype.card (E →+* L) = Module.finrank ℚ E)
    (ρ : 𝓞 E →+* Module.End L V) {I : AddSubgroup V} {r : ℕ} {v : Fin r → V} (hv : IsOFamily ρ I v)
    (hst : ∀ a, ∀ x ∈ I, ρ a x ∈ I)
    (hI : ∃ (n : ℕ) (e : Fin n → V), LinearIndependent L e ∧ AddSubgroup.closure (Set.range e) = I)
    (t : E →+* L) :
    (eigenLat (lat ρ v I hst) t).map (phi ρ v t) =
      Submodule.span (𝓞 L) (I : Set V) ⊓ (HT.eigSp ρ t).restrictScalars (𝓞 L) := by
  classical
  have hinj := theta_injective hcard ρ hv hst hI
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← map_baseChangeLat hcard ρ hv hst]
      exact ⟨_, hw, rfl⟩
    · change phi ρ v t w ∈ HT.eigSp ρ t
      rw [phi_apply]
      exact sum_mem fun a _ => Submodule.smul_mem _ _ (HT.LatBasic.eigProj_mem ρ t _)
  · rintro ⟨h1, h2⟩
    rw [SetLike.mem_coe, ← map_baseChangeLat hcard ρ hv hst] at h1
    obtain ⟨z, hz, rfl⟩ := h1
    have h3 : thetaO ρ v z ∈ HT.eigSp ρ t := h2
    have h4 := HT.LatBasic.eigProj_of_mem h3
    have h5 : HT.eigProj ρ t (thetaO ρ v z) = phi ρ v t (z t) := by
      rw [phi_apply, thetaO_apply, theta_apply, map_sum, Finset.sum_eq_single t]
      · simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [eigProj_eigProj, if_pos rfl]
      · intro u _ hu
        simp only [map_sum, map_smul]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [eigProj_eigProj, if_neg hu, smul_zero]
      · simp
    have h6 : z = Pi.single t (z t) := by
      apply hinj
      change thetaO ρ v z = phi ρ v t (z t)
      rw [← h5, h4]
    refine ⟨z t, ?_, ?_⟩
    · change LinearMap.single (𝓞 L) (fun _ : E →+* L => Fin r → L) t (z t) ∈ baseChangeLat L _
      rw [LinearMap.coe_single, ← h6]
      exact hz
    · rw [← h5, h4]
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
