-- Prove2me | solution 1 for SheetDecomposition.stdZ_reach
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:28:06.155096+00:00
-- url     : https://prove2.me/submissions/bdaeff1c-811d-413d-9bb5-a3d054e2d0a1

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_75.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameInversePropertiesStatement
import Definitions.hex_93.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAdaptedFrameBisStatement
import Definitions.hex_6a.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameDeterminesLatticeStatement
import Definitions.hex_9c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameOfEquivalentStatement
import Definitions.hex_c1.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameChangeUnitaryStatement
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTranslatedRiemannLatticeStatement
import Definitions.hex_65.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicAdaptedFrameOnBallStatement
import Definitions.hex_cc.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusMulStatement
import Definitions.hex_fd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusZeroEqIffUnitaryStatement
import Definitions.hex_28.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusTransitiveStatement
import Definitions.hex_46.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChangeStatement
import Definitions.hex_a6.hex_8f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolStdZ
import Theorems.hex_45.hex_ab.Thm_SheetDecomposition_stdZ_eqvBy_symm
import Theorems.hex_a9.hex_22.Thm_SheetDecomposition_stdZ_zero_mem
import Theorems.hex_f6.hex_29.Thm_GlobalTheory_T_adapted_frame_inverse_properties
import Theorems.hex_9e.hex_4c.Thm_GlobalTheory_T_adapted_frame_of_equivalent
import Theorems.hex_a5.hex_fe.Thm_GlobalTheory_T_exists_adapted_frame_bis
import Theorems.hex_12.hex_f9.Thm_GlobalTheory_T_exists_translated_riemann_lattice
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ] {F : UnivFam E Ψ j j' n g Λ} (C : LatEmb F)
namespace SheetDecomposition
theorem _root_.solution (A : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ) (hA : ∀ τ, (A τ)ᴴ * C.sgr τ * A τ = sgI j j') :
    ∃ t ∈ ballDom F.q, C.IsAdapted (F.R t) A := by
  have h0 := stdZ_zero_mem F.q
  obtain ⟨A0, hA0⟩ := GlobalTheory.T.exists_adapted_frame_bis E Ψ j j' n g Λ F C (F.R 0) (F.form_eq 0) (F.sig 0 h0)
  have f0 := fun τ => GlobalTheory.T.adapted_frame_inverse_properties E Ψ j j' n g Λ F C τ (A0 τ) (hA0.unit τ)
  have f1 := fun τ => GlobalTheory.T.adapted_frame_inverse_properties E Ψ j j' n g Λ F C τ (A τ) (hA τ)
  obtain ⟨R', h1, h2, -, h4⟩ := GlobalTheory.T.exists_translated_riemann_lattice E Ψ j j' n g Λ F C (F.R 0) (fun τ => A τ * C.cinv (A0 τ) τ)
    (fun τ => A0 τ * C.cinv (A τ) τ) (F.form_eq 0) (fun τ => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C.cinv (A0 τ) τ), (f0 τ).1, Matrix.one_mul, (f1 τ).2.1])
    (fun τ => (f0 τ).2.2.2.2.2 _ (hA τ))
  have h5 := h4 A0 hA0
  have e : (fun τ => A τ * C.cinv (A0 τ) τ * A0 τ) = A := by
    funext τ
    rw [Matrix.mul_assoc, (f0 τ).1, Matrix.mul_one]
  rw [e] at h5
  have hs : R'.HasSig F.σ j j' := by
    have := F.sig 0 h0
    unfold RiemLat.HasSig at this ⊢
    rw [h2]
    exact this
  obtain ⟨t, ht, he⟩ := (F.univ R' (h1.trans (F.form_eq 0)) hs).exists
  exact ⟨t, ht, GlobalTheory.T.adapted_frame_of_equivalent E Ψ j j' n g Λ F C R' (F.R t) A h5 (stdZ_eqvBy_symm he)⟩
end SheetDecomposition
