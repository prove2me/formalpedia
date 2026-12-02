-- Prove2me | solution 1 for GlobalTheory.GaugeSquare.emb_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:44:55.398151+00:00
-- url     : https://prove2.me/submissions/323aa24d-b742-4f8f-a4a2-36214b6926b1

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath
import Theorems.hex_26.hex_51.Thm_GlobalTheory_GaugeSquare_ratTup_one
import Theorems.hex_ac.hex_34.Thm_GlobalTheory_GaugeSquare_mem_stab
import Theorems.hex_67.hex_11.Thm_GlobalTheory_GaugeSquare_cancel_vec
import Theorems.hex_46.hex_7a.Thm_GlobalTheory_GaugeSquare_emb_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeSquare
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R]
variable {M : ℕ} {J : Matrix (Fin (M + 1 + 1)) (Fin (M + 1 + 1)) E} {x : Fin 1 → Fin (M + 1 + 1) → E}
  {B : Matrix (Fin (M + 1 + 1)) (Fin (M + 1)) E} {J₁ : Matrix (Fin (M + 1)) (Fin (M + 1)) E}
  {y : Fin 1 → Fin (M + 1) → E} {C : Matrix (Fin (M + 1)) (Fin M) E}
  {J₀ : Matrix (Fin M) (Fin M) E}
variable {R} {e : Hstab R σ J x ≃* HA R σ J₁} {e' : Hstab R σ J₁ y ≃* HA R σ J₀}
namespace GlobalTheory.GaugeSquare
theorem _root_.solution {L : Matrix (Fin (M + 1)) (Fin (M + 1 + 1)) E} (hL : L * B = 1)
    (he : ∀ g : Hstab R σ J x, FrameRelR R σ J J₁ B (g : HA R σ J) (e g)) (g : HA R σ J)
    (hg : g • ratTup (F := F) R ![x 0, B *ᵥ y 0] = ratTup (F := F) R ![x 0, B *ᵥ y 0]) :
    ∃ h, emb R e e' h = g := by
  have h0 : g ∈ Hstab R σ J x := (mem_stab R x _).2 (congrFun hg 0)
  have h1 : e ⟨g, h0⟩ ∈ Hstab R σ J₁ y := by
    refine (mem_stab R y _).2 (cancel_vec R hL ?_)
    have h2 : mt R g *ᵥ ratTup (F := F) R ![x 0, B *ᵥ y 0] 1 =
      ratTup (F := F) R ![x 0, B *ᵥ y 0] 1 := congrFun hg 1
    have h3 : mt R g * B.map (inclR (F := F) R) = B.map (inclR (F := F) R) * mt R (e ⟨g, h0⟩) := he ⟨g, h0⟩
    rw [ratTup_one, Matrix.mulVec_mulVec, h3, ← Matrix.mulVec_mulVec] at h2
    exact h2
  refine ⟨e' ⟨_, h1⟩, ?_⟩
  rw [emb_apply, e'.symm_apply_apply, e.symm_apply_apply]
end GlobalTheory.GaugeSquare
