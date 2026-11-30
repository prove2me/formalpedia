-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.genIndex_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:44:03.937208+00:00
-- url     : https://prove2.me/submissions/72fd8a21-5671-41d9-844c-ffd8b57df132

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_e2.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_isNzFamily_lat
import Theorems.hex_73.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_map_eigenLat
import Theorems.hex_8b.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_map_familyLat
import Theorems.hex_39.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_map_toAddSubgroup
import Theorems.hex_f0.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_phi_injective
import Theorems.hex_1c.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_exists_split
import Theorems.hex_fe.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_DifferentLatIndex_proof_bbdbdc22e1db
import Theorems.hex_7c.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_RecordEigen_proof_71124cc634b2
import Theorems.hex_bc.hex_db.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_TorusIndex_proof_35dc5a1a5171


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
variable [NumberField L] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution (hE : EigenLatDifferent.Statement)
    (hcard : Fintype.card (E →+* L) = Module.finrank ℚ E)
    (ρ : 𝓞 E →+* Module.End L V) {I : AddSubgroup V} {r : ℕ} {v : Fin r → V} (hr : 1 ≤ r)
    (hv : IsOFamily ρ I v) (hst : ∀ a, ∀ x ∈ I, ρ a x ∈ I)
    (hI : ∃ (n : ℕ) (e : Fin n → V), LinearIndependent L e ∧ AddSubgroup.closure (Set.range e) = I)
    (t : E →+* L) :
    genIndex (Submodule.span (𝓞 L) (I : Set V) ⊓ (HT.eigSp ρ t).restrictScalars (𝓞 L)).toAddSubgroup
      (Submodule.span (𝓞 L) (Set.range fun a => HT.eigProj ρ t (v a))).toAddSubgroup =
      ((((oSpan ρ v).relIndex I : ℕ) : ℝ) / |(discr E : ℝ)| ^ r) ^
        ((Module.finrank ℚ L : ℝ) / Module.finrank ℚ E) := by
  let ι : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨hnz, hidx⟩ := isNzFamily_lat hcard ρ hr hv hst
  have hT := TorusIndex.proof hE DifferentLatIndex.proof E L ι
    (exists_split (V := V) hcard ι) r (lat ρ v I hst) r _ hnz t
  rw [hidx] at hT
  rw [← hT, ← map_eigenLat hcard ρ hv hst hI, ← map_familyLat hcard ρ v t, genIndex, genIndex,
    map_toAddSubgroup, map_toAddSubgroup]
  have hinj : Function.Injective (phi ρ v t).toAddMonoidHom := phi_injective hcard ρ hv hst hI t
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ hinj,
    AddSubgroup.relIndex_map_map_of_injective _ _ hinj]
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
