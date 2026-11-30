-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.exists_linearMap_of_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:56:59.132945+00:00
-- url     : https://prove2.me/submissions/393ba233-3288-4896-9f79-91adfd55fbee

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_38.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_exists_extend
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
omit [NumberField E] [Fintype (E →+* L)] [CharZero L]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution {W : Type} [AddCommGroup W] [Module L W] {n : ℕ} {e : Fin n → V}
    (he : LinearIndependent L e) (g : Fin n → W) : ∃ G : V →ₗ[L] W, ∀ j, G (e j) = g j := by
  let b := Module.Basis.span he
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (b.constr L g)
  refine ⟨G, fun j => ?_⟩
  have h1 : (b j : V) = e j := congrArg Subtype.val (Module.Basis.span_apply he j)
  rw [← h1]
  have h2 := LinearMap.congr_fun hG (b j)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h2
  rw [h2, Module.Basis.constr_basis]
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
