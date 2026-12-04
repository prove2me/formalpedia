-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.exists_nP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:51.206926+00:00
-- url     : https://prove2.me/submissions/ec11b7d0-bd6c-46a2-a7bb-1ca9ba62fb25

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Theorems.hex_6b.hex_00.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_eq_nM
import Theorems.hex_08.hex_23.Thm_P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_unitary__a84e15b4167b
import Theorems.hex_3b.hex_9d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_col
import Theorems.hex_1f.hex_91.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_ker_blk
import Theorems.hex_36.hex_46.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_nM_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {R σ J}
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j) {p : stabilizer₂ R σ J}
    (hp : p ∈ (piR R σ J).ker) :
    ∃ (w : Fin M → R ⊗[F] E) (z : R ⊗[F] E)
      (hz : z + sigR R σ z + hv (sigR R σ) (JR R J) w w = 0), p = nP hσ hJ w z hz := by
  obtain ⟨hz, e⟩ := nM_form hσ hJ hp
    (eq_nM (toMatrix_unitary₂ R σ J p) (toMatrix_col R σ J p) (ker_blk R σ J hp)).1
  exact ⟨_, _, hz, e⟩
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
