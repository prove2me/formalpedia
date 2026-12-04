-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.eq_tmul_of_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:04:53.338558+00:00
-- url     : https://prove2.me/submissions/e2e524e0-6059-4f74-b4d3-b143d63aaf8c

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Theorems.hex_83.hex_4a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_halfR_add
import Theorems.hex_1f.hex_6f.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_tensor_coord
import Theorems.hex_aa.hex_94.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_sigR_tmul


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
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
theorem _root_.solution {σ : E →ₐ[F] E} [CharZero E] (h2 : Module.finrank F E = 2) {δ : E}
    (hδ : δ ≠ 0) (hσδ : σ δ = -δ) {t : R ⊗[F] E} (ht : sigR R σ t = -t) :
    ∃ b : R, t = b ⊗ₜ[F] δ := by
  obtain ⟨a, b, rfl⟩ := exists_tensor_coord R h2 hδ hσδ t
  refine ⟨b, ?_⟩
  rw [map_add, HaarCoord.sigR_tmul, HaarCoord.sigR_tmul, map_one, hσδ, TensorProduct.tmul_neg] at ht
  have h0 : a ⊗ₜ[F] (1 : E) + a ⊗ₜ[F] (1 : E) = 0 := by linear_combination ht
  have h1 : a ⊗ₜ[F] (1 : E) = 0 := by
    have h3 := halfR_add (F := F) (E := E) R
    linear_combination (a ⊗ₜ[F] (1 : E)) * (-h3) + halfR F E R * h0
  rw [h1, zero_add]
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
