-- Prove2me | solution 1 for GlobalTheory.T.isClosedEmbedding_of_isStabilizerEmbeddingUpq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:41:48.220672+00:00
-- url     : https://prove2.me/submissions/b2a5fa40-3a8d-4528-8b80-d3ef2d5ef0a2

import Mathlib
import Definitions.hex_38.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClosedEmbeddingOfIsStabilizerEmbeddingUpq
import Mathlib
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_33.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClosedEmbeddingOfIsStabilizerEmbeddingUpqStatement
import Theorems.hex_da.hex_2f.Thm_GlobalTheory_StabEmbClosed_isClosedEmbedding_of_isStabEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers GlobalTheory.Mem.Vol GlobalTheory.Mem.VolExists
open scoped ENNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q P' Q' : ℕ), P' + Q' + 1 = P + Q → ∀ (x₀ : Fin P ⊕ Fin Q → ℂ), star x₀ ⬝ᵥ Formalism.UG.Jpq P Q *ᵥ x₀ ≠ 0 → ∀ j : UpqT P' Q' →* UpqT P Q, IsStabEmb x₀ j → IsClosedEmbedding j := by
  first | exact @GlobalTheory.StabEmbClosed.isClosedEmbedding_of_isStabEmb | exact GlobalTheory.StabEmbClosed.isClosedEmbedding_of_isStabEmb | (intros; apply GlobalTheory.StabEmbClosed.isClosedEmbedding_of_isStabEmb <;> assumption)
end _root_.GlobalTheory.T
