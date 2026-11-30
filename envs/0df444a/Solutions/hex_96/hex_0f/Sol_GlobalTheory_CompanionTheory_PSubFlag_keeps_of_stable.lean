-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PSubFlag.keeps_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:01:08.139252+00:00
-- url     : https://prove2.me/submissions/dc22c90f-d9a2-4395-80b7-54303313ade2

import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Theorems.hex_be.hex_85.Thm_GlobalTheory_RealIwasawa_finrank_map_toLin
import Theorems.hex_94.hex_5b.Thm_GlobalTheory_RealIwasawa_uMat_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PSubFlag
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.PSubFlag
theorem _root_.solution (g : Formalism.REAL.UJ ε) {S : Submodule ℂ (Fin n → ℂ)} (h : ∀ y ∈ S, uMat g *ᵥ y ∈ S) :
    Keeps (uMat g) S :=
  Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
    (GlobalTheory.RealIwasawa.finrank_map_toLin _ _ (GlobalTheory.RealIwasawa.uMat_inv_mul g) S)
end GlobalTheory.CompanionTheory.PSubFlag
