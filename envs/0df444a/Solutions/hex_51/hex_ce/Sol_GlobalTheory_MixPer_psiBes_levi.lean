-- Prove2me | solution 1 for GlobalTheory.MixPer.psiBes_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:52:19.767572+00:00
-- url     : https://prove2.me/submissions/5b57233a-c157-4ebc-b87e-2c3d83b63464

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Theorems.hex_1c.hex_60.Thm_GlobalTheory_MixPer_blockX_levi
import Theorems.hex_19.hex_ae.Thm_GlobalTheory_MixPer_coefX_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open GlobalTheory.BesselChar (superSum)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (z : Fin S₀.rank → D.host.E)
namespace GlobalTheory.MixPer
theorem _root_.solution (u : GL (Fin ρ) (AE D)) : psiBes ψ d 1 z (d.levi u) = psiUni ψ u := by
  rw [psiBes, simpleSum, coefX_levi, dotProduct_zero, add_zero, map_one, one_mul, blockX_levi, psiUni]
end GlobalTheory.MixPer
