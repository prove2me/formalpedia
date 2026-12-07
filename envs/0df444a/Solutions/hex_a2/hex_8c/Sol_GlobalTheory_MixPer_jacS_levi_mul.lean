-- Prove2me | solution 1 for GlobalTheory.MixPer.jacS_levi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:50:13.208583+00:00
-- url     : https://prove2.me/submissions/a183a984-2b07-4cfc-bc32-0c13f6cf6408

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_f4.hex_10.Thm_GlobalTheory_MixModel_HypDec_extX_levi
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul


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
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (T : HSp D) (x : Mx D T.rank ρ)
namespace GlobalTheory.MixPer
theorem _root_.solution {a : GL (Fin ρ) (AE D)} (ha : x ⬝ a.1 = x) (n : GA D S) :
    jacS ψ d T x (d.levi a * n) = jacS ψ d T x n := by
  have h : d.extX T x ⬝ mt S (d.levi a * n) = d.extX T x ⬝ mt S n := by
    rw [mt_mul, ← Matrix.mul_assoc, d.extX_levi, ha]
  funext f
  rw [jacS, jacS, cenS, cenS, ptS, ptS, h]
end GlobalTheory.MixPer
