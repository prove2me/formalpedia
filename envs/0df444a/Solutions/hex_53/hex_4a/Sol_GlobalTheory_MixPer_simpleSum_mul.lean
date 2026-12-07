-- Prove2me | solution 1 for GlobalTheory.MixPer.simpleSum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:58:00.371266+00:00
-- url     : https://prove2.me/submissions/5d896fc8-ca45-4c73-9dd6-2db73dcc29a5

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Theorems.hex_71.hex_8d.Thm_GlobalTheory_MixPer_exists_blocks
import Theorems.hex_7d.hex_ae.Thm_GlobalTheory_MixPer_simpleSum_eq
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_ae.hex_ec.Thm_GlobalTheory_BesselChar_mul_cols
import Theorems.hex_bc.hex_d8.Thm_GlobalTheory_BesselChar_superSum_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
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
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.MixPer
theorem _root_.solution (z : Fin S₀.rank → D.host.E) {n n' : GA D S} (hn : n ∈ flagN d) (hn' : n' ∈ flagN d) :
    simpleSum d z (n * n') = simpleSum d z n + simpleSum d z n' := by
  obtain ⟨T, b, hT, h1, h2⟩ := exists_blocks d hn
  obtain ⟨T', b', hT', h1', h2'⟩ := exists_blocks d hn'
  have e1 : mt S (n * n') ⬝ d.jX = d.jX + d.jX ⬝ (T + T' + T ⬝ T') := by
    rw [mt_mul]; exact GlobalTheory.BesselChar.mul_cols h1 h1'
  have e2 : mt S (n * n') ⬝ d.j0 = d.j0 + d.jX ⬝ (b + b' + T ⬝ b') := by
    rw [mt_mul, Matrix.mul_assoc, h2', Matrix.mul_add, h2, cancel₂ h1, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  rw [simpleSum_eq d z e1 e2, simpleSum_eq d z h1 h2, simpleSum_eq d z h1' h2', Matrix.add_mulVec, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, GlobalTheory.BesselChar.superSum_mul _ hT hT']
end GlobalTheory.MixPer
