-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.ptT_nC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:52:29.10348+00:00
-- url     : https://prove2.me/submissions/ee339d0b-ba1e-41e2-bbad-efdab728d6e8

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_a0.hex_59.Thm_GlobalTheory_MixModel_HypDec_nB_zero
import Theorems.hex_01.hex_d7.Thm_GlobalTheory_MixModel_plus_zero
import Theorems.hex_95.hex_ad.Thm_GlobalTheory_MixPer_ptT_nB_mul_nC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer.JacHom
theorem _root_.solution (c : skewA D ρ) : ptT d S y (d.nC c) = 0 := by
  have h := ptT_nB_mul_nC d S y 0 c
  rwa [d.nB_zero, one_mul, plus_zero, Matrix.zero_mul] at h
end GlobalTheory.MixPer.JacHom
