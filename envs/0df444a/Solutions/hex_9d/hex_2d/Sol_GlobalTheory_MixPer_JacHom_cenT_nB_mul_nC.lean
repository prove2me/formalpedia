-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.cenT_nB_mul_nC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:30:49.912797+00:00
-- url     : https://prove2.me/submissions/61503ab9-b34b-46c7-878d-fa98eb0caab5

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_b9.hex_63.Thm_GlobalTheory_MixPer_JacHom_cenT_mul
import Theorems.hex_5d.hex_04.Thm_GlobalTheory_MixPer_JacHom_cenT_nB
import Theorems.hex_8f.hex_67.Thm_GlobalTheory_MixPer_JacHom_ptT_nC
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_MixModel_HypDec_nB_mem_NFlag
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_MixModel_HypDec_nC_mem_NFlag
import Theorems.hex_c1.hex_9f.Thm_GlobalTheory_MixModel_symplOH_zero_right
import Theorems.hex_61.hex_d5.Thm_GlobalTheory_MixPer_cenT_nC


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
theorem _root_.solution (hy : ∀ u ∈ UX D ρ, y ⬝ u.1 = y) (b : Mx D ρ T₀.rank) (c : skewA D ρ) :
    cenT d S y (d.nB b * d.nC c) = d.qT S c y := by
  rw [cenT_mul d S y hy (d.nB_mem_NFlag b) (d.nC_mem_NFlag c), cenT_nB d S y hy, cenT_nC, ptT_nC,
    symplOH_zero_right, zero_add, add_zero]
end GlobalTheory.MixPer.JacHom
