-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.hom_space_symplectic_anisotropic_isotropic_inclusion_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:53:29.915793+00:00
-- url     : https://prove2.me/submissions/b5f4bdb2-42a5-49be-ad88-911544815c8a

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_31.hex_ef.Thm_GlobalTheory_MixPer_JacHom_symplOH_skew
import Theorems.hex_74.hex_f4.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_sympl_inclIsotropic_inclAnisotropic
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_MixModel_symplOH_skew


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
theorem _root_.solution (p : WO S T₀) (ξ : Mx D ρ S.rank) : symplOH S T (d.inc0 S p) (d.incX S ξ) = 0 := by
  rw [symplOH_skew, d.wittDecomp_sympl_inclIsotropic_inclAnisotropic, neg_zero]
end GlobalTheory.MixPer.JacHom
