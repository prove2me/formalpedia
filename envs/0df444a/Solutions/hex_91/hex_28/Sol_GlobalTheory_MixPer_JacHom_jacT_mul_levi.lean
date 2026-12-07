-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.jacT_mul_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:31:14.687619+00:00
-- url     : https://prove2.me/submissions/32ac1492-dac0-43b8-ab91-d11554350007

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_0c.hex_cc.Thm_GlobalTheory_MixPer_JacHom_symplOH_mt_right
import Theorems.hex_06.hex_18.Thm_GlobalTheory_MixPer_JacHom_incAdj_levi
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_3b.hex_68.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_projAnisotropic_levi
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul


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
theorem _root_.solution (hy : ∀ u ∈ UX D ρ, y ⬝ u.1 = y) (n : GA D T) {u : GL (Fin ρ) (AE D)} (hu : u ∈ UX D ρ) :
    jacT ψ d S y (n * d.levi u) = jacT ψ d S y n := by
  have hp : ptT d S y (n * d.levi u) = ptT d S y n := by
    rw [ptT, ptT, _root_.mul_inv_rev, mt_mul, Matrix.mul_assoc, ← Matrix.mul_assoc d.p0, ← map_inv, d.wittDecomp_projAnisotropic_levi]
  have hc : cenT d S y (n * d.levi u) = cenT d S y n := by
    rw [cenT, cenT, _root_.mul_inv_rev, mt_mul, Matrix.mul_assoc, symplOH_mt_right, inv_inv, incAdj_levi d S y hy hu]
  funext f
  rw [jacT, jacT, hp, hc]
end GlobalTheory.MixPer.JacHom
