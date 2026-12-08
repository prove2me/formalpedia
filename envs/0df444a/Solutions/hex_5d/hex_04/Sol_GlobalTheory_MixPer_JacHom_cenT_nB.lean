-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.cenT_nB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:52:59.918838+00:00
-- url     : https://prove2.me/submissions/545a1b47-460d-4c55-981b-8b0f83245f5c

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_d7.hex_e9.Thm_GlobalTheory_MixPer_JacHom_eq_zero_of_eq_neg
import Theorems.hex_6c.hex_dd.Thm_GlobalTheory_MixPer_JacHom_cenT_inv
import Theorems.hex_ae.hex_6e.Thm_GlobalTheory_MixPer_JacHom_cenT_nB_eq
import Theorems.hex_c2.hex_52.Thm_GlobalTheory_MixModel_HypDec_nB_inv
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_MixModel_HypDec_nB_mem_NFlag
import Theorems.hex_ca.hex_df.Thm_GlobalTheory_MixModel_plus_neg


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
theorem _root_.solution (hy : ∀ u ∈ UX D ρ, y ⬝ u.1 = y) (b : Mx D ρ T₀.rank) : cenT d S y (d.nB b) = 0 := by
  have h1 : cenT d S y (d.nB (-b)) = cenT d S y (d.nB b) := by
    rw [cenT_nB_eq, cenT_nB_eq, plus_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h2 := cenT_inv d S y hy (d.nB_mem_NFlag b)
  rw [d.nB_inv, h1] at h2
  exact eq_zero_of_eq_neg h2
end GlobalTheory.MixPer.JacHom
