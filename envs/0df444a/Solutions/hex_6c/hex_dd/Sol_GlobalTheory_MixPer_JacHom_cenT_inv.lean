-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.cenT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:10:26.133621+00:00
-- url     : https://prove2.me/submissions/b0d955b6-4637-44af-a6c6-8424715918fe

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_64.hex_95.Thm_GlobalTheory_MixPer_JacHom_symplOH_neg_right
import Theorems.hex_20.hex_a4.Thm_GlobalTheory_MixPer_JacHom_cenT_one
import Theorems.hex_ad.hex_27.Thm_GlobalTheory_MixPer_JacHom_ptT_inv
import Theorems.hex_b9.hex_63.Thm_GlobalTheory_MixPer_JacHom_cenT_mul
import Theorems.hex_3f.hex_f3.Thm_GlobalTheory_OrientedHeis_symplOH_self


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
theorem _root_.solution (hy : ∀ u ∈ UX D ρ, y ⬝ u.1 = y) {n : GA D T} (hn : n ∈ flagN d) :
    cenT d S y n⁻¹ = -cenT d S y n := by
  have h := cenT_mul d S y hy hn ((flagN d).inv_mem hn)
  rw [mul_inv_cancel, cenT_one, ptT_inv d S y hy hn, symplOH_neg_right, GlobalTheory.OrientedHeis.symplOH_self, neg_zero,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm
end GlobalTheory.MixPer.JacHom
