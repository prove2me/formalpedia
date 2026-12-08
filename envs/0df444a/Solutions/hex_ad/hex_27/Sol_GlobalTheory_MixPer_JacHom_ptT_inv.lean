-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.ptT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:01:43.014778+00:00
-- url     : https://prove2.me/submissions/62ab078e-7c39-40ef-9efb-e634d7ac0622

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_a2.hex_cf.Thm_GlobalTheory_MixPer_JacHom_ptT_one
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_MixPer_JacHom_ptT_mul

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
    ptT d S y n⁻¹ = -ptT d S y n := by
  have h := ptT_mul d S y hy ((flagN d).inv_mem hn) hn
  rw [inv_mul_cancel, ptT_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm
end GlobalTheory.MixPer.JacHom
