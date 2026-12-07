-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.ptT_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:36:42.409101+00:00
-- url     : https://prove2.me/submissions/a8323c8e-d548-4690-bd8d-a6c60e41b232

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_bb.hex_cd.Thm_GlobalTheory_MixPer_JacHom_inv_incAdj
import Theorems.hex_df.hex_65.Thm_GlobalTheory_MixPer_JacHom_witt_anisotropic_projection_flag_unipotent_isotropic_zero
import Theorems.hex_bd.hex_55.Thm_GlobalTheory_MixPer_JacHom_witt_anisotropic_projection_flag_unipotent_anisotropic
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer.JacHom
theorem _root_.solution (hy : ∀ u ∈ UX D ρ, y ⬝ u.1 = y) {n n' : GA D T} (hn : n ∈ flagN d) (hn' : n' ∈ flagN d) :
    ptT d S y (n * n') = ptT d S y n + ptT d S y n' := by
  have e : ptT d S y (n * n') = d.p0 ⬝ (mt T n'⁻¹ ⬝ (mt T n⁻¹ ⬝ d.incAdj S y)) := by
    rw [ptT, _root_.mul_inv_rev, mt_mul, Matrix.mul_assoc]
  have e2 : d.p0 ⬝ (mt T n'⁻¹ ⬝ d.incAdj S y) = ptT d S y n' := rfl
  have hi := (flagN d).inv_mem hn'
  rw [e, inv_incAdj d S y hy hn, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, witt_anisotropic_projection_flag_unipotent_isotropic_zero d S hi,
    witt_anisotropic_projection_flag_unipotent_anisotropic d S hi, add_zero, e2, add_comm]
end GlobalTheory.MixPer.JacHom
