-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.cenT_nB_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:27:55.230487+00:00
-- url     : https://prove2.me/submissions/fdbced80-5415-4e66-a25f-82abe828620f

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_22.hex_86.Thm_GlobalTheory_MixPer_JacHom_hom_space_symplectic_adjoint_inclusion_anisotropic_zero
import Theorems.hex_e1.hex_11.Thm_GlobalTheory_MixPer_JacHom_inv_nB_incAdj
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right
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
theorem _root_.solution (b : Mx D ρ T₀.rank) :
    cenT d S y (d.nB b) = symplOH S T (d.incAdj S y)
      (d.incX S (-((half D • (b ⬝ plus T₀ b)) ⬝ (d.pY ⬝ d.incAdj S y)))) := by
  rw [cenT, inv_nB_incAdj, GlobalTheory.OrientedHeis.symplOH_add_right, GlobalTheory.OrientedHeis.symplOH_add_right,
    GlobalTheory.OrientedHeis.symplOH_self, hom_space_symplectic_adjoint_inclusion_anisotropic_zero, zero_add, add_zero]
end GlobalTheory.MixPer.JacHom
