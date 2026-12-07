-- Prove2me | solution 1 for GlobalTheory.MixPer.Check.cenT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:57:21.093151+00:00
-- url     : https://prove2.me/submissions/0e5a18cc-2b66-407c-b78e-f5203a054dd2

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_08.hex_39.Thm_GlobalTheory_MixPer_Check_splitT
import Theorems.hex_1f.hex_d9.Thm_GlobalTheory_MixPer_Check_symplectic_adjoint_inclusion_zero
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_MixModel_symplOH_skew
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (n : GA D T) (β : Mx D ρ T₀.rank)
  (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer.Check
theorem _root_.solution (h3 : d.pY ⬝ mt T n⁻¹ = d.pY) :
    cenT d S y n = -symplOH S T (d.incX S (xiT d n y)) (d.incAdj S y) := by
  rw [cenT, splitT d n y h3, GlobalTheory.OrientedHeis.symplOH_add_right, GlobalTheory.OrientedHeis.symplOH_add_right, symplectic_adjoint_inclusion_zero,
    GlobalTheory.OrientedHeis.symplOH_self, add_zero, add_zero, symplOH_skew]
end GlobalTheory.MixPer.Check
