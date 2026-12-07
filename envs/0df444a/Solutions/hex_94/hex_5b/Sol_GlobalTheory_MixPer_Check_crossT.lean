-- Prove2me | solution 1 for GlobalTheory.MixPer.Check.crossT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:58:36.287142+00:00
-- url     : https://prove2.me/submissions/fb89fb78-3ab1-48f9-a788-e6ccece83add

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_MixPer_Check_sympl_left
import Theorems.hex_08.hex_39.Thm_GlobalTheory_MixPer_Check_splitT
import Theorems.hex_1f.hex_d9.Thm_GlobalTheory_MixPer_Check_symplectic_adjoint_inclusion_zero
import Theorems.hex_5e.hex_1b.Thm_GlobalTheory_MixPer_Check_moveT
import Theorems.hex_40.hex_06.Thm_GlobalTheory_MixModel_HypDec_symplOH_incX_incX
import Theorems.hex_96.hex_9a.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_sympl_inclAnisotropic_inclAnisotropic
import Theorems.hex_74.hex_f4.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_sympl_inclIsotropic_inclAnisotropic
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_MixModel_symplOH_skew
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right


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
theorem _root_.solution (h2 : mt T n⁻¹ ⬝ d.j0 = d.j0 + d.jX ⬝ β) (h3 : d.pY ⬝ mt T n⁻¹ = d.pY) (w₀ : WO S T₀) :
    symplOH S T₀ w₀ (ptT d S y n) = -symplOH S T (d.incX S (β ⬝ w₀)) (d.incAdj S y) := by
  have h := sympl_left S T n⁻¹ (d.inc0 S w₀) (d.incAdj S y)
  have z : symplOH S T (d.inc0 S w₀) (d.incAdj S y) = 0 := by rw [symplOH_skew, symplectic_adjoint_inclusion_zero, neg_zero]
  have z' : symplOH S T (d.inc0 S w₀) (d.incX S (xiT d n y)) = 0 := by
    rw [symplOH_skew, d.wittDecomp_sympl_inclIsotropic_inclAnisotropic, neg_zero]
  rw [splitT d n y h3, moveT d n β h2, z, GlobalTheory.OrientedHeis.symplOH_add_left, GlobalTheory.OrientedHeis.symplOH_add_right,
    GlobalTheory.OrientedHeis.symplOH_add_right, GlobalTheory.OrientedHeis.symplOH_add_right, GlobalTheory.OrientedHeis.symplOH_add_right, z, z',
    d.wittDecomp_sympl_inclAnisotropic_inclAnisotropic, d.symplOH_incX_incX, d.wittDecomp_sympl_inclIsotropic_inclAnisotropic, zero_add, add_zero, add_zero, zero_add] at h
  exact eq_neg_of_add_eq_zero_left h
end GlobalTheory.MixPer.Check
