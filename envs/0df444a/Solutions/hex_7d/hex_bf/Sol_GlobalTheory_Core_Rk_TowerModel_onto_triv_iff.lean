-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TowerModel.onto_triv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:00:06.070677+00:00
-- url     : https://prove2.me/submissions/8213de69-f164-45a8-ba48-a757b4ad963b

import Mathlib
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepsOnto
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopMultAndExtVInjective
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OntoOfSurjectiveDescents
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TowerModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (W : Tower D)
namespace GlobalTheory.Core.Rk.TowerModel
theorem _root_.solution : W.Onto W.triv ↔ W.Onto1 := by
  constructor
  · intro h y
    obtain ⟨T, _, hT, e⟩ := h y.1 y.2
    exact ⟨⟨T, hT⟩, Subtype.ext e.symm⟩
  · intro h T₀ h₀
    obtain ⟨x, hx⟩ := h ⟨T₀, h₀⟩
    exact ⟨x.1, x.2, x.2, by rw [show (⟨x.1, x.2⟩ : W.CX) = x from rfl, hx]⟩
end GlobalTheory.Core.Rk.TowerModel
