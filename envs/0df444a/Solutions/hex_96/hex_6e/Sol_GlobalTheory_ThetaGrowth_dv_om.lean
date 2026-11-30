-- Prove2me | solution 1 for GlobalTheory.ThetaGrowth.dv_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:21:06.679134+00:00
-- url     : https://prove2.me/submissions/b49bbdc4-de83-46b0-a798-2647a2af7f39

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_ThetaGrowth_actO_iota
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_ThetaGrowth_mov_mov_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_68.hex_c2.Thm_GlobalTheory_OrientedHeis_om_dLine
import Theorems.hex_21.hex_0c.Thm_GlobalTheory_WeilVacMove_om_dLine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology Pointwise ENNReal
open GlobalTheory GlobalTheory.ThetaGrowth
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {χS χT : (Formalism.L2.Theta.AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
namespace GlobalTheory.ThetaGrowth
theorem _root_.solution (hom : IsWeilDatumO ψ S T χS χT om) (hc : Chart θ σ) (g : GA D S) (h : GA D T) (u : RW T S)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    dv θ σ S T u (om (g, h) f) = om (g, h) (dv θ σ S T (mov θ g⁻¹ h⁻¹ u) f) := by
  obtain ⟨L, hL, e, e'⟩ := exists_line hc hom.std (mov θ g⁻¹ h⁻¹ u)
  obtain ⟨L', hL', d, d'⟩ := exists_line hc hom.std u
  rw [e', d', om_dLine hom hc.inf g h hL hL' (fun t => by rw [e, d, ← actO_iota hc, mov_mov_inv hc]) hf]
end GlobalTheory.ThetaGrowth
