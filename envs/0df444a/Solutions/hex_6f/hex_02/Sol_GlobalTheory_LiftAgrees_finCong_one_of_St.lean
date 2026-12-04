-- Prove2me | solution 1 for GlobalTheory.LiftAgrees.finCong_one_of_St
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:51.514128+00:00
-- url     : https://prove2.me/submissions/f532033b-3b1e-47cb-8d93-c410879f2d3b

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevAgreesOfIsLift
import Theorems.hex_58.hex_42.Thm_GlobalTheory_LevSplit_mem_St_iff
import Theorems.hex_ff.hex_51.Thm_GlobalTheory_LiftLevel_latHat_iff_frame
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftAgrees
open Formalism.IndefR Formalism.L2.DIV
variable {D : D7}
namespace GlobalTheory.LiftAgrees
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (h : Formalism.IndefR.Links.IsSDFrame V β Λ 1) {κ : GA D V}
    (hκ : Lev.finE V κ ∈ St β) : GlobalTheory.Member.FinCong V 1 κ := by
  have hβ : IsFrame β Λ := h.choose_spec.1
  intro z hz
  have h1 := ((GlobalTheory.LevSplit.mem_St_iff β Λ hβ _).1 hκ).1 _ ((GlobalTheory.LiftLevel.latHat_iff_frame h z).1 hz)
  refine ⟨(finHom V κ).1 *ᵥ z - z, sub_mem ?_ hz, (one_smul _ _).symm⟩
  refine (GlobalTheory.LiftLevel.latHat_iff_frame h _).2 ?_
  convert h1 using 1
  funext i
  exact RingHom.map_mulVec (Lev.swapAE D) _ z i
end GlobalTheory.LiftAgrees
