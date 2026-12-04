-- Prove2me | solution 1 for GlobalTheory.FunObj.fPsiPhi_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:50:22.080214+00:00
-- url     : https://prove2.me/submissions/bdcb0a27-cbd8-4055-b7fb-6f5224cdc2dd

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Theorems.hex_78.hex_8e.Thm_GlobalTheory_FunObj_pathLift_smul
import Theorems.hex_c3.hex_2b.Thm_GlobalTheory_FunObj_Bplus_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {G : GridData L sc}
variable (W : G.Weil) (M : Vol G)
variable {X Y Z : Node}
namespace GlobalTheory.FunObj
theorem _root_.solution (ρ : G.RealVec) {c : CoefA (G.V (.top 0))} (ξ : Module.Dual ℂ c.W) (a b : ℂ)
    (Ψ : Bridge.Gf (G.V (.top 0)) → c.W) (Φ : G.Datum) (u : GA D (Yc D 0) → ℂ) :
    fPsiPhi W M ρ ξ (a • Ψ) Φ (b • u) = a * b * fPsiPhi W M ρ ξ Ψ Φ u := by
  have e : thetaChi W M ρ Φ (b • u) = b • thetaChi W M ρ Φ u := pathLift_smul W M (X := .grid 0 0) b u _ _
  rw [fPsiPhi, map_smul, e, Bplus_smul]; rfl
end GlobalTheory.FunObj
