-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.weilDatum_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:59:20.628113+00:00
-- url     : https://prove2.me/submissions/f3f987d6-31ac-42fb-90da-b9ca7301a99a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
import Theorems.hex_9e.hex_73.Thm_GlobalTheory_Mem_R3_Tr_thetaFun_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem
open GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C)
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
set_option linter.unusedVariables false
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution : ∀ ψ S T x1 x2 ω, @IsWeilDatumO a.D ψ S T x1 x2 ω → @IsWeilDatumO b.D ((ψ)) ((S)) ((T)) ((x1)) ((x2)) ((ω)) := fun ψ S T x1 x2 ω h =>
  { std := (h.std)
    hecS := (h.hecS)
    hecT := (h.hecT)
    resS := (h.resS)
    resT := (h.resT)
    om_pres := by rewrite [thetaFun_eq a b]; exact (h.om_pres)
    om_heis := by rewrite [thetaFun_eq a b]; exact (h.om_heis)
    om_aut := by rewrite [thetaFun_eq a b]; exact (h.om_aut)
    om_cont := by rewrite [thetaFun_eq a b]; exact (h.om_cont)
    om_unit := by rewrite [thetaFun_eq a b]; exact (h.om_unit)
    om_split := by rewrite [thetaFun_eq a b]; exact (h.om_split) }
end GlobalTheory.Mem.R3.Tr
