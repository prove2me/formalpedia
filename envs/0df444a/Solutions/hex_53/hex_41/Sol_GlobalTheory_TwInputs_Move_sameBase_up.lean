-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.sameBase_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:47:12.702673+00:00
-- url     : https://prove2.me/submissions/7d0adff9-263e-4b73-ae9b-2cd21be2b4a7

import Mathlib
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameData
import Theorems.hex_13.hex_68.Thm_GlobalTheory_TwInputs_Move_SameTwist_refl
import Theorems.hex_f5.hex_d1.Thm_GlobalTheory_TwInputs_Move_SameBase_refl
import Theorems.hex_77.hex_82.Thm_GlobalTheory_TwInputs_Move_SameData_refl
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_TwistChoice_SameExport_refl
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_TwistChoice_SameField_refl
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7}
variable (r : Rest D)
namespace GlobalTheory.TwInputs.Move
theorem _root_.solution {S T : HSp D} (B : Base S T) : SameBase B (baseUp r B) :=
  ⟨(HEq.refl B.F.ψ), (HEq.refl B.F.θ), (HEq.refl B.F.sT), (HEq.refl B.F.BS), (HEq.refl B.F.BT), (HEq.refl B.F.ΛS), (HEq.refl B.F.ΛT), (HEq.refl B.F.βS), (HEq.refl B.F.βT), (HEq.refl B.F.f₀), (HEq.refl B.G.Pg), (HEq.refl B.G.P), (HEq.refl B.G.mu),
    ⟨(HEq.refl B.de.Q), (HEq.refl B.de.chi), (HEq.refl B.de.res)⟩, (HEq.refl B.w.p), (HEq.refl B.w.q), (HEq.refl B.w.ap), (HEq.refl B.w.am), (HEq.refl B.w.c), (HEq.refl B.w.lam),
    (HEq.refl B.mu0), (HEq.refl B.eta)⟩
end GlobalTheory.TwInputs.Move
