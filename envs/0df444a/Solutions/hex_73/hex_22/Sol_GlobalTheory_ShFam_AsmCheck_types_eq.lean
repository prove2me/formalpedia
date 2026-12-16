-- Prove2me | solution 1 for GlobalTheory.ShFam.AsmCheck.types_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:06.308414+00:00
-- url     : https://prove2.me/submissions/94770a46-7719-4948-a6c9-f99a788cc676

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.AsmCheck
variable {D : D7} {A : Amb D}
variable {T : Top D} {h : LawsP T} {F : SrcFam (ambOf T.Q h.pins.1)} {t : ParTie T.Q h.pins.1 F}
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL} {K : CutSt C} {R : ResSt C}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} {k : Kits F L C jC ng}
namespace GlobalTheory.ShFam.AsmCheck
theorem _root_.solution {P : FormsOver K R k} (hP : FormsAre h t K R k P) :
    P.KO = T.Q.c.F ∧ ∀ j w, P.Cusp j w = (recB h.toLawsCore).Cusp j w :=
  ⟨congrArg WeightFamilies.Prov.KO hP.base, fun j w => congrArg (fun B : WeightFamilies.Prov D => B.Cusp j w) hP.base⟩
end GlobalTheory.ShFam.AsmCheck
