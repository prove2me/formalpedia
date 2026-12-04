-- Prove2me | solution 1 for GlobalTheory.HeightCounting.CGTrueModel.exists_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:22:16.210109+00:00
-- url     : https://prove2.me/submissions/e6ca4a34-ca3f-41e6-b954-8df7e42d61aa

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotNonemptyZero
import Theorems.hex_7e.hex_ec.Thm_GlobalTheory_HeightCounting_CGTrueModel_exists_cgTrue
import Theorems.hex_32.hex_bc.Thm_GlobalTheory_HeightCounting_CGTrueModel_exists_tie
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_75.Thm_GlobalTheory_RowTie_Model_exists_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.CGTrueModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.CuspRep NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.RowTie.Model
namespace GlobalTheory.HeightCounting.CGTrueModel
theorem _root_.solution (hL : GlobalTheory.Published.LocalLanglandsGL) (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (D : D7)
    (hE : IsEmpty D.nd.Loc) : ∃ (D' : D7) (T : GlobalTheory.RowTie.WDTie D'.nd D'.naut), Nonempty (CGTrue hL D' T) := by
  obtain ⟨D', h, ⟨T⟩⟩ := exists_tie D hE
  obtain ⟨K, hK⟩ := exists_cgTrue hL hF T h
  exact ⟨_, _, hK⟩
end GlobalTheory.HeightCounting.CGTrueModel
