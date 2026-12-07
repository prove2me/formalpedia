-- Prove2me | solution 1 for GlobalTheory.Mem.Df.Model.nontrivial_reference_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:21:40.751417+00:00
-- url     : https://prove2.me/submissions/056c7d04-b741-493d-9adc-2d6a0d80abf6

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyNStageProvisional
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_53.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissible
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NontrivialReferenceForms
import Theorems.hex_30.hex_75.Thm_GlobalTheory_Mem_Df_Model_nontrivial_symF
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_bb.hex_96.Thm_Formalism_L2_Col_Dat_Ok_rowsNonzero
import Theorems.hex_36.hex_42.Thm_Formalism_L2_Col_rPsym_le
import Theorems.hex_38.hex_4b.Thm_Formalism_L2_Col_signCondition_trivialTuple
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_4d.hex_eb.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_fromHecke
import Theorems.hex_e2.hex_cc.Thm_GlobalTheory_Mem_Col2_finrank_MtP
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_58.hex_f2.Thm_GlobalTheory_T_definiteBaseData_admissible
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.RowsRestModel
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df GlobalTheory.Mem.Df.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (hX : B.fields.Ok)
set_option maxHeartbeats 1000000
include hX
namespace GlobalTheory.Mem.Df.Model
theorem _root_.solution (h : I.Ok) : Nontrivial (MtCx I I.mu0) := by
  have hD := GlobalTheory.T.definiteBaseData_admissible B X I.Ch h.ch_ok h.fromHecke
  have hs : XiSign (B.primes X) I.sel (I.tup I.mu0 : Chr B.fields.F B.fields.E B.fields.K) := by
    rw [I.trueColumn_tuple_trivial_eq_one]
    exact signCondition_trivialTuple I.sel I.S
  have h1 := (hD.rowsNonzero I.sel (I.tup I.mu0) hs (rPsym I.Ch) (rPsym_le I.Ch)).1
  have h2 := finrank_MtP (X := B.fields) (Pr := B.primes X) B.wts I.Ch I.sel (I.tup I.mu0) (rPsym I.Ch) B.embLL hX
  exact nontrivial_symF (X := B.fields) (Pr := B.primes X) B.wts I.Ch I.sel (I.tup I.mu0) B.embLL
    (Module.nontrivial_of_finrank_pos (R := ℂ) (h2.symm ▸ h1))
end GlobalTheory.Mem.Df.Model
