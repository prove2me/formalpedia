-- Prove2me | solution 1 for GlobalTheory.Mem.SJ.cxFacts_of_prims
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:05:03.240239+00:00
-- url     : https://prove2.me/submissions/89d03017-b950-4ecd-91cc-280b577eec7a

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_bb.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_EvTieP
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_15.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CxFactsOfPrims
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ed.hex_01.Thm_Formalism_IndefR_Cx_CxCore_wf
import Theorems.hex_2a.hex_c8.Thm_Formalism_IndefR_Cx_CxData_theta_eV
import Theorems.hex_6e.hex_1f.Thm_Formalism_IndefR_Cx_definite_coordinates_in_good_part
import Theorems.hex_b5.hex_19.Thm_Formalism_IndefR_Links_EvTie_evTie_of_ok
import Theorems.hex_6b.hex_30.Thm_Formalism_IndefR_Links_complex_data_conditions_base_level_of_primitive_links
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField GlobalTheory.Mem.SJ
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ
namespace GlobalTheory.Mem.SJ
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (n : ℕ), A3.fam3.Ok3 n → A3.fam3.TypesSep3 → R.WeakCharacterisation F → PrimRows3 R F → CxFacts (R.toCx3 F) F.cr (F.eV (R.toCx3 F).zs) := by
  intro D G _ _ Pl0 I0 T A3 Ks _ _ _ R F n hOk hSep hC hP
  have hR := complex_data_conditions_base_level_of_primitive_links hOk hSep hC hP
  exact
    { wf := hR.wf true
      h2 := (hR.what₂ true).1
      pos := hR.h4pos
      theta := fun y => CxData.theta_eV _ _ _ _ hR.jIsoR (hR.levs true).1 (hR.levs true).2.1 (hR.levs true).2.2
        (definite_coordinates_in_good_part _ true) (EvTie.evTie_of_ok hOk F _) _ y }
end GlobalTheory.Mem.SJ
