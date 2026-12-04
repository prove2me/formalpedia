-- Prove2me | solution 1 for GlobalTheory.FunObj.TestLatModel.isTestLat_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:56:06.954484+00:00
-- url     : https://prove2.me/submissions/63bed77e-0969-4eb5-ad57-e6c18d68e61e

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_3c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClPlusAndExistsCoords
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG Formalism.IndefR
open GlobalTheory.ChiGrid GlobalTheory.TestLat GlobalTheory.CoefModel
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.TestLatModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GlobalTheory.ChiGrid.GridData L sc}
namespace GlobalTheory.FunObj.TestLatModel
theorem _root_.solution {rp : ClassReps G} {n : ℕ} {e : Fin n ≃ TestIx G × VVIdx (LaP G)} {X X' M M'}
    (h : IsTestLat G rp n e X M) (h' : IsTestLat G rp n e X' M') : M = M' := h.2.trans h'.2.symm
end GlobalTheory.FunObj.TestLatModel
