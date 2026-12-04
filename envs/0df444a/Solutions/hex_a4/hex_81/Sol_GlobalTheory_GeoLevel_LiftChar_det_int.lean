-- Prove2me | solution 1 for GlobalTheory.GeoLevel.LiftChar.det_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:20:17.981631+00:00
-- url     : https://prove2.me/submissions/0839b703-3703-4aff-a56d-c82a383a56a5

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIntegralUnitRootNormOneAdele
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Theorems.hex_55.hex_24.Thm_GlobalTheory_GeoLevel_LiftChar_det_pullGen
import Theorems.hex_e1.hex_2e.Thm_GlobalTheory_GeoLevel_LiftChar_det_finR
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c8.hex_a5.Thm_GlobalTheory_GeoLevel_unswap_int
import Theorems.hex_ed.hex_ad.Thm_GlobalTheory_GeoLevel_unswap_swap
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoLevel GlobalTheory.GeoLevel.LiftChar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace GlobalTheory.GeoLevel.LiftChar
theorem _root_.solution (V : HSp D) {r : ℕ} (hr : V.rank = r) (β : GL (Fin r) (EAf D)) (κ : GA D V)
    (h : finR V hr κ ∈ Formalism.L2.DIV.St β) : (finHom V κ).1.det ∈ intAE D := by
  have e1 := det_pullGen (F := D.host.F) (E := D.host.E) β ⟨finR V hr κ, h⟩
  have e2 := e1.trans (det_finR V hr κ)
  have e5 : (finHom V κ).1.det = finPart D (matHom V κ).1.det := ((finPart D).map_det _).symm
  have e3 := unswap_int (D := D) (Formalism.L2.DIV.pullFr β ⟨finR V hr κ, h⟩).1.det
  rw [e5, ← unswap_swap (finPart D (matHom V κ).1.det), ← e2]
  exact e3
end GlobalTheory.GeoLevel.LiftChar
