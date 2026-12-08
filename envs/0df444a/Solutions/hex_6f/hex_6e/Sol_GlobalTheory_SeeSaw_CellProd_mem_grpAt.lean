-- Prove2me | solution 1 for GlobalTheory.SeeSaw.CellProd.mem_grpAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:58:42.753864+00:00
-- url     : https://prove2.me/submissions/7a05f946-5856-4964-9f40-01cb420f017f

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOff
import Definitions.hex_3e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawProdLocalCellsDistinctPlaces
import Theorems.hex_9f.hex_e8.Thm_GlobalTheory_SeeSaw_CellProd_idAt_le
import Theorems.hex_3b.hex_c8.Thm_GlobalTheory_SeeSaw_CellProd_mem_idAt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.CellProd
variable {D : D7} {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k']
namespace GlobalTheory.SeeSaw.CellProd
theorem _root_.solution (q : SplitPt D k) {V : HSp D} {g : GA D V} (hg : SuppAt q.e V g) {P : Pl D → Prop} (hP : P q.v) :
    g ∈ grpAt V P := by
  rw [grpAt, congGrp, MonoidHom.mem_ker]
  ext i j
  change Ideal.Quotient.mk _ (mt V g i j) = (1 : Matrix (Fin V.rank) (Fin V.rank) _) i j
  rw [← Matrix.map_one (Ideal.Quotient.mk (idAt D P)) (map_zero _) (map_one _), Matrix.map_apply, Ideal.Quotient.eq]
  exact idAt_le (fun v (e : v = q.v) => e ▸ hP) (mem_idAt q (hg i j))
end GlobalTheory.SeeSaw.CellProd
