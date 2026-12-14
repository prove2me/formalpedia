-- Prove2me | solution 1 for GlobalTheory.FinPl.SplitPhi.one_sub_e_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:54:07.23225+00:00
-- url     : https://prove2.me/submissions/98fcacae-e7d4-4769-8315-d42d2469e74a

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_67.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointsLieOverDistinctPlacesStatement
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Definitions.hex_76.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartCharacterTrivialOnStandardPairStabilizer
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_05.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPlaceComponentRingHomIntegral
import Theorems.hex_9b.hex_d5.Thm_GlobalTheory_FinPl_SplitPhi_prV_toEAf_eps
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f9.hex_4d.Thm_Formalism_NormUnitaryCountingLemmas_NU_sub_sub
import Theorems.hex_c1.hex_a3.Thm_Formalism_UG_P_afsplit_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdForm
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SplitPhi
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FinPl.SplitPhi
theorem _root_.solution (p : SplitPt D k) (y : EAf D)
    (hy : ∀ w, w ≠ p.v → Formalism.UG.prV (E := D.host.E) w y = 0) :
    (1 - toEAf D p.e) * y = toEAf D (cA D p.e) * y := by
  obtain ⟨ε, hε, he⟩ := p.above
  rw [← sub_eq_zero, ← sub_mul, sub_sub, ← RingHom.map_add, he]
  refine Formalism.UG.P.afsplit_inj _ fun w => ?_
  rw [map_mul]
  by_cases hw : w = p.v
  · subst hw; rw [map_sub, map_one, prV_toEAf_eps p hε, sub_self, zero_mul]
  · rw [hy w hw, mul_zero]
end GlobalTheory.FinPl.SplitPhi
