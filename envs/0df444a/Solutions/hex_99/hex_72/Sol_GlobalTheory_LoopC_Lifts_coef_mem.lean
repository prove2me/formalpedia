-- Prove2me | solution 1 for GlobalTheory.LoopC.Lifts.coef_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:32:44.20624+00:00
-- url     : https://prove2.me/submissions/d2c71df3-fd88-411a-86ce-b078a221ae5a

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_12.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearFormsBoundedRepresentativesStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_53.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotent
import Theorems.hex_71.hex_95.Thm_GlobalTheory_LoopC_Lifts_hyp_fe
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Lifts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace GlobalTheory.LoopC.Lifts
theorem _root_.solution {u : D.what₂.Word} {F0 : Fb D u} (hB : IsBase D u F0) (a : Fin D.R.rS) {y : (hS D).V}
    (hy : y ∈ XS D F0) : (hS D).hT (D.sp.hypF a) y ∈ coefI D a := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, x, hx, rfl⟩ := hy
    rw [hB.1, map_smul, hyp_fe]
    split_ifs with h
    · subst h; rw [smul_eq_mul, mul_one]; exact hx
    · rw [smul_zero]; exact FractionalIdeal.zero_mem _
  | zero => rw [map_zero]; exact FractionalIdeal.zero_mem _
  | add y z _ _ h1 h2 =>
    rw [map_add]; exact (coefI D a : Submodule (𝓞 D.host.E) D.host.E).add_mem h1 h2
  | smul c y _ h =>
    rw [LinearMap.map_smul_of_tower]
    exact (coefI D a : Submodule (𝓞 D.host.E) D.host.E).smul_mem c h
end GlobalTheory.LoopC.Lifts
