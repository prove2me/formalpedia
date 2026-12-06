-- Prove2me | solution 1 for GlobalTheory.LevelProduct.cmp_mem_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:28.687723+00:00
-- url     : https://prove2.me/submissions/3ff37dc9-844d-4830-9524-c1d495a4892b

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_LevelProduct_piece_mem_St
import Theorems.hex_64.hex_75.Thm_GlobalTheory_LevelProduct_cmp_mem_GfC
import Theorems.hex_3e.hex_a5.Thm_GlobalTheory_LevelProduct_finE_cmp
import Theorems.hex_51.hex_c1.Thm_GlobalTheory_LevelProduct_red_cases
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
open GlobalTheory GlobalTheory.LevelProduct
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
namespace GlobalTheory.LevelProduct
theorem _root_.solution (hH : L.P.H = ⊥) {g : GA D V} (hg : g ∈ levG V β L) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    cmp V v g ∈ levG V β L := by
  have hx : finE V g ∈ lev D.sp.cm V.gram β L := hg.2
  have hS := parLev_St hx.1
  have hU := finE_mem_UA V (cmp V v g)
  refine ⟨cmp_mem_GfC V v g, ?_⟩
  show finE V (cmp V v g) ∈ lev D.sp.cm V.gram β L
  rw [finE_cmp] at hU ⊢
  have hSv := piece_mem_St (phi_idem v) (phi_idem' v) hS
  have h1 : rTup β L (finE V g) = 1 := by
    have := hx.2
    rw [hH] at this
    exact Subgroup.mem_bot.1 this
  refine mem_lev.2 ⟨mem_parLev.2 ⟨hU, hSv, fun PP hP => ?_, fun PP hP => ?_⟩, ?_⟩
  · rcases red_cases hS v PP with e | e <;> rw [e]
    · exact parLev_g hx.1 hP
    · exact Subgroup.one_mem _
  · rcases red_cases hS v PP with e | e <;> rw [e]
    · exact parLev_q hx.1 hP
    · exact Subgroup.one_mem _
  · rw [hH]
    refine Subgroup.mem_bot.2 (funext fun PP => ?_)
    show upperLeftBlock L.hr (redFn β PP.1 _) = 1
    rcases red_cases hS v PP.1 with e | e <;> rw [e]
    · exact congrFun h1 PP
    · exact blockDiagonalExtendByOnePrimeField_one _ _
end GlobalTheory.LevelProduct
