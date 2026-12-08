-- Prove2me | solution 1 for GlobalTheory.CongSelfDual.congLev_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:32:29.319861+00:00
-- url     : https://prove2.me/submissions/0e5d4b58-af99-4d00-92bd-9e560bd7be45

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_10.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatLConjIIffHform
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_a6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryLatticeCongruenceMemConjugateIdealInf
import Theorems.hex_72.hex_60.Thm_GlobalTheory_CongSelfDual_inId_inf
import Theorems.hex_2a.hex_26.Thm_GlobalTheory_CongSelfDual_inId_neg
import Theorems.hex_e9.hex_88.Thm_GlobalTheory_CongSelfDual_hform_sub_left
import Theorems.hex_d4.hex_b5.Thm_GlobalTheory_CongSelfDual_hform_sub_right
import Theorems.hex_08.hex_76.Thm_GlobalTheory_CongSelfDual_hform_unitary
import Theorems.hex_b8.hex_92.Thm_GlobalTheory_CongSelfDual_conjI_eq
import Theorems.hex_ef.hex_3b.Thm_GlobalTheory_CongSelfDual_inId_hform
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_AdelicFrame_exists_isFrame
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_0d.hex_e5.Thm_GlobalTheory_ChiGrid_mem_congLev
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_63.hex_58.Thm_GlobalTheory_FrameIdeal_col_mem_hatL
import Theorems.hex_e0.hex_1a.Thm_GlobalTheory_FrameIdeal_key_iff
import Theorems.hex_f1.hex_b7.Thm_GlobalTheory_FrameIdeal_mem_hatL_smul_iff
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_8a.hex_73.Thm_PI_UnitaryGroupMassFormula_LCG_DualI_hform_sub_right
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CongSelfDual
variable {D : D7}
local notation "σA" => Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)
local notation "ιA" => Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)
set_option maxHeartbeats 1000000
namespace GlobalTheory.CongSelfDual
theorem _root_.solution : ∀ {D : D7} (V : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)), IsSelfDualC V Λ → ∀ (𝔪 : Ideal (𝓞 D.host.E)) (g : GL (Fin V.rank) (Lev.EAf D)), g ∈ congLev D.sp.cm V.gram Λ 𝔪 → g ∈ congLev D.sp.cm V.gram Λ (𝔪 ⊓ D.host.conj • 𝔪) := by
  intro D V Λ hsd 𝔪 g hg
  rw [GlobalTheory.ChiGrid.mem_congLev] at hg ⊢
  obtain ⟨g1, g2, g3⟩ := hg
  obtain ⟨β, hfr⟩ : ∃ β : GL (Fin V.rank) (Lev.EAf D), Formalism.L2.DIV.IsFrame β Λ :=
    GlobalTheory.AdelicFrame.exists_isFrame D.host.F Λ hsd.1.fg hsd.1.span_eq_top
  refine ⟨g1, g2, fun y hy => ?_⟩
  have hm := g3 y hy
  have hU : Formalism.UG.cT (Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)) g.1 *
      V.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) * g.1 =
      V.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) := g1
  have hc : g.1 *ᵥ y - y ∈ Formalism.L2.Herm.hatL (F := D.host.F) (GlobalTheory.SW.conjI 𝔪 • Λ) := by
    rw [GlobalTheory.FrameIdeal.mem_hatL_smul_iff β Λ hfr]
    refine (GlobalTheory.FrameIdeal.key_iff hsd hfr 𝔪 _).2 fun j => ?_
    have hx : (β.1)ᵀ j ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ := by
      have h0 := GlobalTheory.FrameIdeal.col_mem_hatL (D := D) (β := β) (Λ := Λ) hfr j
      rwa [Matrix.mulVec_single_one] at h0
    have e : Formalism.UG.hform (Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F))
        (V.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F))) (g.1 *ᵥ y - y) (fun c => β.1 c j) =
        -Formalism.UG.hform (Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F))
          (V.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F))) (g.1 *ᵥ y)
          (g.1 *ᵥ (β.1)ᵀ j - (β.1)ᵀ j) := by
      rw [hform_sub_left, hform_sub_right, hform_unitary _ _ _ hU]
      have : (fun c => β.1 c j) = (β.1)ᵀ j := rfl
      rw [this]; ring
    rw [e]
    exact inId_neg (inId_hform hsd hfr ((g2 y).1 hy) (g3 _ hx))
  rw [conjI_eq] at hc
  rw [GlobalTheory.FrameIdeal.mem_hatL_smul_iff β Λ hfr] at hm hc ⊢
  exact fun i => inId_inf (hm i) (hc i)
end GlobalTheory.CongSelfDual
