-- Prove2me | solution 1 for GlobalTheory.Fc.Row.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:34:22.411535+00:00
-- url     : https://prove2.me/submissions/72b9a3a1-784a-46e5-8761-66857fd6621d

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Theorems.hex_8c.hex_d4.Thm_GlobalTheory_Fc_EvP_mono
import Theorems.hex_4f.hex_2e.Thm_GlobalTheory_Fc_Built_ind
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_c6.hex_a3.Thm_GlobalTheory_Fc_IsSel_mono
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_b1.hex_60.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ShortG_mono
import Theorems.hex_cd.hex_fc.Thm_Formalism_MainNotions_Pk_EvD_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}
variable {Bd' : BdT} {Q' : V4.Slot} {Lk' : LkT Bd'} (π : ∀ D O c, Bd D O c → Bd' D O c)
namespace GlobalTheory.Fc
namespace Row
theorem _root_.solution (hQ : ∀ K X f T c, Q K X f T c → Q' K X f T c)
    (hL : ∀ (K : Ctx) (β : BPt K) (c : ℝ) (b : Bd β.D β.O c), β.Is Q → Lk K β c b → Lk' K β c (π _ _ c b))
    {H : ∀ 𝒜 : FamClass, RawSel Bd' 𝒜 → Prop} (h : Row Q' Lk' H) : Row Q Lk fun 𝒜 σ => H 𝒜 (RawSel.map π σ) := by
  obtain ⟨E, e, h⟩ := h
  have hb : ∀ κ D O c (b : Bd D O c), Built Q Lk κ D O c b → Built Q' Lk' κ D O c (π D O c b) := fun κ D O c b hb =>
    Built.ind (R := fun D O c b => Built Q' Lk' κ D O c (π D O c b))
      (fun K β c b h0 h1 h2 => Built.intro h0 (hQ _ _ _ _ _ h1) (hL K β c b h1 h2)) hb
  refine ⟨fun κ D O c b => E κ D O c (π D O c b),
    EvP.mono (fun _ K _ H β hq c b hl => H β (hQ _ _ _ _ _ hq) c _ (hL K β c b hq hl)) e, fun 𝒜 σ s => h 𝒜 _ fun Fm hc => ?_⟩
  obtain ⟨κ, h1, h2, h3⟩ := s Fm hc
  exact ⟨κ, h1, h2, fun x hx i => ⟨hb _ _ _ _ _ (h3 x hx i).1, (h3 x hx i).2⟩⟩
end Row
end GlobalTheory.Fc
