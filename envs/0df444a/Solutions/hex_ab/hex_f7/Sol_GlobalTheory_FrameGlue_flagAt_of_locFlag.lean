-- Prove2me | solution 1 for GlobalTheory.FrameGlue.flagAt_of_locFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:33:49.538828+00:00
-- url     : https://prove2.me/submissions/3b42a8e2-ef71-45a2-9a70-4e5442378d13

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_37.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowOfFramesTriv
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMapGenericPointSpecializesStatement
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializesStatement
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesModPGenericOpenStatement
import Definitions.hex_4e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionUnitsGenericOpenStatement
import Definitions.hex_85.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModpFramesPullbackStatement
import Definitions.hex_2c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModpFramesPowerSectionsLiftStatement
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagAtOfLocalFlag
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5f.hex_d9.Thm_GlobalTheory_T_cover_map_generic_point_specializes
import Theorems.hex_eb.hex_a0.Thm_GlobalTheory_T_cover_morphism_generic_point_specializes
import Theorems.hex_c2.hex_6f.Thm_GlobalTheory_T_frames_mod_p_generic_open
import Theorems.hex_41.hex_08.Thm_GlobalTheory_T_modp_frames_power_sections_lift
import Theorems.hex_07.hex_da.Thm_GlobalTheory_T_modp_frames_pullback
import Theorems.hex_c5.hex_86.Thm_GlobalTheory_T_small_section_units_generic_open
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameGlue
namespace GlobalTheory.FrameGlue
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (C : CxSt F) (N : ℕ) (A : Fin N → Adl C Y) (p : ℕ), p.Prime → LocFlag A p → FlagAt A p := by
  intro F _ _ Y C N A p hp hloc
  obtain ⟨V, W, ι, U, M, c, hW, hcov, hM, hunit, htest⟩ := hloc
  have hη := GlobalTheory.T.cover_map_generic_point_specializes F Y V
  obtain ⟨c', hc', hfr⟩ := GlobalTheory.T.frames_mod_p_generic_open F Y C N A p hp V hη W ι U M c hW hcov hM hunit htest
  refine ⟨V, fun V' π _ hlies L hL m hN Z _ ιZ hpZ => ?_⟩
  have hπ := GlobalTheory.T.cover_morphism_generic_point_specializes F Y V V' π hlies
  exact GlobalTheory.T.modp_frames_power_sections_lift V'.X p ι N (fun a => π ⁻¹ᵁ U a) _ _ (GlobalTheory.T.modp_frames_pullback V.X V'.X π hπ p ι N U M c' hfr) L hL m
    (fun i => GlobalTheory.T.small_section_units_generic_open F Y C (A i) p hp V hη W ι U (fun a => c a i) (fun a => c' a i) hW (fun a => hc' a i)
      (fun a z hz => hunit a i z hz) (fun v hv e y hy z yt h1 h2 a ha => (htest v hv e y hy z yt h1 h2 a ha).1 i)
      V' π hπ hlies (L i) m (hN i)) Z ιZ hpZ
end GlobalTheory.FrameGlue
