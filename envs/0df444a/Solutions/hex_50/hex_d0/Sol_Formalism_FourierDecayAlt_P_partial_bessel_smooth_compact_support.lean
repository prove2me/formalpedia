-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.partial_bessel_smooth_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:30.078505+00:00
-- url     : https://prove2.me/submissions/f2129094-d996-4fe1-9578-2d47dbcdc3d9

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_4a.hex_4e.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_iotL_iotL
import Theorems.hex_33.hex_6a.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_iotL_mem
import Theorems.hex_52.hex_21.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_loc_iot
import Theorems.hex_00.hex_bd.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_pbF_eq_Gt
import Theorems.hex_d9.hex_a4.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_gt_smooth
import Theorems.hex_53.hex_52.Thm_Formalism_FourierDecayAlt_P5_Rad_glev0
import Theorems.hex_97.hex_06.Thm_Formalism_FourierDecayAlt_P_CapelliUnderIntegral_glev0
import Theorems.hex_39.hex_ed.Thm_Formalism_FourierDecayAlt_P_CellSmoothness_glev0
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_5d.hex_53.Thm_Formalism_FourierDecayAlt_P_JFxB_glev0
import Theorems.hex_04.hex_64.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_glev0
import Theorems.hex_55.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx4_glev0
import Theorems.hex_2c.hex_91.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_glev0
import Theorems.hex_2c.hex_86.Thm_Formalism_FourierDecayAlt_P_WordKeyIdentity_glev0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PartialBesselProperness.PbLoc := by
  intro k p ρ n Wp Wq _ _ _ _ _ _ Bj B0 e _ H Cs hH hCs hHC Ω hΩ hP y hy hyG
  have hS := gt_smooth Bj B0 e hH hCs hHC hΩ hP
  have hmem : iotL k n y ∈ Q.Glev k n 0 ∩ iotL k n ⁻¹' Ω := by
    refine ⟨Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.glev0 (iotL_mem hyG), ?_⟩
    show iotL k n (iotL k n y) ∈ Ω
    rw [iotL_iotL]; exact hy
  obtain ⟨U', F', hU', hgU', hF', he⟩ := hS (iotL k n y) hmem
  have hloc : CapelliWordSumExpansion.Loc ⊤ (Gt Bj e (fun z => PBG.Kr B0 H (iotL k n z))) (iotL k n y) :=
    ⟨U', F', hU', hgU', hF', fun g hg hgG => he g hg (Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.glev0 hgG)⟩
  have heq : PBQ.pbF Bj B0 e H = fun z => Gt Bj e (fun y => PBG.Kr B0 H (iotL k n y)) (iotL k n z) :=
    funext (pbF_eq_Gt Bj B0 e H)
  rw [heq]
  exact loc_iot hloc
end Formalism.FourierDecayAlt.P
