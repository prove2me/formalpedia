-- Prove2me | solution 1 for Besicovitch.SixPointFiniteProperty.forcesOneRectifiability_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:08.459772+00:00
-- url     : https://prove2.me/submissions/dff7c149-14db-484e-a8a8-5230ee1aa753

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_c7.hex_2c.Def_Besicovitch_BPC_Rectifiability
public import Definitions.hex_d9.hex_2f.Def_Besicovitch_BPC_SixPointTransfer
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_92.hex_bb.Def_Besicovitch_Main_Bound
public import Theorems.hex_19.hex_dd.Thm_Besicovitch_BesicovitchPairCondition_forcesOneRectifiability
public import Theorems.hex_43.hex_99.Thm_Besicovitch_SixPointFiniteProperty_besicovitchPairCondition
public import Theorems.hex_18.hex_5b.Thm_Besicovitch_SixPointPacking_scaleRadii_totalRadius
public import Theorems.hex_8c.hex_75.Thm_Besicovitch_SixPointPacking_transport_totalRadius
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
public import Theorems.hex_8b.hex_9e.Thm_Besicovitch_finiteBallUnion_nonempty
public import Theorems.hex_d1.hex_76.Thm_Besicovitch_isCountablyOneRectifiable_empty
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
public import Theorems.hex_f6.hex_53.Thm_Besicovitch_mem_colorBallUnion
public import Theorems.hex_2d.hex_58.Thm_Besicovitch_mem_finiteBallUnion
public import Theorems.hex_e4.hex_d0.Thm_Besicovitch_setEDist_empty_left
attribute [local simp] Besicovitch.SixPointPacking.scaleRadii_totalRadius
attribute [local simp] Besicovitch.SixPointPacking.transport_totalRadius
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates
attribute [local simp] Besicovitch.finiteBallUnion_nonempty
attribute [local simp] Besicovitch.isCountablyOneRectifiable_empty
attribute [local simp] Besicovitch.mem_badConvexSets
attribute [local simp] Besicovitch.mem_colorBallUnion
attribute [local simp] Besicovitch.mem_finiteBallUnion
attribute [local simp] Besicovitch.setEDist_empty_left



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
namespace SixPointFiniteProperty
theorem _root_.solution {s : ℝ}
    (hfinite : SixPointFiniteProperty E s) (hs : 0 < s) (hs_one : s < 1) {gamma : ℝ}
    (hs_gamma : s < gamma) :
    ForcesOneRectifiability E (ENNReal.ofReal gamma) := by
  let beta := (s + min gamma 1) / 2
  have hs_min : s < min gamma 1 := lt_min_iff.mpr ⟨hs_gamma, hs_one⟩
  have hs_beta : s < beta := by
    dsimp only [beta]
    linarith
  have hbeta_min : beta < min gamma 1 := by
    dsimp only [beta]
    linarith
  have hbeta_gamma : beta < gamma := hbeta_min.trans_le (min_le_left _ _)
  have hbeta_one : beta < 1 := hbeta_min.trans_le (min_le_right _ _)
  have hpair : BesicovitchPairCondition E beta :=
    hfinite.besicovitchPairCondition hs hs_beta
  exact hpair.forcesOneRectifiability (hs.trans hs_beta) hbeta_one hbeta_gamma
end SixPointFiniteProperty
end Besicovitch
