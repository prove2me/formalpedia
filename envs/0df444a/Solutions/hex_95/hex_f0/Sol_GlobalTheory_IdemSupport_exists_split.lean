-- Prove2me | solution 1 for GlobalTheory.IdemSupport.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:10:24.867731+00:00
-- url     : https://prove2.me/submissions/8211b781-53a0-4330-8c4f-55b27102ffb1

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Theorems.hex_fc.hex_75.Thm_GlobalTheory_IdemSupport_mix_split
import Theorems.hex_6f.hex_67.Thm_GlobalTheory_IdemSupport_smul_mix
import Theorems.hex_47.hex_74.Thm_GlobalTheory_IdemSupport_mt_inj
import Theorems.hex_99.hex_9e.Thm_GlobalTheory_IdemSupport_exists_piece
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IdemSupport
variable {D : D7}
namespace GlobalTheory.IdemSupport
theorem _root_.solution (V : HSp D) {f : Formalism.L2.Theta.AE D} (hf : f * f = f) (hc : cA D f = f) (g : GA D V) :
    ∃ g₁ g₂, SuppF V f g₁ ∧ SuppF V (1 - f) g₂ ∧ g = g₁ * g₂ := by
  have h3 : (1 - f) * (1 - f) = 1 - f := by linear_combination hf
  obtain ⟨g₁, e₁⟩ := exists_piece V hf hc g
  obtain ⟨g₂, e₂⟩ := exists_piece V h3 (by rw [map_sub, map_one, hc]) g
  have s₁ := (suppF_iff V f g₁).2 (smul_mix hf e₁)
  have s₂ := (suppF_iff V (1 - f) g₂).2 (smul_mix h3 e₂)
  rw [sub_sub_cancel] at e₂
  have e4 := mix_split hf e₁ e₂
  have e5 := mt_mul V g₁ g₂
  exact ⟨g₁, g₂, s₁, s₂, mt_inj V (e5.trans e4).symm⟩
end GlobalTheory.IdemSupport
