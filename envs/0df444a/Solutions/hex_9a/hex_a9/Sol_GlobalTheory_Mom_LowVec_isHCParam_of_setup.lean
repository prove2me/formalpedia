-- Prove2me | solution 1 for GlobalTheory.Mom.LowVec.isHCParam_of_setup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:54:12.453132+00:00
-- url     : https://prove2.me/submissions/6f574347-748a-4bdb-8975-f4ecb0e1e312

import Mathlib
import Definitions.hex_e6.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsPeriodMapDet
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_50.hex_c2.Thm_GlobalTheory_Mom_InPP_gap
import Theorems.hex_67.hex_d0.Thm_GlobalTheory_Mom_IsRange_le_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom GlobalTheory.Mom.LowVec
variable {k r : ℕ}
namespace GlobalTheory.Mom.LowVec
theorem _root_.solution {c Ch bv h q : ℝ} {P : Mat k r} {lam μ : Fin (2 * r + k + 1) → ℝ}
    {R : (Fin (2 * r + k + 1) → ℝ) → HRep k r} (hS : Setup k r c Ch P lam bv h q R) (hμ : InPP lam q μ) :
    IsHCParam μ := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · linarith [hμ.gap hab.ne, hS.2.2.1.le_gap hS.2.1 hab, hS.2.1.1.1 hab]
  · obtain ⟨m, hm⟩ := hμ.1 a
    obtain ⟨m', hm'⟩ := hS.2.1.1.2 a
    exact ⟨m + m', by rw [Int.cast_add]; linarith⟩
end GlobalTheory.Mom.LowVec
