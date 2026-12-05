-- Prove2me | solution 1 for GlobalTheory.LocOver.UnipLevi.eich_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:41.320059+00:00
-- url     : https://prove2.me/submissions/c26422c8-6d79-46ba-8c08-709d4858a907

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeFrameUnipotent
import Theorems.hex_2b.hex_93.Thm_GlobalTheory_LocOver_UnipLevi_gen_mem
import Theorems.hex_96.hex_2f.Thm_GlobalTheory_LocOver_UnipLevi_smulO
import Theorems.hex_95.hex_20.Thm_GlobalTheory_LocOver_UnipLevi_es_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.UnipLevi
open GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
  (Fr : FrameD H r) (L : Submodule M.L.O (H.Wb Fr.f))
variable {Fr L}
variable (Fr L)
variable {Fr L}
namespace GlobalTheory.LocOver.UnipLevi
theorem _root_.solution {x : V} (hxl : x ∈ Fr.LamStd L) (hxh : ∀ v ∈ Gen Fr L, H.h v x ∈ M.L.O) (k : Fin r) :
    ∀ y ∈ Gen Fr L, eichL H x (Fr.es k) 0 y ∈ Fr.LamStd L := by
  intro y hy
  show eichF H x (Fr.es k) 0 y ∈ _
  unfold eichF
  rw [map_zero, zero_mul, zero_smul, add_zero]
  exact sub_mem (add_mem (gen_mem hy) (smulO (hy.1 k) hxl)) (smulO (hxh y hy) (gen_mem (es_gen Fr L k)))
end GlobalTheory.LocOver.UnipLevi
