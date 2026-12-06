-- Prove2me | solution 2 for GlobalTheory.LocOver.SameDC.N_map_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:27:45.025064+00:00
-- url     : https://prove2.me/submissions/2a1eb145-a20f-4379-b66a-8f3fa1833b7d

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFrames
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatum
import Theorems.hex_5b.hex_d8.Thm_GlobalTheory_LocOver_SameDC_X_comp
import Theorems.hex_17.hex_7c.Thm_GlobalTheory_LocOver_SameDC_good_map_le
import Theorems.hex_49.hex_2a.Thm_GlobalTheory_LocOver_SameDC_good_of_NU
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_HL_CoordInnerSnd_X_le_perp
import Theorems.hex_4e.hex_68.Thm_GlobalTheory_HL_CoordTerm_X_le_perp
import Theorems.hex_89.hex_cc.Thm_GlobalTheory_HL_FrameOnto_unipotent_onto
import Theorems.hex_36.hex_6d.Thm_GlobalTheory_LocOver_UnipOnto_X_le_perp
import Theorems.hex_b5.hex_92.Thm_GlobalTheory_LocOver_UnipOnto_unipotent_onto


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
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.SameDC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
namespace GlobalTheory.LocOver.SameDC
theorem _root_.solution (hM : M.OK) {r : ℕ} (Fr : FrameD H r) (hT : Fr.T ≠ 0) {u : V ≃ₗ[E] V}
    (hu : u ∈ Fr.N) : H.X (fun b => u (Fr.f b)) = H.X Fr.f := by
  have hN := (UnipOnto.unipotent_onto M hM H r Fr hT).1
  have hX := UnipOnto.X_le_perp Fr
  have g1 := good_of_NU H ((hN u).1 hu)
  have g2 := good_of_NU H ((hN u⁻¹).1 (Fr.N.inv_mem hu))
  rw [X_comp]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact good_map_le H hX g1 x hx
  · intro x hx
    exact ⟨u.symm x, good_map_le H hX g2 x hx, u.apply_symm_apply x⟩
end GlobalTheory.LocOver.SameDC
