-- Prove2me | solution 1 for GlobalTheory.SuppOut.form_mem_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:56:55.481346+00:00
-- url     : https://prove2.me/submissions/4d732cd1-c88d-4b8f-8da2-a95ee518a6c6

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_07.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFormMemInverseDifferentStatement
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAIdeleUnitIntegralIdentity
import Theorems.hex_56.hex_da.Thm_GlobalTheory_SuppOut_form_split_y

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.SuppOut
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.SuppOut
theorem _root_.solution (σ : E →ₐ[F] E) (B : Base F E) {n n₁ : ℕ} {H : Plane E n n₁} {Y : Spc F E n} {Y₁ : Spc F E n₁}
    {i₀ i₁ : ℕ} (hH : Plane.IsAdapted σ B H Y Y₁ i₀ i₁) {z : Fin n → E} (hz : z ∈ Y.L) :
    form σ Y.J z H.y • H.x ∈ Y.L ∧ form σ Y.J z H.y ∈ H.𝔟 := by
  obtain ⟨s, t, u, hs, -, -, rfl⟩ := hH.split z hz
  rw [form_split_y σ B hH]
  exact ⟨hs, (hH.ideal s).2 hs⟩
end GlobalTheory.SuppOut
