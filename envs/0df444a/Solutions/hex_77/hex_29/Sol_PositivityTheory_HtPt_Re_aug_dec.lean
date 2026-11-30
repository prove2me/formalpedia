-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.aug_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:44:21.283059+00:00
-- url     : https://prove2.me/submissions/e9ab2737-59bc-4950-91f7-be4bb8462d49

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Theorems.hex_16.hex_5d.Thm_PositivityTheory_HtPt_Re_sub_const_aug
import Theorems.hex_0b.hex_ed.Thm_ReciprocityTheory_PGsh_Up_mem_aug


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace PositivityTheory.HtPt.Re
theorem _root_.solution {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) (a b : N →+ N)
    (ha : ∀ g ∈ AA.carrier, (fun x => g (a x)) ∈ AA.carrier)
    (hb : ∀ g ∈ AA.carrier, (fun x => g (b x)) ∈ AA.carrier) {g : N → C}
    (hg : g ∈ augIdeal AA.carrier) :
    (fun x => g (a x + b x) - g (a x) - g (b x)) ∈ sqIdeal (augIdeal AA.carrier) := by
  let T : (N × N → C) →ₗ[R] (N → C) :=
    LinearMap.funLeft R C (fun x : N => (a x, b x)) - LinearMap.funLeft R C (fun x : N => (a x, 0))
      - LinearMap.funLeft R C (fun x : N => (0, b x)) + LinearMap.funLeft R C (fun _ : N => (0, 0))
  have hT : ∀ F x, T F x = F (a x, b x) - F (a x, 0) - F (0, b x) + F (0, 0) := fun _ _ => rfl
  have h : (tensorSpan R AA.carrier).map T ≤ sqIdeal (augIdeal AA.carrier) := by
    rw [tensorSpan, Submodule.map_span_le]
    rintro F ⟨u, hu, w, hw, rfl⟩
    refine Submodule.subset_span ⟨_, sub_const_aug AA (ha u hu), _, sub_const_aug AA (hb w hw), ?_⟩
    funext x
    rw [hT]
    simp only [Pi.mul_apply, map_zero]
    ring
  rw [mem_aug] at hg
  convert h (Submodule.mem_map_of_mem (AA.comul g hg.1)) using 1
  funext x
  rw [hT]
  simp [addPull, hg.2]
end PositivityTheory.HtPt.Re
