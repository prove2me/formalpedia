-- Prove2me | solution 1 for Formalism.MainNotions.N.isJumpV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:15:52.413757+00:00
-- url     : https://prove2.me/submissions/14073a1a-7c7e-4fef-928d-8559c0a080aa

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_8b.hex_c8.Thm_Formalism_MainNotions_N_FildR_anti
import Theorems.hex_c7.hex_81.Thm_Formalism_MainNotions_N_finite_FildR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  (ρ : Representation LL G V)
variable [FiniteDimensional LL V]
namespace Formalism.MainNotions.N
theorem _root_.solution (h : IsDR PD ρ) (τ : K →ₐ[Qp] LL) (a : ℤ) :
    IsJumpV PD ρ τ a ↔ 0 < multV PD ρ τ a := by
  haveI := finite_FildR PD ρ h τ a
  have hle : finrank LL ↥(FildR PD ρ τ (a + 1)) ≤ finrank LL ↥(FildR PD ρ τ a) := by
    first
      | exact Submodule.finrank_le_finrank_of_le (FildR_anti PD ρ τ a)
      | (rw [← (Submodule.comapSubtypeEquivOfLe (FildR_anti PD ρ τ a)).finrank_eq]; exact Submodule.finrank_le _)
  unfold IsJumpV multV
  constructor
  · intro hne
    by_contra hpos
    apply hne
    apply Submodule.eq_of_le_of_finrank_eq (FildR_anti PD ρ τ a)
    omega
  · intro hpos heq
    rw [heq] at hpos
    omega
end Formalism.MainNotions.N
