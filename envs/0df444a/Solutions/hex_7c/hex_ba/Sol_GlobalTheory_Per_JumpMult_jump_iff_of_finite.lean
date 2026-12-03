-- Prove2me | solution 1 for GlobalTheory.Per.JumpMult.jump_iff_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:31:42.294356+00:00
-- url     : https://prove2.me/submissions/fc65381d-281c-442d-b13e-98aa64ea16be

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_d1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpIffMultNeZero
import Theorems.hex_1a.hex_8f.Thm_GlobalTheory_Per_JumpMult_fildR_succ_le
import Theorems.hex_a9.hex_d0.Thm_GlobalTheory_Per_JumpMult_fildR_le_ddR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.JumpMult
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
namespace GlobalTheory.Per.JumpMult
theorem _root_.solution [FiniteDimensional LL ↥(DdR PD ρ)] (τ : K →ₐ[Qp] LL) (a : ℤ) :
    FiniteDimensional LL ↥(FildR PD ρ τ a) ∧ 0 ≤ multV PD ρ τ a ∧
      (IsJumpV PD ρ τ a ↔ multV PD ρ τ a ≠ 0) := by
  haveI : FiniteDimensional LL ↥(FildR PD ρ τ a) :=
    Submodule.finiteDimensional_of_le (fildR_le_ddR PD ρ τ a)
  have hle := fildR_succ_le PD ρ τ a
  refine ⟨this, ?_, ?_, ?_⟩
  · have := Submodule.finrank_mono hle
    unfold multV
    omega
  · intro hj h0
    apply hj
    apply Submodule.eq_of_le_of_finrank_eq hle
    unfold multV at h0
    omega
  · intro h h'
    exact h (by rw [multV, h', sub_self])
end GlobalTheory.Per.JumpMult
