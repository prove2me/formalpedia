-- Prove2me | solution 1 for Formalism.L2.Th1.H.KR.isLat_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:02:24.116153+00:00
-- url     : https://prove2.me/submissions/a49eb8b1-2961-4fb7-ad14-e055a5fafa15

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_09.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyPhaseQuadratic
import Definitions.hex_ba.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GaussSumEighthPower
import Definitions.hex_66.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_UnitaryEighthOf
import Definitions.hex_04.hex_09.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexEqAbsDetReal
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.KR
namespace Formalism.L2.Th1.H.KR
theorem _root_.solution (L : PeriodPair) (m : Type) [Fintype m] : IsLat (stdLat L m) := by
  classical
  constructor
  · let f : stdLat L m → (∀ _ : m, L.lattice) := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
    have hf : Continuous f :=
      continuous_pi fun i => Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (congrFun hxy i)
    exact DiscreteTopology.of_continuous_injective hf hinj
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i, Pi.single i (x i) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h1 : x i ∈ Submodule.span ℝ (L.lattice : Set ℂ) := by
      rw [IsZLattice.span_top (K := ℝ) (L := L.lattice)]
      trivial
    have h2 : (Submodule.span ℝ (L.lattice : Set ℂ)).map (LinearMap.single ℝ (fun _ : m => ℂ) i)
        ≤ Submodule.span ℝ ((stdLat L m : AddSubgroup (m → ℂ)) : Set (m → ℂ)) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      apply Submodule.subset_span
      intro j _
      by_cases hj : j = i
      · subst hj
        simpa using hy
      · simp [hj]
    exact h2 ⟨x i, h1, rfl⟩
end Formalism.L2.Th1.H.KR
