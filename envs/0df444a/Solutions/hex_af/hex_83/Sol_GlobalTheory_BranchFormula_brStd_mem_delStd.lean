-- Prove2me | solution 1 for GlobalTheory.BranchFormula.brStd_mem_delStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:36:32.140583+00:00
-- url     : https://prove2.me/submissions/0cc4ab0d-b989-4de8-9ada-1575471f180d

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_fa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedLeadingTermSplitZMinor
import Definitions.hex_79.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EquivariantMapEqSmul
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NonnegSubOfLt
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Theorems.hex_dc.hex_29.Thm_GlobalTheory_BranchFormula_map_mem_delSq
import Theorems.hex_94.hex_1c.Thm_GlobalTheory_BranchFormula_tensor
import Theorems.hex_10.hex_98.Thm_GlobalTheory_BranchFormula_brOne_mem_del
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_Proof_TensorMapDescent_ten_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
namespace GlobalTheory.BranchFormula
theorem _root_.solution (h1 : OnePlace) {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {N n : ℕ}
    (hN : N = n + 1) {lam : ι → DomWeight N} {sg : ι → DomWeight n} (hI : ∀ τ, Interlace hN (lam τ) (sg τ))
    (hS : ∀ τ, SameShift (lam τ) (sg τ)) (G : VV K lam) (hG : (G : Pol K ι N) ∈ delStd K lam) :
    ((brStd hN lam sg G : VV K sg) : Pol K ι n) ∈ delStd K sg := by
  change ((brStdP hN lam sg (G : Pol K ι N) : VV K sg) : Pol K ι n) ∈ delStd K sg
  generalize (G : Pol K ι N) = F at hG
  induction hG using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hf, rfl⟩ := hy
    choose f0 hf0 e using hf
    have hn : ∀ τ, f τ ∈ nablaSq K N (lam τ) := fun τ => by
      rw [nablaSq_eq_delSq, ← e τ]
      exact map_mem_delSq (algebraMap (𝓞 K) K) _ (hf0 τ)
    have h := tensor K ι N n hN lam sg hI hS f ⟨_, GlobalTheory.Proof.TensorMapDescent.ten_mem lam f hn⟩ hn rfl
    refine Submodule.subset_span ⟨_, fun τ => ?_, h⟩
    rw [← e τ]
    exact brOne_mem_del h1 hN (hI τ) (hS τ) (hf0 τ)
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ _ hy
end GlobalTheory.BranchFormula
