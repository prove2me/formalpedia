-- Prove2me | solution 1 for GlobalTheory.FamAlg.map_ker_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:08:24.013457+00:00
-- url     : https://prove2.me/submissions/facd65e0-733e-450b-a439-da483433c590

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
import Theorems.hex_b8.hex_97.Thm_GlobalTheory_FamAlg_ev_apply
import Theorems.hex_24.hex_d0.Thm_GlobalTheory_FamAlg_ker_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont
namespace GlobalTheory.FamAlg
theorem _root_.solution {σ R Hh : Type} (K : Type) [CommRing R] [CommRing K] [Algebra R K] [Finite Hh]
    (d : ℕ) (p : Hh → σ → R) (θ : K ⊗[R] homogeneousSubmodule σ R d ≃ₗ[K] homogeneousSubmodule σ K d)
    (hθ : ∀ F, (θ (1 ⊗ₜ F)).1 = map (algebraMap R K) F.1) :
    (LinearMap.ker ((ev d p).baseChange K)).map θ.toLinearMap =
      part (vanIdeal d fun h i => algebraMap R K (p h i)) d := by
  classical
  letI := Fintype.ofFinite Hh
  have key : ∀ z, ev d (fun h i => algebraMap R K (p h i)) (θ z) =
      TensorProduct.piScalarRight R K K Hh ((ev d p).baseChange K z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a F =>
      have : a ⊗ₜ[R] F = a • (1 : K) ⊗ₜ[R] F := by simp [TensorProduct.smul_tmul']
      rw [this, map_smul, map_smul, map_smul, map_smul]
      congr 1
      ext h
      rw [ev_apply, hθ, eval_map]
      have h2 := eval₂_comp_left (algebraMap R K) (RingHom.id R) (p h) F.1
      rw [LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
      beta_reduce
      rw [ev_apply, Algebra.smul_def, mul_one]
      exact h2.symm
  rw [← ker_ev, Submodule.map_equiv_eq_comap_symm]
  ext F
  simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_coe]
  rw [← (TensorProduct.piScalarRight R K K Hh).map_eq_zero_iff, ← key, LinearEquiv.apply_symm_apply]
end GlobalTheory.FamAlg
