-- Prove2me | solution 1 for GlobalTheory.HomLatIndex.homLat_eq_movLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:28.376209+00:00
-- url     : https://prove2.me/submissions/bc89cccf-cf8e-4f8f-b770-38a6b7fc000e

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexMatrixHomLatticeRatioEqResiduePow
import Theorems.hex_f8.hex_82.Thm_GlobalTheory_HomLatIndex_mem_movLat_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_81.Thm_Formalism_MainNotions_Pf14_mem_colSpan
import Theorems.hex_2d.hex_15.Thm_GlobalTheory_VolAt_mem_homLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomLatIndex
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
variable {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
  [IsFractionRing W Qq]
namespace GlobalTheory.HomLatIndex
theorem _root_.solution {k k' : ℕ} (a : Matrix (Fin k) (Fin k) Qq) (b : Matrix (Fin k') (Fin k') Qq)
    (ha : IsUnit a.det) (hb : IsUnit b.det) :
    (homLat W (colSpan W a) (colSpan W b)).toAddSubgroup =
      UnitaryThetaMoves.movLat W Qq (Matrix.nonsingInvUnit a ha) (Matrix.nonsingInvUnit b hb) := by
  ext x
  rw [Submodule.mem_toAddSubgroup, mem_homLat, mem_movLat_iff]
  change (∀ z ∈ colSpan W a, x *ᵥ z ∈ colSpan W b) ↔ ∀ i j, (b⁻¹ * x * a) i j ∈ (algebraMap W Qq).range
  constructor
  · intro hx i c
    obtain ⟨y, hy⟩ := (Formalism.MainNotions.Pf14.mem_colSpan b _).1 (hx _ (Submodule.subset_span ⟨c, rfl⟩))
    refine ⟨y i, ?_⟩
    have h1 : (b⁻¹ * x * a) *ᵥ Pi.single c 1 = b⁻¹ *ᵥ (x *ᵥ fun i => a i c) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      rfl
    rw [hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hb, Matrix.one_mulVec, Matrix.mulVec_single_one] at h1
    exact (congrFun h1 i).symm
  · intro h z hz
    obtain ⟨v, rfl⟩ := (Formalism.MainNotions.Pf14.mem_colSpan a z).1 hz
    choose X₀ hX₀ using h
    refine (Formalism.MainNotions.Pf14.mem_colSpan b _).2 ⟨(Matrix.of X₀) *ᵥ v, ?_⟩
    have hM : (Matrix.of X₀).map (algebraMap W Qq) = b⁻¹ * x * a := by
      ext i j
      exact hX₀ i j
    have e : (fun c => algebraMap W Qq (((Matrix.of X₀) *ᵥ v) c)) =
        (b⁻¹ * x * a) *ᵥ (fun c => algebraMap W Qq (v c)) := by
      funext c
      rw [RingHom.map_mulVec, hM]
      rfl
    rw [e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hb, Matrix.one_mul]
end GlobalTheory.HomLatIndex
