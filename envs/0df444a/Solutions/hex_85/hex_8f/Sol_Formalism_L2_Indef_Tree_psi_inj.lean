-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.psi_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:26:27.650557+00:00
-- url     : https://prove2.me/submissions/52ff60aa-7aa9-4437-a909-6eee885031b8

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs}
namespace Formalism.L2.Indef.Tree
theorem _root_.solution (S : IndefData Df) (O : FunData K Df) (Ψ : Matrix (Fin O.n) (Fin S.D) K)
    (hc0 : Ψ * S.ι Bs.μ0 * Df.Pq Bs.μ0 = O.vmu Bs.μ0) (hker : LeafKer O)
    (hι : Function.Bijective (S.ι Bs.μ0).mulVec) (hPq : Function.Surjective (Df.Pq Bs.μ0).mulVec) :
    Function.Injective Ψ.mulVec := by
  have hk : LinearMap.ker (O.vmu Bs.μ0).mulVecLin = Df.U Bs.μ0 := hker
  intro x y hxy
  obtain ⟨a, rfl⟩ := hι.2 x
  obtain ⟨a', rfl⟩ := hι.2 y
  obtain ⟨u, rfl⟩ := hPq a
  obtain ⟨u', rfl⟩ := hPq a'
  have h1 : u - u' ∈ LinearMap.ker (O.vmu Bs.μ0).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hc0, Matrix.mulVec_sub]
    simp only [← Matrix.mulVec_mulVec]
    rw [hxy, sub_self]
  rw [hk] at h1
  change u - u' ∈ LinearMap.ker (Df.Pq Bs.μ0).mulVecLin at h1
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] at h1
  rw [h1]
end Formalism.L2.Indef.Tree
