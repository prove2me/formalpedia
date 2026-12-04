-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IwArch.isUnit_of_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:34:14.515538+00:00
-- url     : https://prove2.me/submissions/d33df604-b103-4404-b3b7-16199c9ec39d

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open Matrix Formalism.UG GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IwArch
open scoped ComplexOrder
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Core.Rk.IwArch
theorem _root_.solution (x y x' y' : Matrix n n ℂ) (h1 : xᴴ * x = yᴴ * y) (h2 : x'ᴴ * x - y'ᴴ * y = 1 + 1) :
    IsUnit x := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have hd : x *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hy : y *ᵥ (v - w) = 0 := by
    have : (v - w) ∈ LinearMap.ker (yᴴ * y).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← h1, ← mulVec_mulVec, hd, mulVec_zero]
    rw [ker_mulVecLin_conjTranspose_mul_self, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this
  have h3 : (1 + 1 : Matrix n n ℂ) *ᵥ (v - w) = 0 := by
    rw [← h2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hd, hy, mulVec_zero, mulVec_zero, sub_zero]
  rw [add_mulVec, one_mulVec] at h3
  have h4 : v - w = 0 := funext fun i => add_self_eq_zero.1 (congrFun h3 i)
  exact sub_eq_zero.1 h4
end GlobalTheory.Core.Rk.IwArch
