-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.rhoH_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:07:25.496167+00:00
-- url     : https://prove2.me/submissions/5d0b066e-5551-4cb1-8d6a-0215f6510fde

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_7e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_BetaInt
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_CoeffSyGauge
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Theorems.hex_ff.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Conj_rhoH_apply
import Theorems.hex_6b.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Conj_bil_ad_gauge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
open ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
namespace GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution (B : FB R d O) (h : PS k 2 d) (hc : B.IsCanonGauge k h) (a : O)
    (y : (Fin d → R) × (Fin d → R)) : toHk k h (rhoH B a y) = OactH k B a (toHk k h y) := by
  have hA : ∀ b : O, (rho B b).map (algebraMap R k) = dAct k B b := fun b => by
    ext i j
    simp only [Matrix.map_apply, rho, lin, dAct, FB.actK, coeff_map]
  have hM : (bil (B.ad a) 1 1).transpose.map (algebraMap R k) =
      (dAct k B (star a)).transpose * sg1 k h - sg1 k h * dAct k B a := by
    ext i j
    exact bil_ad_gauge k B h hc a i j
  have hv : ∀ (M : Matrix (Fin d) (Fin d) R) (v : Fin d → R),
      (fun i => algebraMap R k (M.mulVec v i)) =
        (M.map (algebraMap R k)).mulVec fun j => algebraMap R k (v j) := fun M v =>
    funext fun i => RingHom.map_mulVec _ _ _ _
  have h1 := hv (rho B a) y.1
  have h2 := hv (rho B (star a)).transpose y.2
  have h3 := hv (bil (B.ad a) 1 1).transpose y.1
  rw [hA] at h1
  rw [Matrix.transpose_map, hA] at h2
  rw [hM] at h3
  rw [rhoH_apply, toHk, toHk, OactH]
  refine Prod.ext h1 ?_
  funext i
  have e : (fun i => algebraMap R k (y.2 i) - (sg1 k h).mulVec (fun j => algebraMap R k (y.1 j)) i) =
      (fun i => algebraMap R k (y.2 i)) - (sg1 k h).mulVec (fun j => algebraMap R k (y.1 j)) := rfl
  simp only [h1, e, Pi.sub_apply, map_sub, congrFun h2 i, congrFun h3 i, Matrix.mulVec_sub, Matrix.sub_mulVec,
    Matrix.mulVec_mulVec]
  ring
end GlobalTheory.CompanionTheory.Ar.Conj
