-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeftHtpy__apply_507358650c91
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:46:24.873197+00:00
-- url     : https://prove2.me/submissions/756d2f2e-a576-44a1-96c3-bf29daba7762

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_f5.hex_67.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeHomotopy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.LeibnizPairing
variable {K L K' L' N N' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  (μL : LeibnizPairing L N' L') (ρ : N ⟶ N') (μK : LeibnizPairing K N K')
  (η : ∀ {r s n : ℕ}, r + s = n → K.X r →ₗ[k] N.X s →ₗ[k] shiftNegOneX L' n)
namespace GroundTheory.ProfCoh.LeibnizPairing
theorem _root_.solution {r s n : ℕ} (h : r + s = n) (x : K.X r) (y : shiftNegOneX L r)
    (z : N.X s) :
    coconeLeftHtpyμ μL ρ μK η (f := f) (f' := f') h ((x, y) : K.X r × shiftNegOneX L r) z =
      ((μK.μ h x z, μL.shiftLeft r s n h y ((ρ.f s).hom z) + η h x z) :
        K'.X n × shiftNegOneX L' n) :=
  rfl
end GroundTheory.ProfCoh.LeibnizPairing
