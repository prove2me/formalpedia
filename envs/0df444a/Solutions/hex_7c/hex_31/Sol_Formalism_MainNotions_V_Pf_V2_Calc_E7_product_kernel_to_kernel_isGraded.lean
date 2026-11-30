-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.product_kernel_to_kernel_isGraded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:10:34.174388+00:00
-- url     : https://prove2.me/submissions/c6e92255-ef8e-4a12-8765-ba3ce88aa716

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E7
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R) (F : GMod B R k) (s s' : R) (d d' : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E7
theorem _root_.solution (hF : F.IsGr 𝒜) (hs' : s' ∈ 𝒜 d') :
    IsGrHom (F.ann (s * s') (d + d')) (F.ann s d) (phi2 F s s' d d') := by
  intro m x hx
  have hx' : x.1 ∈ F.gr (m - (d + d')) := hx
  show s' • x.1 ∈ F.gr (m - d)
  have h := hF.smul_mem hs' hx'
  rwa [show d' + (m - (d + d')) = m - d by abel] at h
end Formalism.MainNotions.V.Pf.V2.Calc.E7
