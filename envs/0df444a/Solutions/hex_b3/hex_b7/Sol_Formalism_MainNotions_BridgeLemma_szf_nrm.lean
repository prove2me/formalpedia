-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_nrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:30:09.391081+00:00
-- url     : https://prove2.me/submissions/9bd9b61f-7c9c-4949-ad9a-7c158f0b2627

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_34.hex_41.Thm_Formalism_MainNotions_BridgeLemma_szf_gg_pos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (hdd : SzfNormDD D) (hgn : SzfNormG D) (e : ℕ) :
    nrmHalf D (ddE D ^ (-(e : ℤ)) * (FractionalIdeal.spanSingleton (𝓞 D.host.E)⁰ (gE D))⁻¹) =
      ((D.host.rdE ^ e * gg D) ^ D.R.f)⁻¹ := by
  have hrd := rdE_pos D
  have hg := szf_gg_pos D
  unfold nrmHalf
  rw [map_mul, map_zpow₀, map_inv₀]
  push_cast
  rw [hdd, hgn]
  have : ((D.host.rdE ^ D.R.f) ^ 2) ^ (-(e : ℤ)) * ((gg D ^ D.R.f) ^ 2)⁻¹ =
      (((D.host.rdE ^ e * gg D) ^ D.R.f)⁻¹) ^ 2 := by
    rw [zpow_neg, zpow_natCast, ← mul_inv, inv_pow]
    congr 1
    ring
  rw [this, Real.sqrt_sq (by positivity)]
end Formalism.MainNotions.BridgeLemma
