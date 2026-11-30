-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.nu_le_of_tieW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:11:50.338414+00:00
-- url     : https://prove2.me/submissions/fe942cad-a489-409b-b0fa-b4f7cb6a77e0

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Theorems.hex_5c.hex_d8.Thm_Formalism_MainNotions_Gaps_T0_phiC_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (large₂ : SizeData₂ D) (X : PJ D B P j) (H : KHyp) (S : Scal B) (ka wL : WeightFamilies.Wt D j)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (la : HeightOneSpectrum (𝓞 B.KO))
    (hH1 : H1 large₂ X H S wL nus) (L : LocDat X ka la) (hTie : L.InTieW S wL) (z : L.ι) :
    L.ν z ≤ nus la + max 0 (cc D large₂ H.Cc H.Ac H.CRc wL) * L.v z := by
  have h : L.ν z ≤ nus la + cc D large₂ H.Cc H.Ac H.CRc wL * X.phiC la (L.y z) :=
    EReal.coe_le_coe_iff.1 ((hTie z).1.trans (hH1.2.2.2 la (L.y z)))
  have hv : 0 ≤ X.phiC la (L.y z) := phiC_nonneg X la (L.y z)
  have hm : cc D large₂ H.Cc H.Ac H.CRc wL * X.phiC la (L.y z) ≤
      max 0 (cc D large₂ H.Cc H.Ac H.CRc wL) * X.phiC la (L.y z) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hv
  show L.ν z ≤ nus la + max 0 (cc D large₂ H.Cc H.Ac H.CRc wL) * X.phiC la (L.y z)
  linarith
end Formalism.MainNotions.Gaps.T0
