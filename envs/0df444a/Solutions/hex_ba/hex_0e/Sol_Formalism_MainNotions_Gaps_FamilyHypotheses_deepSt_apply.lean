-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.FamilyHypotheses.deepSt_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:30:19.447997+00:00
-- url     : https://prove2.me/submissions/916109f9-bcf6-4c39-b735-1759fe6c13a7

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
variable (F : ShimFam D G Lev) (I : Type) (dat : I → Dat D Lev) (hI : ∀ i, (dat i).Indef) (iW : ℕ → I)
  (hiW : ∀ j, 1 ≤ j → j < D.R.m → dat (iW j) = datW D F.κg j)
namespace Formalism.MainNotions.Gaps.FamilyHypotheses
theorem _root_.solution {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR CT CG AG : ℝ} {Pd : (j : ℕ) → WeightFamilies.Wt D j → ℝ}
    (h : DeepSt F I dat hI iW hiW large₂ H C2 A2 CR CT CG AG Pd)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal (toWeightFamilies F)) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ)
    (nus : HeightOneSpectrum (𝓞 (toWeightFamilies F).KO) → ℝ)
    (hH : Hyp large₂ (toWeightAlgebra F I dat hI iW hiW j h1 h2) H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.DeepIn (toWeightAlgebra F I dat hI iW hiW j h1 h2) ka large₂ CG AG (Pd j ka) :=
  h j h1 h2 S ka wL wF T nP nW h0 nus hH
end Formalism.MainNotions.Gaps.FamilyHypotheses
