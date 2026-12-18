-- Prove2me | solution 1 for GlobalTheory.T.vertical_number_sum_over_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:07:55.019721+00:00
-- url     : https://prove2.me/submissions/c0bf5aa8-291e-47eb-858c-ec62173d73da

import Mathlib
import Definitions.hex_08.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalNumberSumOverPlaces
import Mathlib
import Definitions.hex_e7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfLnSymUpdateSubLe
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArith
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
import Definitions.hex_18.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalNumberSumOverPlacesStatement
import Theorems.hex_44.hex_31.Thm_GlobalTheory_PairTerm_finsum_vertNum_eq_sum_places
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.LocM
open GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open GlobalTheory.PairTerm
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (Y : Var D.what₂.LL) (V : Cover Y) (n : ℕ) (N : Fin n → HermLB V.p)
    (g : V.X → ℝ), (Function.support g).Finite →
    ∑ᶠ y, g y * vertNum p V n N y = (letI := Formalism.L2.Geo.finPl D p;
      ∑ la : Formalism.L2.Geo.PlL D p, ∑ᶠ y, if LiesOverPl V la.1 y then g y * vertNum p V n N y else 0) := by
  first | exact @GlobalTheory.PairTerm.finsum_vertNum_eq_sum_places | exact GlobalTheory.PairTerm.finsum_vertNum_eq_sum_places | (intros; apply GlobalTheory.PairTerm.finsum_vertNum_eq_sum_places <;> assumption)
end _root_.GlobalTheory.T
