-- Prove2me | solution 1 for GlobalTheory.T.normal_model_nonvanishing_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:33.261863+00:00
-- url     : https://prove2.me/submissions/35207d4a-6a0c-44db-bc8b-882cfb159a84

import Mathlib
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Definitions.hex_32.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalisedGraphClosure
import Definitions.hex_09.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeightsStatement
import Theorems.hex_b2.hex_fc.Thm_GlobalTheory_CorankOneNormal_exists_modification
import Theorems.hex_aa.hex_77.Thm_GlobalTheory_CorankOne_exists_modification


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (A ι : Type) [Finite A] [Finite ι]
    (w : A → ι → B.X.functionField), (∀ α, ∃ i, w α i ≠ 0) →
    ∃ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (hη : f.f (genericPoint B'.X) = genericPoint B.X),
      GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ ∀ (y : B'.X) (α : A), ∃ i, w α i ≠ 0 ∧ ∀ j, ∃ g,
        GlobalTheory.Cartier.RegAt y g ∧ g * GlobalTheory.TrueGeo.SmallSec.fnMap f.f (specializes_of_eq hη) (w α i) =
          GlobalTheory.TrueGeo.SmallSec.fnMap f.f (specializes_of_eq hη) (w α j) := by
  first | exact @GlobalTheory.CorankOneNormal.exists_modification | exact GlobalTheory.CorankOneNormal.exists_modification | (intros; apply GlobalTheory.CorankOneNormal.exists_modification <;> assumption)
end _root_.GlobalTheory.T
