-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.DSplit.sesq_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:34:27.100483+00:00
-- url     : https://prove2.me/submissions/04555f54-d4dd-4538-8da2-03f1d356fcf8

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_c4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsIntegralPosDefPerturbationStatement
import Definitions.hex_cf.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormStableStatement
import Definitions.hex_84.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NegDefBlockOfPosDefStatement
import Definitions.hex_52.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsOrthogonalLocalBasisStatement
import Definitions.hex_d0.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDeterminantBoundStatement
import Definitions.hex_50.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramSignatureOrthogonalSplitStatement
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_de.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PeriodGramHermitianSignatureStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_8e.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PurePeriodLocalBasisExists
import Theorems.hex_06.hex_e5.Thm_GlobalTheory_T_sesq_sesquilinear_skew_hermitian
import Theorems.hex_1e.hex_bc.Thm_PositivityTheory_Xgf_sesq_sesquilinear_skew_hermitian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.DSplit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Fl.DSplit
theorem _root_.solution (D : Datum H) {J : Type} (s : Finset J) (f : J → D.La) (y : D.La) :
    sesq D y (∑ m ∈ s, f m) = ∑ m ∈ s, sesq D y (f m) := by
  let φ : D.La →+ E := AddMonoidHom.mk' (fun x => sesq D y x) (fun a b => (GlobalTheory.T.sesq_sesquilinear_skew_hermitian E H D).2.2.1 y a b)
  exact map_sum φ f s
end GlobalTheory.CompanionTheory.Ar.Fl.DSplit
