-- Prove2me | solution 1 for GlobalTheory.GeoTie.ReadExist.exists_algCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:50.113474+00:00
-- url     : https://prove2.me/submissions/96cdebd4-afbc-403f-a588-6807cd29e130

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_23.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUTestNontrivial
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_ac.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndIntegral
import Definitions.hex_a2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrReadingInCpOfFiniteResidue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoTie GlobalTheory.GeoTie.ReadExist
namespace GlobalTheory.GeoTie.ReadExist
theorem _root_.solution {p : ℕ} [Fact p.Prime] {z : ℂ_[p]} (hz : IsAlgebraic ℚ_[p] z) :
    ∃ y : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] y = z := by
  have h1 : IsIntegral (PadicAlgCl p) z := (hz.tower_top (PadicAlgCl p)).isIntegral
  have h2 : (minpoly (PadicAlgCl p) z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h1)
  exact minpoly.mem_range_of_degree_eq_one _ _ h2
end GlobalTheory.GeoTie.ReadExist
