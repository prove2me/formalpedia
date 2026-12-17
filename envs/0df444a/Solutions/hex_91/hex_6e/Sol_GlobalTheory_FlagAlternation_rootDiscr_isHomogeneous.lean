-- Prove2me | solution 1 for GlobalTheory.FlagAlternation.rootDiscr_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:12:17.647583+00:00
-- url     : https://prove2.me/submissions/8b3ab7c4-c28c-4104-b59c-7150a19b8120

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_8a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmEqChernRootsMulRootDiscr
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_6b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernRootEvalEqFlagDegree
import Theorems.hex_f4.hex_06.Thm_GlobalTheory_FlagAlternation_antisymm_isHomogeneous
import Theorems.hex_8a.hex_d9.Thm_GlobalTheory_FlagAlternation_fibrePoint_isHomogeneous
import Theorems.hex_ab.hex_e2.Thm_GlobalTheory_FlagAlternation_degree_topExp
import Theorems.hex_cf.hex_f0.Thm_GlobalTheory_GoodMetric_FibreAntisymm_antisymm_fibrePoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAlternation
open GlobalTheory.GoodMetric
namespace GlobalTheory.FlagAlternation
theorem _root_.solution (ι : Type) [Fintype ι] (N : ℕ) :
    (rootDiscr (fun _ : ι => N)).IsHomogeneous (topExp ι N).degree := by
  rw [← FibreAntisymm.antisymm_fibrePoint, degree_topExp]
  exact antisymm_isHomogeneous _ _ _ (fibrePoint_isHomogeneous _)
end GlobalTheory.FlagAlternation
