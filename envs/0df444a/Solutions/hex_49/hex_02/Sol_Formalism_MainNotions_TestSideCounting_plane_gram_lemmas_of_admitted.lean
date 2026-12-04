-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.plane_gram_lemmas_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:42:47.879177+00:00
-- url     : https://prove2.me/submissions/8ed7adc4-b55f-49db-932b-a42f53571a7a

import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_48.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Closed
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_7c.hex_43.Thm_Formalism_MainNotions_G_Joints_derivation_of_lattice_index
import Theorems.hex_19.hex_a9.Thm_Formalism_MainNotions_G_Joints_digit_identity_of_decomposition
import Theorems.hex_5f.hex_95.Thm_Formalism_MainNotions_G_Joints_isotypic_coefficient_of_degree_bound
import Theorems.hex_93.hex_1d.Thm_Formalism_MainNotions_G_Joints_isotypic_multiplicity_of_reducibility_alt
import Theorems.hex_c8.hex_29.Thm_Formalism_MainNotions_G_Joints_projection_of_integral_corollary
import Theorems.hex_28.hex_0e.Thm_Formalism_MainNotions_G_Joints_span_column_clauses
import Theorems.hex_af.hex_72.Thm_Formalism_MainNotions_G_Joints_third_degree_bound_gives_span_clause
import Theorems.hex_18.hex_69.Thm_Formalism_MainNotions_G_Joints_twisted_valuation_second_sentence
import Theorems.hex_01.hex_04.Thm_Formalism_MainNotions_G_Joints_valuation_clauses_of_lattice_index


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hA : tableLineDegreeFive.admitted D CLa Ck Crk Cdeg) : PlaneGramData.admitted D := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _, h12, _, h14, h15, _, _, _, _, _, _, _, h23, h24, _⟩ := hA
  have hV : Formalism.MainNotions.CovariantDegrees.ValuationLemmaField D := h12
  have hL52 : Formalism.MainNotions.CovariantDegrees.UnitProductSecondLemma D := h23
  have hL61 : Formalism.MainNotions.CovariantDegrees.DerivativeLemma D := h24
  exact ⟨Joints.isotypic_multiplicity_of_reducibility_alt D hV (GLWeightTheory.weight_condition_from_integral_form D),
    ⟨Joints.valuation_clauses_of_lattice_index D hL61.1, Joints.twisted_valuation_second_sentence D⟩,
    ⟨Joints.isotypic_coefficient_of_degree_bound D h14, Joints.third_degree_bound_gives_span_clause D h15, Joints.span_column_clauses D⟩,
    Joints.projection_of_integral_corollary D h11 hV.2 (GLWeightTheory.weight_condition_from_integral_form D), Joints.digit_identity_of_decomposition D hL52.1,
    Joints.derivation_of_lattice_index D hL61.2.1⟩
end Formalism.MainNotions.TestSideCounting
