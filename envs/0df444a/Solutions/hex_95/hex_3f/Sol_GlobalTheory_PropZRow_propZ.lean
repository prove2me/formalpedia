-- Prove2me | solution 1 for GlobalTheory.PropZRow.propZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:54:49.849876+00:00
-- url     : https://prove2.me/submissions/e5e2d95c-f27b-4fc8-ae81-345615511c44

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEqStatement
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecUnitGenericFibreStatement
import Definitions.hex_06.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSchemeSpecialFibreNonemptyStatement
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibreStatement
import Definitions.hex_78.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfRegularAtCodimOneStatement
import Definitions.hex_a5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalFieldStatement
import Definitions.hex_51.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSectionExtendsOverFibreStatement
import Definitions.hex_0b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropZStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_d9.hex_dc.Thm_GlobalTheory_T_exists_power_section_special_fibre
import Theorems.hex_69.hex_d6.Thm_GlobalTheory_T_exists_ratSec_unit_generic_fibre
import Theorems.hex_db.hex_18.Thm_GlobalTheory_T_flat_scheme_special_fibre_nonempty
import Theorems.hex_f4.hex_37.Thm_GlobalTheory_T_reduced_special_fibre_global_field
import Theorems.hex_be.hex_28.Thm_GlobalTheory_T_regular_of_regular_at_codim_one
import Theorems.hex_38.hex_03.Thm_GlobalTheory_T_regular_section_extends_over_fibre
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_T_valuation_constant_of_power_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.PropZRow
namespace GlobalTheory.PropZRow
theorem _root_.solution : PropZ := by
  intro O _ _ _ ϖ hϖ Z f D hD sig hs
  obtain ⟨hI, hN, hP, hF, hC, hL, ht⟩ := hD
  haveI := hI
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace Z := (quasiCompact_iff_compactSpace f).mp inferInstance
  have hD : Hyp f D := ⟨hI, hN, hP, hF, hC, hL, ht⟩
  obtain ⟨τ, hτ, hU, hPow⟩ := GlobalTheory.T.exists_ratSec_unit_generic_fibre O ϖ hϖ Z f D hF hL sig hs
  obtain ⟨hg, hz⟩ := GlobalTheory.T.flat_scheme_special_fibre_nonempty O ϖ hϖ Z f hF (hC.toNonempty)
  obtain ⟨M, n, x₀, hM, hx₀, hreg, hunit⟩ := GlobalTheory.T.exists_power_section_special_fibre Z hN _ hg hz D τ hL hτ hU
  obtain ⟨gen, hgen, heq⟩ := GlobalTheory.T.regular_section_extends_over_fibre O ϖ hϖ Z f D hD hg (GlobalTheory.T.reduced_special_fibre_global_field O Z f hP hC) (GlobalTheory.T.regular_of_regular_at_codim_one Z hN) τ hτ hU M n x₀ hM hx₀ hreg hunit
  exact ⟨M, n, hM, ⟨gen, hgen, hPow M n gen heq⟩, GlobalTheory.T.valuation_constant_of_power_eq O ϖ hϖ Z f D hL sig hs M n gen hM hgen (hPow M n gen heq)⟩
end GlobalTheory.PropZRow
