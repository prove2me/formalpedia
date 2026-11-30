-- Prove2me | solution 1 for GlobalTheory.Ker.Base.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:18:26.429062+00:00
-- url     : https://prove2.me/submissions/cdc62bc4-a81a-4d3f-9059-a4b7c1ac9e6c

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsClassicalLevelDataCoverSelfDual
import Definitions.hex_38.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsHomDivMulRefine
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Theorems.hex_67.hex_de.Thm_GlobalTheory_Ker_Base_cc_sqrt
import Theorems.hex_c9.hex_c7.Thm_GlobalTheory_Ker_Base_exists_ideal
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_3e.hex_bc.Thm_GlobalTheory_LevelTied_exists_frame
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_67.hex_c4.Thm_GlobalTheory_quadratic_refinement
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Real Classical ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Base
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.SW.Lev
variable {D : D7}
namespace GlobalTheory.Ker.Base
theorem _root_.solution {r : ℕ} (X : Data D.host.E r) : ∃ Lv : GlobalTheory.SW.Level X, IdemTwo Lv.w := by
  obtain ⟨𝔪, h1, h2, h3, h4⟩ := exists_ideal D
  obtain ⟨β, hβ, hβ'⟩ := GlobalTheory.LevelTied.exists_frame X 𝔪 h2
  have hd : D.host.d % 16 = 7 := D.host.hyp.2.2.2.1
  obtain ⟨w1, w2, w3, -, k, hk⟩ := GlobalTheory.quadratic_refinement.2 (D.host.d : ℤ) D.host.sqrtMinusD (by omega)
    (by rw [Int.cast_natCast]; exact D.host.sqrtMinusD_sq) (cc_sqrt D)
  refine ⟨⟨𝔪, h1, h2, h3, h4, β, hβ, hβ', ⊤, 1, (1 + D.host.sqrtMinusD) / 2, w1, w2⟩, k,
    isIntegral_intCast k, ?_⟩
  refine w3.trans ?_
  rw [hk]
  push_cast
  ring
end GlobalTheory.Ker.Base
