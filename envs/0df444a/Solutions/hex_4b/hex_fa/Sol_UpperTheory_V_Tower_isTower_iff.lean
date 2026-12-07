-- Prove2me | solution 1 for UpperTheory.V.Tower.isTower_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:51.196698+00:00
-- url     : https://prove2.me/submissions/096d3e9a-95ed-4a57-bbfb-78c48289a80a

import Mathlib
import Definitions.hex_4c.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_IdealNormClassCongr
import Definitions.hex_ab.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CokerDual
import Definitions.hex_ce.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_LayerUniq
import Definitions.hex_c8.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_LayerGen
import Definitions.hex_f5.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CycMemPrincIff
import Definitions.hex_83.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_Imports
import Definitions.hex_f6.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_ShaDGen
import Definitions.hex_5c.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenGal
import Definitions.hex_a8.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenIff
import Definitions.hex_55.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankBase
import Definitions.hex_38.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankXRk
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_6b.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_ExistsDescends
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_2a.hex_22.Thm_UpperTheory_V_Tower_genIff
import Theorems.hex_00.hex_2f.Thm_UpperTheory_V_Tower_muQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Tower
variable {l : ℕ} [Fact l.Prime] {L₀ : Type} [Field L₀] [NumberField L₀] {Ω : Type} [Field Ω] [Algebra L₀ Ω] [IsAlgClosure L₀ Ω]
variable (l L₀)
namespace UpperTheory.V.Tower
theorem _root_.solution (R : ℕ) : IsTower l L₀ R ↔ HasMuQ l L₀ ∧ 1 ≤ R ∧ rankN l L₀ l ≤ R :=
  ⟨fun h => ⟨h.mu, h.pos, (genIff L₀ _ l l ⊤ R isClosed_univ).1 h.gen⟩, fun h =>
    ⟨((muQ L₀ (AlgebraicClosure L₀) l).2.2.2.1 h.1).1, h.1, h.2.1, (genIff L₀ _ l l ⊤ R isClosed_univ).2 h.2.2⟩⟩
end UpperTheory.V.Tower
