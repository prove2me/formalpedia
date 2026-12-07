-- Prove2me | solution 1 for GlobalTheory.UnitU.rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:51:42.081363+00:00
-- url     : https://prove2.me/submissions/1c0f3501-2c85-4f9e-b21d-8eece98e24b4

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.UnitU
variable {D : D7} {ρ : ℕ}
namespace GlobalTheory.UnitU
theorem _root_.solution (D : D7) (ρ : ℕ) : Countable (UXQ D ρ) ∧ DiscreteTopology (UXQ D ρ) := by
  obtain ⟨-, -, hsc, -, hd, -⟩ := lattice_Mx D ρ ρ
  let f : UXQ D ρ → ratMx D ρ ρ := fun u => ⟨u.1.1.1, u.2.1⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val h)))
  have hc : Continuous f :=
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  haveI : SecondCountableTopology (Mx D ρ ρ) := hsc
  haveI : DiscreteTopology (ratMx D ρ ρ) := hd
  haveI : Countable (ratMx D ρ ρ) := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact ⟨hf.countable, DiscreteTopology.of_continuous_injective hc hf⟩
end GlobalTheory.UnitU
