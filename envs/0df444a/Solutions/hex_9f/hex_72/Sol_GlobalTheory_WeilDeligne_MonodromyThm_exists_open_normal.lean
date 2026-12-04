-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.MonodromyThm.exists_open_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:35.031404+00:00
-- url     : https://prove2.me/submissions/290dc7d7-0f0e-41c8-b8d6-c5848aedf977

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open GlobalTheory.WeilDeligne.MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.WeilDeligne.MonodromyThm
theorem _root_.solution {V : Set (G E Ω)} (hV : V ∈ nhds 1) :
    ∃ U : Subgroup (G E Ω), U.Normal ∧ IsOpen (U : Set (G E Ω)) ∧ (U : Set (G E Ω)) ⊆ V := by
  have : IsGalois E Ω := IsAlgClosure.isGalois E Ω
  obtain ⟨W, hW, ho, h1⟩ := mem_nhds_iff.mp hV
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨U.toSubgroup, inferInstance, U.isOpen, hU.trans hW⟩
end GlobalTheory.WeilDeligne.MonodromyThm
