-- Prove2me | solution 1 for GlobalTheory.HeckeStdFacts.heckeD_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:36:06.891386+00:00
-- url     : https://prove2.me/submissions/7f90ad65-2874-4dda-9afd-e1c6e72a57e9

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelic
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmFieldAdeleSplitPlaceSupportIntegral
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceDoubleCosetOperatorsCommuteSpherical
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Theorems.hex_39.hex_c5.Thm_GlobalTheory_HeckeStdFacts_heckeD_eq_sum
import Theorems.hex_97.hex_3d.Thm_GlobalTheory_HeckeStdFacts_tSet_triv
import Theorems.hex_d9.hex_47.Thm_GlobalTheory_HeckeStdFacts_hyp_at
import Theorems.hex_59.hex_73.Thm_GlobalTheory_HeckeStdFacts_fixed_of_type
import Theorems.hex_35.hex_21.Thm_GlobalTheory_HeckeStdFacts_reps_level
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeStdFacts
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.HeckeStdFacts
theorem _root_.solution {ρ : Representation ℂ (GQ L n) W} {J : Subgroup (GAf L n)} {χ : J →* ℂˣ}
    {B : Set (HeightOneSpectrum (𝓞 L⁺))} (hB : NG.HypOutside J χ B) {s : SplitPlace L} (hv : s.v ∉ B)
    {ϖ : s.v.adicCompletion L⁺} {k : ℕ} {R : Finset (GAf L n)} (h1 : ∀ γ ∈ R, γ ∈ tSet L n s ϖ k)
    (h2 : ∀ x ∈ tSet L n s ϖ k, ∃! γ, γ ∈ R ∧ γ⁻¹ * x ∈ Umax L n) {f : GAf L n → W} (hf : f ∈ NG.TypeSp ρ J χ) :
    NG.heckeD J (tSet L n s ϖ k) f = ∑ γ ∈ R, NG.rt L n γ f :=
  heckeD_eq_sum (fun _ => tSet_triv) h1
    (reps_level (fun _ => tSet_triv) (fun κ hκ => (hyp_at hB hv κ hκ).1) h1 h2) (fixed_of_type hB hv hf)
end GlobalTheory.HeckeStdFacts
