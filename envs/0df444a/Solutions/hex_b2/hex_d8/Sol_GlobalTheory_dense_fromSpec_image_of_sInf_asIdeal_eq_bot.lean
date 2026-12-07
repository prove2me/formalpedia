-- Prove2me | solution 1 for GlobalTheory.dense_fromSpec_image_of_sInf_asIdeal_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:41:01.40125+00:00
-- url     : https://prove2.me/submissions/284b0ef5-9487-4564-a6da-4c88333a20fe

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_38.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseFromSpecImageOfSInfAsIdealEqBot
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (X : Scheme.{0}) [IsIntegral X] (V : X.Opens) (hV : IsAffineOpen V), (V : Set X).Nonempty →
    ∀ (M : Set (PrimeSpectrum Γ(X, V))), sInf (PrimeSpectrum.asIdeal '' M) = ⊥ → Dense (hV.fromSpec '' M) := by
  intro X _ V hV hne M hM
  have hMd : Dense M := by
    rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    have : PrimeSpectrum.vanishingIdeal M = ⊥ := by
      rw [← hM]
      apply le_antisymm
      · intro f hf
        rw [Submodule.mem_sInf]
        rintro _ ⟨p, hp, rfl⟩
        exact (PrimeSpectrum.mem_vanishingIdeal M f).1 hf p hp
      · intro f hf
        rw [PrimeSpectrum.mem_vanishingIdeal]
        intro p hp
        rw [Submodule.mem_sInf] at hf
        exact hf _ ⟨p, hp, rfl⟩
    rw [this, PrimeSpectrum.zeroLocus_bot]
  have hr : DenseRange hV.fromSpec := by
    have h1 : Set.range hV.fromSpec = (V : Set X) := hV.range_fromSpec
    unfold DenseRange
    rw [h1]
    exact V.2.dense hne
  exact hr.dense_image hV.fromSpec.continuous hMd
end GlobalTheory
