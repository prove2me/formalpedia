-- Prove2me | solution 1 for Formalism.L2.Ker.half_periods_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:39:03.812719+00:00
-- url     : https://prove2.me/submissions/a0248f64-50b2-4356-a0d5-95ad6992971d

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_3d.hex_f4.Thm_Formalism_L2_Ker_half_periods_complex
import Theorems.hex_9b.hex_d4.Thm_Formalism_L2_Ker_twist_homomorphism
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
namespace Formalism.L2.Ker
theorem _root_.solution : HalvesOfLa := by
  intro E _ _ _ ι _ _ a b emb δ d sc AA0 SS N N' c hδ hc hSS hN h0 hB hA
  have eA : AC emb δ AA0 SS N N' c = LamC emb δ AA0 N (twist₂ N' c fun Q => -expS SS Q) := by
    unfold AC LamC halfAO; rw [twist_homomorphism E a b AA0 N N' c _ hN hc]
  have eB : BC emb δ AA0 SS N N' c = LamC emb δ AA0 N (twist₂ N' c (expS SS)) := by
    unfold BC LamC halfBO; rw [twist_homomorphism E a b AA0 N N' c _ hN hc]
  exact half_periods_complex E ι a b emb δ d sc AA0 SS N N' c hδ hc hSS h0.1 (by rw [eA]; exact hA.1) (by rw [eB]; exact hB.1) h0.2
    (by rw [eA]; exact hA.2) (by rw [eB]; exact hB.2)
end Formalism.L2.Ker
