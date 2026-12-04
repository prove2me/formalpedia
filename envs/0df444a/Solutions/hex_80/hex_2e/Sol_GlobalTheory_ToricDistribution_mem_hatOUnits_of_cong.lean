-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.mem_hatOUnits_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:34.737153+00:00
-- url     : https://prove2.me/submissions/6b6cdcab-9d80-497b-997d-89d12407b300

import Mathlib
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Theorems.hex_d6.hex_af.Thm_GlobalTheory_ToricDistribution_mem_hatO_of_cong
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_4f.hex_b9.Thm_GlobalTheory_CMVal_mem_hatOUnits
import Theorems.hex_03.hex_63.Thm_GlobalTheory_Mem_TupHecke_cmp_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.ToricDistribution
open GlobalTheory.Mem.TupHecke
variable {E : Type} [Field E] [NumberField E] {c : Ideal (OF E)} {n : ℕ}
namespace GlobalTheory.ToricDistribution
theorem _root_.solution (hn : 0 < n) (hc : (n : OF E) ∈ c) {u : (Af E)ˣ} (hu : Cong n u) : u ∈ hatOUnits c := by
  refine mem_hatOUnits.2 ⟨mem_hatO_of_cong hn hc fun P => (hu P).2, mem_hatO_of_cong hn hc fun P => ?_⟩
  have h1 : Valued.v (cmp P u : P.adicCompletion E) = 1 := (hu P).1
  have e : (↑u⁻¹ : Af E) P - 1 = -((cmp P u : P.adicCompletion E)⁻¹ * (cmp P u - 1)) := by
    rw [← cmp_val, map_inv, Units.val_inv_eq_inv_val, mul_sub, inv_mul_cancel₀ (cmp P u).ne_zero]
    ring
  rw [e, Valuation.map_neg, map_mul, map_inv₀, h1, inv_one, one_mul]
  exact (hu P).2
end GlobalTheory.ToricDistribution
