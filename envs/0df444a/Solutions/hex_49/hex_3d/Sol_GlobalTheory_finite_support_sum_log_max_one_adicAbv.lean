-- Prove2me | solution 1 for GlobalTheory.finite_support_sum_log_max_one_adicAbv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:45:06.180086+00:00
-- url     : https://prove2.me/submissions/c66edc59-d80a-4e59-8d8a-33d5ebc3ce39

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_9f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportSumLogMaxOneAdicAbv
import Theorems.hex_10.hex_db.Thm_GlobalTheory_support_log_max_one_adicAbv_subset
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite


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
    ∀ (F : Type) [Field F] [NumberField F] (s : Finset F),
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ∑ c ∈ s, Real.log (max 1 (NumberField.HeightOneSpectrum.adicAbv F v c))).Finite := by
  intro F _ _ s
  refine (Set.Finite.biUnion s.finite_toSet fun c _ =>
    (HeightOneSpectrum.Support.finite (𝓞 F) c).subset
      (support_log_max_one_adicAbv_subset F c)).subset ?_
  intro v hv
  rw [Function.mem_support] at hv
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  exact Set.mem_biUnion (Finset.mem_coe.2 hc) hne
end GlobalTheory
