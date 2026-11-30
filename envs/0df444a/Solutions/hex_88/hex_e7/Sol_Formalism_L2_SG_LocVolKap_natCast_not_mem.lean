-- Prove2me | solution 1 for Formalism.L2.SG.LocVolKap.natCast_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:34:08.601218+00:00
-- url     : https://prove2.me/submissions/912cf7a4-39b6-4582-827b-ecbb6a6718c4

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.LocVolKap
theorem _root_.solution (c g : ℕ) (hcg : Nat.Coprime c g) (hg : (g : 𝓞 F) ∈ v.asIdeal) :
    (c : 𝓞 F) ∉ v.asIdeal := by
  intro hc
  have hz := Nat.gcd_eq_gcd_ab c g
  rw [Nat.Coprime.gcd_eq_one hcg] at hz
  have key := congrArg (Int.cast : ℤ → 𝓞 F) hz
  push_cast at key
  have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
    rw [key]
    exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_right _ _ hg)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
end Formalism.L2.SG.LocVolKap
