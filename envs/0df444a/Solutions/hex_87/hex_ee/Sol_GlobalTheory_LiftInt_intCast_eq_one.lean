-- Prove2me | solution 1 for GlobalTheory.LiftInt.intCast_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:26:40.527462+00:00
-- url     : https://prove2.me/submissions/c0d8bc94-6b9c-45be-9cd7-a579c87cfbcc

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_fc.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactUnitaryOfSplitPlaceLift
import Theorems.hex_53.hex_ef.Thm_GlobalTheory_LiftInt_intCast_le_one
import Theorems.hex_33.hex_c9.Thm_GlobalTheory_LiftInt_natCast_lt_one
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LiftInt
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.LiftInt
theorem _root_.solution (s : SplitPlace L) (g : ℕ) (hp : g.Prime) (hg : ((g : 𝓞 L) ∈ s.w.asIdeal)) (m : ℤ)
    (hm : ¬ (g : ℤ) ∣ m) : Valued.v ((m : s.v.adicCompletion (maximalRealSubfield L))) = 1 := by
  have hcop : IsCoprime (g : ℤ) m := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 : ¬ g ∣ m.natAbs := fun h => hm (Int.natCast_dvd.mpr h)
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 h1
  obtain ⟨a, b, hab⟩ := hcop
  refine le_antisymm (intCast_le_one s m) (not_lt.mp fun hlt => ?_)
  have e : ((a : s.v.adicCompletion (maximalRealSubfield L))) * (g : s.v.adicCompletion (maximalRealSubfield L)) +
      (b : s.v.adicCompletion (maximalRealSubfield L)) * (m : s.v.adicCompletion (maximalRealSubfield L)) = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : s.v.adicCompletion (maximalRealSubfield L))) hab
  have h1 : Valued.v ((a : s.v.adicCompletion (maximalRealSubfield L)) * (g : s.v.adicCompletion (maximalRealSubfield L))) < 1 := by
    rw [map_mul]
    calc _ ≤ 1 * Valued.v ((g : s.v.adicCompletion (maximalRealSubfield L))) := by gcongr; exact intCast_le_one s a
      _ < 1 := by rw [one_mul]; exact natCast_lt_one s g hg
  have h2 : Valued.v ((b : s.v.adicCompletion (maximalRealSubfield L)) * (m : s.v.adicCompletion (maximalRealSubfield L))) < 1 := by
    rw [map_mul]
    calc _ ≤ 1 * Valued.v ((m : s.v.adicCompletion (maximalRealSubfield L))) := by gcongr; exact intCast_le_one s b
      _ < 1 := by rwa [one_mul]
  have h3 := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)
  rw [e, map_one] at h3
  exact lt_irrefl _ h3
end GlobalTheory.LiftInt
