-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:41:09.526596+00:00
-- url     : https://prove2.me/submissions/417ca82d-482c-4c81-b323-15986ce74cf8

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_97.hex_c2.Thm_UpperTheory_V_Hi_GlAx_unif_spec
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution (c : ℕ) (x : 𝒪[k]) :
    x ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ c ↔ valuation k (x : k) ≤ uniformizer k ^ (c : ℤ) := by
  have hv := Valuation.integer.integers (valuation k)
  let p : 𝒪[k] := ⟨unif k, (unif_spec.trans_lt uniformizer_lt_one).le⟩
  have hp : IsLocalRing.maximalIdeal 𝒪[k] = Ideal.span {p} := by
    ext y
    rw [Ideal.mem_span_singleton, hv.dvd_iff_le, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      hv.isUnit_iff_valuation_eq_one]
    change _ ↔ valuation k (y : k) ≤ valuation k (unif k : k)
    rw [unif_spec, le_uniformizer_iff]
    exact ⟨fun h => lt_of_le_of_ne y.2 h, fun h => h.ne⟩
  rw [hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hv.dvd_iff_le, map_pow, map_pow, zpow_natCast]
  change valuation k (x : k) ≤ valuation k (unif k : k) ^ c ↔ _
  rw [unif_spec]
end UpperTheory.V.Hi.GlAx
