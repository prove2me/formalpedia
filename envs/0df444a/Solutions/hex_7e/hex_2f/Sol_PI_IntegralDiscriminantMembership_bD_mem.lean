-- Prove2me | solution 1 for PI.IntegralDiscriminantMembership.bD_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:46:06.244023+00:00
-- url     : https://prove2.me/submissions/d3540959-a9f4-4cae-b533-9ebeabb63e51

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Theorems.hex_25.hex_d0.Thm_PI_IntegralDiscriminantMembership_cj_alg
import Theorems.hex_35.hex_4b.Thm_PI_IntegralDiscriminantMembership_mem_O_iff
import Theorems.hex_86.hex_1b.Thm_PI_IntegralDiscriminantMembership_mem_of_sq_mem
import Theorems.hex_e9.hex_7f.Thm_PI_IntegralDiscriminantMembership_four_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.IntegralDiscriminantMembership
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
namespace PI.IntegralDiscriminantMembership
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) {w : E} {t n0 : F} (ht : algebraMap F E t = w + M.L.cj w)
    (hn : algebraMap F E n0 = w * M.L.cj w) (htO : t ∈ 𝒪[F]) (hnO : n0 ∈ 𝒪[F]) {a b : F}
    (hx : algebraMap F E a + algebraMap F E b * w ∈ M.L.O) : b * (t ^ 2 - 4 * n0) ∈ 𝒪[F] := by
  obtain ⟨⟨T, hT⟩, ⟨N, hN⟩⟩ := (mem_O_iff M _).mp hx
  set x := algebraMap F E a + algebraMap F E b * w with hxdef
  have hcx : M.L.cj x = algebraMap F E a + algebraMap F E b * M.L.cj w := by
    rw [hxdef, map_add, map_mul, cj_alg M, cj_alg M]
  have hE : algebraMap F E ((T : F) ^ 2 - 4 * (N : F)) = algebraMap F E (b ^ 2 * (t ^ 2 - 4 * n0)) := by
    have h1 : algebraMap F E ((T : F) ^ 2 - 4 * (N : F)) = (x - M.L.cj x) ^ 2 := by
      rw [map_sub, map_mul, map_pow, hT, hN, map_ofNat]
      ring
    have h2 : algebraMap F E (b ^ 2 * (t ^ 2 - 4 * n0)) = (x - M.L.cj x) ^ 2 := by
      rw [map_mul, map_sub, map_mul, map_pow, map_pow, ht, hn, map_ofNat, hcx, hxdef]
      ring
    rw [h1, h2]
  have hb2 : b ^ 2 * (t ^ 2 - 4 * n0) ∈ 𝒪[F] := by
    rw [← algebraMap_inj M hE]
    exact sub_mem (pow_mem T.2 2) (mul_mem four_mem N.2)
  have hD : t ^ 2 - 4 * n0 ∈ 𝒪[F] := sub_mem (pow_mem htO 2) (mul_mem four_mem hnO)
  apply mem_of_sq_mem
  have e : (b * (t ^ 2 - 4 * n0)) ^ 2 = (b ^ 2 * (t ^ 2 - 4 * n0)) * (t ^ 2 - 4 * n0) := by ring
  rw [e]
  exact mul_mem hb2 hD
end PI.IntegralDiscriminantMembership
