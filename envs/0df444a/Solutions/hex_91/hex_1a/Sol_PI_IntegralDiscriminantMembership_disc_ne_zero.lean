-- Prove2me | solution 1 for PI.IntegralDiscriminantMembership.disc_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:57.01687+00:00
-- url     : https://prove2.me/submissions/9106ecb3-0f10-4194-86e3-ca8c4c345994

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) {w : E} (hwn : w ∉ Set.range (algebraMap F E)) {t n0 : F}
    (ht : algebraMap F E t = w + M.L.cj w) (hn : algebraMap F E n0 = w * M.L.cj w) : t ^ 2 - 4 * n0 ≠ 0 := by
  intro h0
  apply hwn
  have hsq : (w - M.L.cj w) ^ 2 = 0 := by
    have h1 : algebraMap F E (t ^ 2 - 4 * n0) = (w - M.L.cj w) ^ 2 := by
      rw [map_sub, map_mul, map_pow, ht, hn, map_ofNat]
      ring
    rw [← h1, h0, map_zero]
  haveI := M.L.reduced
  have hz : w - M.L.cj w = 0 := IsReduced.eq_zero _ ⟨2, hsq⟩
  have hfix : M.L.cj w = w := (sub_eq_zero.mp hz).symm
  obtain ⟨a, ha⟩ := (M.L.cj_fix w).mp hfix
  exact ⟨a, ha⟩
end PI.IntegralDiscriminantMembership
