-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_wd_c2435b3d2677
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:14.135936+00:00
-- url     : https://prove2.me/submissions/959f5d9c-fc01-47f2-a3e7-f50749633f5d

import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Theorems.hex_45.hex_d7.Thm_Formalism_MainNotions_G_LatticeSystems_jd_actX_mul
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_mul
import Theorems.hex_a6.hex_0b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_one
import Theorems.hex_7f.hex_07.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stab_EV_bfc83f6864e6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
variable (v0 : Fin P.nV)
include v0
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (g g' : (levB P hp).Γ) (h : (levB P hp).smul g (standardTuple P) = (levB P hp).smul g' (standardTuple P)) :
    ((levB P hp).χ g : O) • (levB P hp).actX g (EV P) = ((levB P hp).χ g' : O) • (levB P hp).actX g' (EV P) := by
  have hk : (levB P hp).smul (g'⁻¹ * g) (standardTuple P) = standardTuple P := by
    rw [jd_smul_mul, h, ← jd_smul_mul, inv_mul_cancel, jd_smul_one]
  have hs := stab_EV P hp v0 (g'⁻¹ * g) hk
  have hg : g = g' * (g'⁻¹ * g) := by group
  conv_lhs => rw [hg, map_mul, Units.val_mul, jd_actX_mul, LinearMap.comp_apply, mul_smul,
    ← LinearMap.map_smul_of_tower, hs]
end Formalism.BasicNotions.Examples₂.NZ
