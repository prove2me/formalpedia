-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_624c24228979
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:41:08.803152+00:00
-- url     : https://prove2.me/submissions/d2907438-0b54-42ef-9d34-8b6476ebe2a7

import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Theorems.hex_58.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gOf_spec_4388913bbb95
import Theorems.hex_51.hex_b3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_wd_c2435b3d2677
import Theorems.hex_50.hex_ec.Thm_Formalism_MainNotions_G_LatticeSystems_jd_actX_one
import Theorems.hex_a6.hex_0b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_one
import Theorems.hex_85.hex_e9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_standardTuple_isLattice_dea7c7d11dfc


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
theorem _root_.solution : valE P hp (standardTuple P) = EV P := by
  classical
  unfold valE
  rw [dif_pos (standardTuple_isLattice P)]
  have := wd P hp v0 (gOf P hp (standardTuple P) (standardTuple_isLattice P)) 1 (by rw [gOf_spec, jd_smul_one])
  rw [this, map_one, Units.val_one, one_smul, jd_actX_one, LinearMap.id_apply]
end Formalism.BasicNotions.Examples₂.NZ
