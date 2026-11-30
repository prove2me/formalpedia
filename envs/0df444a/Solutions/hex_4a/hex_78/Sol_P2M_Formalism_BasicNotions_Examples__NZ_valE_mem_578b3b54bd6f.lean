-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_valE_mem_578b3b54bd6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:41:03.059232+00:00
-- url     : https://prove2.me/submissions/fe6ab104-175e-4765-b743-0f08b08d4779

import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Theorems.hex_58.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gOf_spec_4388913bbb95
import Theorems.hex_e7.hex_ed.Thm_Formalism_L2_G_Cmp_equivSys_HtupW
import Theorems.hex_2e.hex_07.Thm_P2M_Formalism_BasicNotions_Examples__NZ_EV_mem_3e230a965319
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
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (L : P.Tup) (hL : P.IsLatTup L) : valE P hp L ∈ P.HtupW L := by
  classical
  unfold valE
  rw [dif_pos hL]
  have h1 := Formalism.L2.G.Cmp.equivSys_HtupW (gatU P hp) () (gOf P hp L hL) (standardTuple P) (standardTuple_isLattice P) (EV P) (EV_mem P)
  have h2 : (gatU P hp).P.HtupW (((gatU P hp).lev ()).smul (gOf P hp L hL) (standardTuple P)) = P.HtupW L := by
    show P.HtupW ((levB P hp).smul (gOf P hp L hL) (standardTuple P)) = _
    rw [gOf_spec]
  rw [h2] at h1
  exact h1
end Formalism.BasicNotions.Examples₂.NZ
