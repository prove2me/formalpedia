-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:39:51.560344+00:00
-- url     : https://prove2.me/submissions/902475f8-fb3e-4743-8cb5-f8bffca1fc01

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_Cartier_IsRegularSec_secPow
import Theorems.hex_e6.hex_6f.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_inf
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_c8.hex_af.Thm_GlobalTheory_nonzeroLocus_secCast
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_nonzeroLocus_secPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw GlobalTheory.ProjSpace GlobalTheory.LBGerm
variable {X Y Z S : Scheme.{0}}
variable {A B L M N : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (hL : IsAmpleLB L) (hM : IsAmpleLB M) (hN : N.IsLB)
    (H : ∃ t : (LB.div (LB.div N L) M).Gen, t.IsGen) : IsAmpleLB N := by
  refine ⟨hN, hL.compactSpace, fun x => ?_⟩
  obtain ⟨n, hn, s, hs, ha⟩ := hL.exists_affine x
  obtain ⟨m, hm, t, ht, -⟩ := hM.exists_affine x
  obtain ⟨u, hu⟩ := exists_sec_pow_nonzeroLocus_eq_inf hL.isLB hM.isLB hN H (secPow s m)
    (secCast (Nat.mul_comm m n) (secPow t n))
  rw [nonzeroLocus_secCast, nonzeroLocus_secPow _ hn, nonzeroLocus_secPow _ hm] at hu
  exact ⟨n * m, Nat.mul_pos hn hm, u, hu.ge ⟨ht, hs⟩,
    hu ▸ isAffineOpen_nonzeroLocus_inf (isLB_lbPow hM.isLB m) t ha⟩
end IsAmpleLB
end GlobalTheory
