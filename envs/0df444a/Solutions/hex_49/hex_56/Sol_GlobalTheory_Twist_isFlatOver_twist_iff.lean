-- Prove2me | solution 1 for GlobalTheory.Twist.isFlatOver_twist_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:01.02997+00:00
-- url     : https://prove2.me/submissions/477b082a-0998-4f84-9335-55fa82e9e8ca

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist
import Theorems.hex_33.hex_44.Thm_GlobalTheory_Twist_nonempty_stalkEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res le_iSup_inf unitMod homOfLinear isoOfLinear toMod
  resG_g_self resG_cocycle)
open GlobalTheory
open GlobalTheory.Twist
variable {X Y : Scheme.{0}} {F G H : X.Modules} {L M N : LB X}
namespace GlobalTheory.Twist
theorem _root_.solution (hL : L.IsLB) [F.IsQuasicoherent] {R : Type*} [CommRing R]
    (ρ : R →+* Γ(X, ⊤)) : QCoh.IsFlatOver (twist F L) ρ ↔ QCoh.IsFlatOver F ρ := by
  haveI := isQuasicoherent_twist (F := F) hL
  rw [QCoh.isFlatOver_iff_stalk, QCoh.isFlatOver_iff_stalk]
  refine forall_congr' fun x => ?_
  obtain ⟨e⟩ := nonempty_stalkEquiv (F := F) hL x
  letI := QCoh.baseModuleStalk F ρ x
  letI := QCoh.baseModuleStalk (twist F L) ρ x
  exact Module.Flat.equiv_iff (e.toAddEquiv.toLinearEquiv fun r t => e.map_smul _ t)
end GlobalTheory.Twist
