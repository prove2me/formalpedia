-- Prove2me | solution 2 for GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:42:30.463314+00:00
-- url     : https://prove2.me/submissions/0b912956-3daf-4f2e-99f6-a2a679c11dd9

import Mathlib
import Definitions.hex_d8.hex_d0.Def_GroundTheory_GlobalFields_ClassFieldConsequences_CongruenceSubgroupLeStandardOpenSubgroup
import Definitions.hex_43.hex_d1.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain Function
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)
theorem solution (h : 𝔪.real = Set.univ) (x : IdeleGroup K) :
    𝔪.rayClassGroupEquiv_of_real_eq_univ h (QuotientGroup.mk x) =
      (QuotientGroup.mk x : _root_.GroundTheory.Global.RayClassGroup K 𝔪.ideal) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
