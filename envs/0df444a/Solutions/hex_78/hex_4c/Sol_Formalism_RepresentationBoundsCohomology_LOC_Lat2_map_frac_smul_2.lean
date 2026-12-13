-- Prove2me | solution 2 for Formalism.RepresentationBoundsCohomology.LOC.Lat2.map_frac_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:34:12.406669+00:00
-- url     : https://prove2.me/submissions/14823626-e85e-4153-8735-a7cab99c9fe9

import Mathlib
import Definitions.hex_ee.hex_74.Def_Formalism_WachLatticeTwists_LatticeDualFibres_StatDualFibreLattice
import Definitions.hex_25.hex_31.Def_Formalism_WachLatticeTwists_LatticeDualFibres_LatticeDualProofs_ExistsBasisOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.LOC
open Module
open Formalism.RepresentationBoundsCohomology.LOC.Lat2
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
theorem solution {V W : Type u} [AddCommGroup V] [Module O V] [Module (FractionRing O) V]
    [IsScalarTower O (FractionRing O) V] [AddCommGroup W] [Module O W] [Module (FractionRing O) W]
    [IsScalarTower O (FractionRing O) W] (f : V →ₗ[O] W) (c : FractionRing O) (x : V) :
    f (c • x) = c • f x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
