-- Prove2me | solution 2 for GlobalTheory.Mum.isMonHom_of_comp_mono_torus
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T09:29:05.717619+00:00
-- url     : https://prove2.me/submissions/37c0fa58-49d3-43e0-967d-dbd54d10a921

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_91.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusFactorBaseChangeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum
theorem _root_.solution {C : Type*} [Category C] [CartesianMonoidalCategory C] {M N P : C}
    [MonObj M] [MonObj N] [MonObj P] (e : M ⟶ N) (i : N ⟶ P) [Mono i] [IsMonHom i] [IsMonHom (e ≫ i)] :
    IsMonHom e := by
  constructor
  · apply (cancel_mono i).1
    rw [Category.assoc, IsMonHom.one_hom (e ≫ i), IsMonHom.one_hom i]
  · apply (cancel_mono i).1
    rw [Category.assoc, IsMonHom.mul_hom (e ≫ i), Category.assoc, IsMonHom.mul_hom i,
      ← Category.assoc, tensorHom_comp_tensorHom]
