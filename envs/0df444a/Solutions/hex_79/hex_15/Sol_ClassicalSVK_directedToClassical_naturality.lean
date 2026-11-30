-- Prove2me | solution 1 for ClassicalSVK.directedToClassical_naturality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:55:11.446142+00:00
-- url     : https://prove2.me/submissions/01a96306-7075-450d-8f01-068db971be4b

import Definitions.hex_17.hex_d3.Def_ClassicalSVK_Bridge_Categories
import Definitions.hex_00.hex_f3.Def_ClassicalSVK_Bridge_Naturality

set_option autoImplicit true
open CategoryTheory
open scoped unitInterval FundamentalCategory
universe u
open ClassicalSVK
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
attribute [local instance] ClassicalSVK._p2m_local_instance_c9e55bf4e7_12
attribute [local instance] ClassicalSVK._p2m_local_instance_c9e55bf4e7_13
attribute [local instance] ClassicalSVK._p2m_local_instance_c9e55bf4e7_14
attribute [local instance] ClassicalSVK._p2m_local_instance_c9e55bf4e7_15
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid
namespace ClassicalSVK
theorem _root_.solution (f : dTopCat.of X ⟶ dTopCat.of Y) :
    (FundamentalCategory.fundamentalCategoryFunctor.map f).toFunctor ⋙
        directedToClassical (X := Y) =
        directedToClassical (X := X) ⋙
        (CategoryTheory.Grpd.forgetToCat.map
          (FundamentalGroupoid.fundamentalGroupoidFunctor.map
            (TopCat.ofHom f.toContinuousMap))).toFunctor := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y q
  change directedClassToPathClass (Dipath.Dihomotopic.Quotient.mapFn q f) ≍
    (directedClassToPathClass q).map f.toContinuousMap
  refine Quotient.inductionOn q ?_
  intro p
  rfl
end ClassicalSVK
