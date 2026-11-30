-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LPdCut.sub_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:36.153779+00:00
-- url     : https://prove2.me/submissions/189de5d0-c529-4933-bf27-572dda572eb6

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LPdCut
namespace LateralTheory.EtaleTrace.LPdCut
theorem _root_.solution {R : Type} [CommRing R] {X Y : Scheme.{0}} (a : X ⟶ Y) [IsIso a] (F : Shv R) (n : ℤ)
    [h : Subsingleton (H R (sch.obj Y) F n)] : Subsingleton (H R (sch.obj X) F n) := by
  have : ∀ y, pull R (sch.map a) F n (pull R (sch.map (inv a)) F n y) = y := fun y => by
    rw [← pull_comp, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, pull_id]
  exact ⟨fun y y' => by rw [← this y, ← this y', Subsingleton.elim (pull R (sch.map (inv a)) F n y)]⟩
end LateralTheory.EtaleTrace.LPdCut
