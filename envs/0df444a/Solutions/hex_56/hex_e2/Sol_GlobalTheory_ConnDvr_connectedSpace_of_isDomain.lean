-- Prove2me | solution 1 for GlobalTheory.ConnDvr.connectedSpace_of_isDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:32.829793+00:00
-- url     : https://prove2.me/submissions/4bd3aecf-6654-4dcb-a099-b4fa50b591bf

import Mathlib
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_22.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfIsDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConnDvr
namespace GlobalTheory.ConnDvr
theorem _root_.solution (X : Scheme.{0}) [IsDomain Γ(X, ⊤)] : ConnectedSpace X := by
  have hne : Nonempty X := by
    by_contra h
    have hT : (⊤ : X.Opens) = ⊥ := by
      ext x
      exact (h ⟨x⟩).elim
    have : Subsingleton Γ(X, ⊤) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hT)
    exact false_of_nontrivial_of_subsingleton Γ(X, ⊤)
  refine { toNonempty := hne, isPreconnected_univ := ?_ }
  intro U W hU hW hc ⟨u, _, hu⟩ ⟨w, _, hw⟩
  by_contra hd
  let U' : X.Opens := ⟨U, hU⟩
  let W' : X.Opens := ⟨W, hW⟩
  have h0 : U' ⊓ W' = ⊥ := le_bot_iff.1 fun y hy => hd ⟨y, trivial, hy⟩
  have h1 : U' ⊔ W' = ⊤ := top_unique fun y _ => hc (Set.mem_univ y)
  have : Nonempty U' := ⟨⟨u, hu⟩⟩
  have : Nonempty W' := ⟨⟨w, hw⟩⟩
  have hdom : IsDomain Γ(X, U' ⊔ W') := by rw [h1]; infer_instance
  let e : Γ(X, U' ⊔ W') ≅ CommRingCat.of _ :=
    (X.sheaf.isProductOfDisjoint U' W' h0).conePointUniqueUpToIso
      (CommRingCat.prodFanIsLimit _ _)
  have : IsDomain (Γ(X, U') × Γ(X, W')) :=
    e.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  exact false_of_nontrivial_of_product_domain Γ(X, U') Γ(X, W')
end GlobalTheory.ConnDvr
