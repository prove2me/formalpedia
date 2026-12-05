-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartKummerBoundary_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:41:42.227148+00:00
-- url     : https://prove2.me/submissions/69c61706-9b49-4f49-b2a0-7a344b9ab656

import Mathlib
import Theorems.hex_af.hex_23.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_isIso
import Theorems.hex_88.hex_08.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormMu_eq_transfer
import Theorems.hex_90.hex_9c.Thm_WeilConjectures_PoincareDuality_TraceFK_finite_kummer_boundary

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartKummerBoundary_transfer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The Kummer boundary is compatible with transfer -/
theorem _root_.solution {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [IsLocallyNoetherian Y]
    (c : Y ⟶ Spec (.of k)) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (hx : IsUnit (n : Γ(X, ⊤))) (hy : IsUnit (n : Γ(Y, ⊤))) (z : (Gm X).H 1) :
    let m := flat f (betaMu f n)
    let : IsIso m := chartMuFlat_isIso f c n hζ
    Sheaf.H.map ((finiteFlatTrace f).hom.app (mu Y n)) 2
      (Sheaf.H.map ((smallEtalePushforward f).map (inv m)) 2
        ((HFiniteEquiv f (mu X n) 2).symm (z.comp (Kummer.shortExact n hx).extClass rfl))) =
      (Sheaf.H.map (chartNormGm f) 1 ((HFiniteEquiv f (Gm X) 1).symm z)).comp
        (Kummer.shortExact n hy).extClass rfl := by
  let m := flat f (betaMu f n)
  have : IsIso m := chartMuFlat_isIso f c n hζ
  let P := smallEtalePushforward f
  let T := (finiteFlatTrace f).hom.app (mu Y n)
  have hh : P.map (inv m) ≫ T = chartNormMu f n := by
    apply (cancel_epi (P.map m)).1
    rw [← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (chartNormMu_eq_transfer f c n hζ).symm
  change Sheaf.H.map T 2 (Sheaf.H.map (P.map (inv m)) 2 _) = _
  rw [← Sheaf.H.map_comp_apply, hh]
  exact finite_kummer_boundary f n hx hy (chartNormKummer f n) z

end WeilConjectures.PoincareDuality.TraceFK
end

end
