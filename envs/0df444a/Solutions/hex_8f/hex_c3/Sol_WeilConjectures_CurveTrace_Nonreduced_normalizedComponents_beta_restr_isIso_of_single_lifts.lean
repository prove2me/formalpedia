-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_restr_isIso_of_single_lifts
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:20.737469+00:00
-- url     : https://prove2.me/submissions/f3c4dd14-61f7-4b9a-a936-d1139260fa6a

import Mathlib
import Theorems.hex_50.hex_8a.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_beta_stalk_isIso_of_single_lift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_restr_isIso_of_single_lifts`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open GrothendieckTopology
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Nonreduced

/-- The comparison with the normalized components is an isomorphism over points with a single geometric lift -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (U : (reduction P).Opens)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ U.toScheme),
      ∃ (i : irreducibleComponents X) (t : FibPt (N.map i) (s ≫ U.ι)),
        (∀ v : FibPt (N.map i) (s ≫ U.ι), v = t) ∧
        ∀ r, r ≠ i → IsEmpty (FibPt (N.map r) (s ≫ U.ι))) :
    IsIso ((restr U.ι).map (biproduct.lift (fun r => betaMu (N.map r) n))) := by
  let W := U.toScheme
  let q := U.ι
  let β := biproduct.lift (fun r => betaMu (N.map r) n)
  have hP := isConservative_pointSmallEtale_ulift (fun w : W => algPt W w) (by
    ext w
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨w, default, algPt_default W w⟩)
  apply ((hP.jointlyReflectIsomorphisms Ab.{1}).isIso_iff _).mpr
  rintro ⟨_, ⟨w⟩⟩
  let s := algPt W w
  change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale s)).sheafFiber.map
    ((restr q).map β))
  rw [isIso_map_iff_of_iso (sheafFiberUliftIso _)]
  let e := sheafFiberPullbackIso q s ≪≫ Functor.isoWhiskerRight (restrIsoPullback q).symm _
  change IsIso ((restr q ⋙ (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).map β)
  rw [← isIso_map_iff_of_iso e]
  obtain ⟨i, t, ht, hz⟩ := h _ s
  exact normalizedComponents_beta_stalk_isIso_of_single_lift N n hn (s ≫ q) i t ht hz

end WeilConjectures.CurveTrace.Nonreduced
end

end
