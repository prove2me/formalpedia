-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_single_bound
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:25.471281+00:00
-- url     : https://prove2.me/submissions/c6c32fa6-cfee-4b55-83fd-04f247de8177

import Mathlib
import Theorems.hex_3b.hex_ac.Thm_WeilConjectures_Etale_RfShriek_vanishing
import Theorems.hex_17.hex_97.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerived_single_isLE
import Definitions.hex_1d.hex_56.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbBounds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_single_bound`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek_1

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Glue (homologyDerivedPushSingleIso)
open WeilConjectures.TraceFormula.Proj (derivedPush plusQIso)
open WeilConjectures.CurveTrace

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Bounds for compactly supported pushforward of a single sheaf -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (G : SmallEtaleAbelianSheaf X)
    (hG : ∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) (i : ℤ) :
    ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor _ i).obj ((shriek j).obj G))).IsLE
      (i + 2 * (d : ℤ)) := by
  let H := (shriek j).obj G
  let e : WeilConjectures.TraceFormula.Proj.single H ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj H :=
    DerivedCategory.Plus.ι.preimageIso (plusQIso (DerivedResolution.singlePlus H))
  have h₀ : ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj H)).IsLE
      (2 * (d : ℤ)) := by
    apply (((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj H)).isLE_ι_obj_iff _).1
    rw [DerivedCategory.isLE_iff]
    intro a ha
    have ha₀ : 0 ≤ a := by omega
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, a = (q : ℤ) := ⟨a.toNat, by omega⟩
    have hq : 2 * d < q := by exact_mod_cast ha
    have hz := RfShriek.vanishing j p K hp d hd ℓ hℓ G hG q hq
    let c := (DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).mapIso ((derivedPush p).mapIso e.symm)
    exact hz.of_iso (c ≪≫ homologyDerivedPushSingleIso p H q)
  exact rightDerived_single_isLE (smallEtalePushforward p) H (2 * (d : ℤ)) h₀ i

end WeilConjectures.PoincareDuality.TraceFK
end

end
