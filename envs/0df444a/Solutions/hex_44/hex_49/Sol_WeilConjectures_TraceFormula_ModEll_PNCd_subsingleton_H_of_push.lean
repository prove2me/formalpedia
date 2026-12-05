-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.PNCd.subsingleton_H_of_push
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:15:10.186436+00:00
-- url     : https://prove2.me/submissions/0d952e94-8d79-444d-bd2f-3fc0ec45f623

import Mathlib
import Theorems.hex_a3.hex_66.Thm_WeilConjectures_TraceFormula_ModEll_PNCd_VanGood_of_bounded

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.PNCd.subsingleton_H_of_push`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.ModEll.PNCd

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.ModEll

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Triang

variable {𝒞 : Type*}
  [Category* 𝒞]
  [HasZeroObject 𝒞]
  [HasShift 𝒞 ℤ]
  [Preadditive 𝒞]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive]
  [Pretriangulated 𝒞]

end Triang

section Bounded

variable {𝒜 : Type*}
  [Category* 𝒜]
  [Abelian 𝒜]
  [HasDerivedCategory 𝒜]
  (D : ℤ)

end Bounded

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Leray

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- Cohomological vanishing through the Leray spectral sequence -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf Y) (B : ℕ)
    (hz : ∀ b : ℕ, B < b → IsZero ((higherDirectImage f b).obj F)) (D : ℕ)
    (hv : ∀ b a : ℕ, D < a + b → Subsingleton (((higherDirectImage f b).obj F).H a)) (q : ℕ)
    (hq : D < q) : Subsingleton (F.H q) := by
  let R := injectiveResolution F
  let K := Q.obj ((cxPush f).obj R.cochainComplex)
  have hGE : K.IsGE 0 := inferInstance
  have hLE : K.IsLE (0 + (B : ℕ)) := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, (b : ℤ) = i := ⟨i.toNat, by omega⟩
    exact (hz b (by omega)).of_iso (homologyPushIso f R b)
  refine subsingleton_H_of_vanGood_push f R D ?_ q (by exact_mod_cast hq)
  refine VanGood.of_bounded (VT (topEtale X)) (D : ℤ)
    (fun n A ↦ ∀ m : ℕ, (D : ℤ) < m + n → Subsingleton (A.H m))
    (fun n e hA m hm ↦ (HIsoEquiv e m).subsingleton_congr.1 (hA m hm))
    (fun A n hA ↦ vanGood_single (D : ℤ) n hA)
    B K 0 hGE hLE fun i hi _ m hm ↦ ?_
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, (b : ℤ) = i := ⟨i.toNat, by omega⟩
  have := hv b m (by omega)
  exact (HIsoEquiv (homologyPushIso f R b).symm m).subsingleton_congr.1 this

end Leray

end WeilConjectures.TraceFormula.ModEll.PNCd
end

end
