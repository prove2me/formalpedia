-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.awayLcc_of_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:19:03.773562+00:00
-- url     : https://prove2.me/submissions/b404ec71-64ef-43d0-aee4-6eeae34eb856

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.awayLcc_of_shortExact`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek

set_option backward.isDefEq.respectTransparency.types false

section Away

variable {A : Type} [CommRing A]

variable [IsDomain A]

set_option maxHeartbeats 1600000 in

/-- Generic constancy is stable under extensions -/
theorem _root_.solution {S : ShortComplex (SmallEtaleAbelianSheaf (P1 A))}
    (hS : S.ShortExact) (h₁ : AwayLcc S.X₁) (h₃ : AwayLcc S.X₃) : AwayLcc S.X₂ := by
  obtain ⟨a₁, ha₁, h₁⟩ := h₁
  obtain ⟨a₃, ha₃, h₃⟩ := h₃
  refine ⟨a₁ * a₃, mul_ne_zero ha₁ ha₃, fun q ↦ ?_⟩
  let F := smallEtalePullback (ιAway (a₁ * a₃))
  have : PreservesFiniteLimits F := inferInstance
  have : F.PreservesHomology := inferInstance
  have k₁ : ∀ m, IsFiniteLocallyConstant (F.obj ((higherDirectImage (P1.π A) m).obj S.X₁)) :=
    fun m ↦ lcc_away_mul (h₁ m) a₃
  have k₃ : ∀ m, IsFiniteLocallyConstant (F.obj ((higherDirectImage (P1.π A) m).obj S.X₃)) :=
    fun m ↦ lcc_away_mul' (h₃ m) a₁
  cases q with
  | zero =>
    have : Mono S.f := hS.mono_f
    have hm := mono_higherDirectImage_zero_map (P1.π A) S.f
    have hm' : Mono (F.map ((higherDirectImage (P1.π A) 0).map S.f)) := inferInstance
    have h₂ : (ShortComplex.mk (0 : (0 : SmallEtaleAbelianSheaf (Spec (.of (Localization.Away
        (a₁ * a₃))))) ⟶ _) (F.map ((higherDirectImage (P1.π A) 0).map S.f)) (by simp)).Exact :=
      (ShortComplex.exact_iff_mono _ rfl).2 hm'
    exact isFiniteLocallyConstant_of_exact₅ (0 : (0 : SmallEtaleAbelianSheaf (Spec (.of
        (Localization.Away (a₁ * a₃))))) ⟶ _) _ _ _
      (by simp) ((S.map (higherDirectImage (P1.π A) 0)).map F).zero
      (((sc₃ (P1.π A) hS 0)).map F).zero h₂ ((exact₂ (P1.π A) hS 0).map F)
      ((exact₃ (P1.π A) hS 0).map F) (isFiniteLocallyConstant_zero _) (k₁ 0) (k₃ 0) (k₁ 1)
  | succ n =>
    exact isFiniteLocallyConstant_of_exact₅ _ _ _ _ ((sc₁ (P1.π A) hS n).map F).zero
      ((S.map (higherDirectImage (P1.π A) (n + 1))).map F).zero
      ((sc₃ (P1.π A) hS (n + 1)).map F).zero ((exact₁ (P1.π A) hS n).map F)
      ((exact₂ (P1.π A) hS (n + 1)).map F) ((exact₃ (P1.π A) hS (n + 1)).map F)
      (k₃ n) (k₁ (n + 1)) (k₃ (n + 1)) (k₁ (n + 2))

end Away

section Coeff

variable (K : Type)
  [Field K]
  [PerfectField K]
  {A : Type}
  [CommRing A]
  [IsDomain A]
  [Algebra K A]
  [Algebra.FiniteType K A]
  {D0 : Scheme.{0}}
  (i0 : D0 ⟶ P1 A)
  [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)]
  [AlgebraicGeometry.Etale (i0 ≫ P1.π A)]
  {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme)
  [IsFinite p]
  [AlgebraicGeometry.Etale p]
  [AlgebraicGeometry.IsIntegral U']
  (n : ℕ)

end Coeff

end WeilConjectures.TraceFormula.Finiteness
end

end
