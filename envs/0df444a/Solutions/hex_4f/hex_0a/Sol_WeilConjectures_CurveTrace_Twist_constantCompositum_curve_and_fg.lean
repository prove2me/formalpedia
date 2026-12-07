-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.constantCompositum_curve_and_fg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:20.362405+00:00
-- url     : https://prove2.me/submissions/ba9a0bd9-d8aa-4e26-8bb2-3e1e7c648e33

import Mathlib
import Definitions.hex_49.hex_05.Def_WeilConjectures_CurveTrace_TwistConstantCompositum
import Definitions.hex_3b.hex_c4.Def_WeilConjectures_CurveTrace_TwistConstantCompositumCurve
import Definitions.hex_86.hex_63.Def_WeilConjectures_CurveTrace_TwistKaehlerBaseEquiv
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Twist.constantCompositum_curve_and_fg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.CurveTrace.Twist.constantCompositumCurveConstantsAlgebra WeilConjectures.CurveTrace.Twist.constantCompositumCurveBaseTower

noncomputable section
set_option autoImplicit false
open IntermediateField AlgebraicCurve KaehlerDifferential
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K F₀ F : Type*} [Field k] [PerfectField k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra k K] [Algebra k F] [Algebra F₀ F] [Algebra K F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F] (E : IntermediateField k K) [Finite E]

variable [IsCurveOver k F₀] (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤)

include hfg in
/-- The constant compositum is a finitely generated function field over its constants -/
theorem _root_.solution :
    letI := constantCompositumConstantsAlgebra (F₀ := F₀) (F := F) E
    IsCurveOver E (constantCompositum (F₀ := F₀) (F := F) E) ∧
      ∃ s : Finset (constantCompositum (F₀ := F₀) (F := F) E), adjoin E (s : Set (constantCompositum (F₀ := F₀) (F := F) E)) = ⊤ := by
  let C := constantCompositum (F₀ := F₀) (F := F) E
  letI : Algebra.EssFiniteType k F₀ := IntermediateField.fg_top_iff.mp hfg
  letI : FiniteDimensional F₀ C := constantCompositum_finiteDimensional E
  letI : Algebra.IsSeparable F₀ C := constantCompositum_isSeparable E
  letI : Algebra.FormallyEtale F₀ C := Algebra.FormallyEtale.of_isSeparable F₀ C
  letI : Algebra.EssFiniteType k C := Algebra.EssFiniteType.comp k F₀ C
  letI : Algebra.EssFiniteType E C := Algebra.EssFiniteType.of_comp k E C
  letI : Algebra.FormallyUnramified k E := Algebra.FormallyUnramified.of_isSeparable k E
  have hΩk : Module.finrank C Ω[C⁄k] = 1 := by
    rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k F₀ C).finrank_eq,
      Module.finrank_baseChange, IsCurveOver.finrank_kaehler]
  have hΩE : Module.finrank C Ω[C⁄E] = 1 :=
    (kaehlerUnramifiedBaseEquiv k E C).finrank_eq.symm.trans hΩk
  letI : Algebra.Transcendental E C := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro h
    letI := h
    letI : Algebra.FormallyUnramified E C := Algebra.FormallyUnramified.of_isSeparable E C
    have hz : Module.finrank C Ω[C⁄E] = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨t, ht, hfin, hsep⟩ := AlgebraicCurve.exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one hΩE
  exact ⟨AlgebraicCurve.isCurveOver_of_transcendental_of_isSeparable E C t ht hfin hsep,
    IntermediateField.fg_top E C⟩
end WeilConjectures.CurveTrace.Twist
end

end
