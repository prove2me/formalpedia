-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.twistedField_curve
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:34:49.264423+00:00
-- url     : https://prove2.me/submissions/2e849693-0fcc-4ad6-97cd-a6a1b22c8777

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_86.hex_63.Def_WeilConjectures_CurveTrace_TwistKaehlerBaseEquiv
import Definitions.hex_cd.hex_fb.Def_WeilConjectures_CurveTrace_TwistRootDescent
import Theorems.hex_b8.hex_eb.Thm_AlgebraicCurve_exists_isCurveOver_adjoin_range_eq_top_apply_algEquiv_eq_pow_of_pow_eq_one
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
import Theorems.hex_4e.hex_00.Thm_WeilConjectures_CurveTrace_Twist_twistedField_fg
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open IntermediateField AlgebraicCurve

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u

section Cyclic

variable {k : Type} {F₀ : Type u} [Field k] [Fintype k] [Field F₀] [Algebra k F₀]
  (p : ℕ) [Fact p.Prime] [CharP F₀ p] (m o : ℕ) (ho : 0 < o)
  (hcard : Fintype.card k = (p ^ m) ^ o) (hm : 0 < m)
  (γ : RingAut F₀) (hγo : γ ^ o = 1)
  (hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)

include ho hγo in
theorem _root_.WeilConjectures.CurveTrace.Twist.finite_zpowers_gamma : Finite (Subgroup.zpowers γ) :=
  (isOfFinOrder_iff_pow_eq_one.2 ⟨o, ho, hγo⟩).finite_zpowers

variable [CharP k p]

section Card

open Polynomial

variable (k)

end Card

include hcard ho hm hγo hγk in
theorem _root_.solution [IsCurveOver k F₀]
    (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤) :
    letI := WeilConjectures.CurveTrace.Twist.twistedAlgebra p m γ hγk
    IsCurveOver (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) ∧
      ∃ s : Finset (WeilConjectures.CurveTrace.Twist.twistedField γ),
        adjoin (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (s : Set (WeilConjectures.CurveTrace.Twist.twistedField γ)) = ⊤ := by
  letI := WeilConjectures.CurveTrace.Twist.twistedAlgebra p m γ hγk
  have hfgS := WeilConjectures.CurveTrace.Twist.twistedField_fg p m o ho hcard hm γ hγo hγk hfg
  haveI := WeilConjectures.CurveTrace.Twist.finite_zpowers_gamma o ho γ hγo
  haveI : IsScalarTower (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) F₀ := IsScalarTower.of_algebraMap_eq
    (fun x => by
      rw [IsScalarTower.algebraMap_apply (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) k F₀ x]
      rfl)
  haveI : Algebra.EssFiniteType (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) := IntermediateField.fg_top_iff.mp
    (by obtain ⟨s, hs⟩ := hfgS; exact ⟨s, hs⟩)
  haveI : Algebra.IsSeparable (WeilConjectures.CurveTrace.Twist.twistedField γ) F₀ := inferInstance
  haveI : Algebra.FormallyEtale (WeilConjectures.CurveTrace.Twist.twistedField γ) F₀ := Algebra.FormallyEtale.of_isSeparable (WeilConjectures.CurveTrace.Twist.twistedField γ) F₀
  haveI : Algebra.FormallyUnramified (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) k := Algebra.FormallyUnramified.of_isSeparable (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) k
  have hΩk : Module.finrank F₀ Ω[F₀⁄k] = 1 := IsCurveOver.finrank_kaehler
  have hΩE : Module.finrank F₀ Ω[F₀⁄(WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k))] = 1 :=
    (WeilConjectures.CurveTrace.Twist.kaehlerUnramifiedBaseEquiv (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) k F₀).finrank_eq.trans hΩk
  have hΩS : Module.finrank (WeilConjectures.CurveTrace.Twist.twistedField γ) Ω[(WeilConjectures.CurveTrace.Twist.twistedField γ)⁄(WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k))] = 1 := by
    rw [← hΩE, ← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) F₀).finrank_eq,
      Module.finrank_baseChange]
  haveI : Algebra.Transcendental (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro h
    haveI := h
    haveI : Algebra.FormallyUnramified (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) := Algebra.FormallyUnramified.of_isSeparable (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ)
    have hz : Module.finrank (WeilConjectures.CurveTrace.Twist.twistedField γ) Ω[(WeilConjectures.CurveTrace.Twist.twistedField γ)⁄(WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k))] = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨t, ht, hfin, hsep⟩ :=
    AlgebraicCurve.exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one hΩS
  exact ⟨AlgebraicCurve.isCurveOver_of_transcendental_of_isSeparable (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) t ht hfin hsep, hfgS⟩

end Cyclic

section Root

end Root

end WeilConjectures.CurveTrace.Twist

end

end
