-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeCptTest.rootIdx_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:54:57.157882+00:00
-- url     : https://prove2.me/submissions/e7453a52-9513-424b-af6a-cae857c29d05

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeCptTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
namespace GlobalTheory.CompanionTheory.Ar.HodgeCptTest
theorem _root_.solution (D : Datum H) : Function.Bijective (HodgeCpt.rootIdx D) := by
  constructor
  · rintro ⟨τ, i⟩ ⟨τ', i'⟩ h
    unfold HodgeCpt.rootIdx at h
    have hi := i.2
    have hi' := i'.2
    by_cases a : (i : ℕ) < D.p <;> by_cases b : (i' : ℕ) < D.p <;> simp only [a, b, dif_pos, dif_neg, not_false_eq_true] at h
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl := Sum.inl.inj h1
      have := congrArg Fin.val (eq_of_heq h2)
      exact Prod.ext rfl (Fin.ext this)
    · exact absurd (Sigma.mk.inj_iff.mp h).1 (by simp)
    · exact absurd (Sigma.mk.inj_iff.mp h).1 (by simp)
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl := Sum.inr.inj h1
      have := congrArg Fin.val (eq_of_heq h2)
      simp only at this
      exact Prod.ext rfl (Fin.ext (by show (i : ℕ) = i'; omega))
  · rintro ⟨τ | τ, k⟩
    · have hk : (k : ℕ) < D.p := k.2
      refine ⟨(τ, ⟨k, by omega⟩), ?_⟩
      unfold HodgeCpt.rootIdx
      rw [dif_pos hk]
    · have hk : (k : ℕ) < D.q := k.2
      refine ⟨(τ, ⟨D.p + D.q - 1 - k, by omega⟩), ?_⟩
      unfold HodgeCpt.rootIdx
      rw [dif_neg (by show ¬ (D.p + D.q - 1 - k < D.p); omega)]
      congr 1
      exact Fin.ext (by show D.p + D.q - 1 - (D.p + D.q - 1 - k) = k; omega)
end GlobalTheory.CompanionTheory.Ar.HodgeCptTest
