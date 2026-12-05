-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.orbit_count_gen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:24.984764+00:00
-- url     : https://prove2.me/submissions/3887d712-f5be-4829-9801-1102edcbb380

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_99.hex_89.Thm_GlobalTheory_CompanionTheory_OrbitCount_abstract_sum
import Theorems.hex_b2.hex_62.Thm_GlobalTheory_CompanionTheory_OrbitCount_out_invariant
import Theorems.hex_c2.hex_54.Thm_GlobalTheory_CompanionTheory_OrbitCount_proj_lift
import Theorems.hex_46.hex_f3.Thm_GlobalTheory_CompanionTheory_OrbitCount_relIndex_diag
import Theorems.hex_32.hex_5e.Thm_GlobalTheory_CompanionTheory_OrbitCount_weight_fiber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
theorem solution (Z L C : Subgroup H) (Δ M : Subgroup (H × H))
    (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z) (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L)
    (F : H × H → ℂ)
    (h1 : ∀ x : H, Z ⊓ L.map (MulAut.conj x).toMonoidHom ≤ C ∧
      (Z ⊓ L.map (MulAut.conj x).toMonoidHom).relIndex C ≠ 0)
    (h2 : ∀ t ∈ Z, ∀ c ∈ C, t * c * t⁻¹ ∈ C)
    (h3 : ∀ t ∈ Z, ∀ x h, F (t * x, t * h) = F (x, h))
    (h4 : ∀ l ∈ L, ∀ l' ∈ L, ∀ x h, F (x * l, h * l') = F (x, h))
    (hfin : {Q : DoubleCoset.Quotient (Δ : Set (H × H)) (M : Set (H × H)) |
      F (Quotient.out Q) ≠ 0}.Finite) :
    ∑ᶠ Q : DoubleCoset.Quotient (Δ : Set (H × H)) (M : Set (H × H)),
        (((Δ ⊓ M.map (MulAut.conj (Quotient.out Q)).toMonoidHom).relIndex
          (C.map ((MonoidHom.id H).prod (MonoidHom.id H))) : ℕ) : ℂ) * F (Quotient.out Q) =
      ∑ᶠ q : DoubleCoset.Quotient (Z : Set H) (L : Set H),
        (((Z ⊓ L.map (MulAut.conj (Quotient.out q)).toMonoidHom).relIndex C : ℕ) : ℂ) *
          ∑ᶠ p : H ⧸ L, F (Quotient.out q, p.out) := by
  have hF : ∀ t ∈ Z, ∀ l ∈ L, ∀ l' ∈ L, ∀ x h, F (t * x * l, t * h * l') = F (x, h) := by
    intro t ht l hl l' hl' x h
    rw [h4 l hl l' hl', h3 t ht]
  have hw := weight_fiber (C := C) hΔ hM h1 h2
  have key := abstract_sum (proj Z L Δ M) (lift Z L Δ M) (proj_lift hΔ hM)
    (fun Q => F (Quotient.out Q)) hfin
    (fun q => (((Z ⊓ L.map (MulAut.conj (Quotient.out q)).toMonoidHom).relIndex C : ℕ) : ℂ))
    (fun Q _ => (hw Q).1)
  have hR : ∀ q : DoubleCoset.Quotient (Z : Set H) (L : Set H),
      (∑ᶠ p : H ⧸ L, F (Quotient.out (lift Z L Δ M q p))) =
        ∑ᶠ p : H ⧸ L, F (Quotient.out q, p.out) := fun q =>
    finsum_congr fun p => out_invariant hΔ hM F hF _
  simp only [hR] at key
  rw [← key]
  refine finsum_congr fun Q => ?_
  have e := relIndex_diag hΔ hM C (Quotient.out Q)
  rw [e, (hw Q).2]
  push_cast
  rfl
