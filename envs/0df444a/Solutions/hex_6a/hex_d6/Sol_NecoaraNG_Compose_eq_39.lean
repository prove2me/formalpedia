-- Prove2me | solution 1 for NecoaraNG.Compose.eq_39
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:31.277453+00:00
-- url     : https://prove2.me/submissions/988516fb-9050-4f12-8b21-96c5cba32e77

import Mathlib
import Definitions.hex_38.hex_9a.Def_NecoaraNG_Compose_Setting

open scoped InnerProductSpace
open NecoaraNG.Compose

theorem solution {n m p : ℕ} (A : NecoaraNG.Chain.E n →L[ℝ] NecoaraNG.Chain.E m) (hA : A ≠ 0) (C : NecoaraNG.Chain.E n →L[ℝ] NecoaraNG.Chain.E p) (d : NecoaraNG.Chain.E p)
    (g : NecoaraNG.Chain.E m → ℝ) (hgdiff : ∀ u, DifferentiableAt ℝ g u) (σg Lg : ℝ) (hσg : 0 < σg)
    (hg : StrongConvexOn Set.univ σg g)
    (hLg : ∀ u v, ‖gradient g u - gradient g v‖ ≤ Lg * ‖u - v‖)
    (xstar : NecoaraNG.Chain.E n) (hxstar : xstar ∈ NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x))) :
    ∀ x1 ∈ NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x)),
      ∀ x2 ∈ NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x)),
        A x1 = A x2 ∧
          gradient (fun z => g (A z)) x1 = gradient (fun z => g (A z)) x2 := by
  intro x1 hx1 x2 hx2
  have himage : A x1 = A x2 := by
    by_contra hne
    have hmid : (1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2 ∈ polyhedron C d := by
      intro i
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith only [hx1.1 i, hx2.1 i]
    have hmin := hx1.2 _ hmid
    simp only [map_add, map_smul] at hmin
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hlt := (hg.strictConvexOn hσg).2 (Set.mem_univ _) (Set.mem_univ _)
      hne hhalf hhalf (by norm_num)
    simp only [smul_eq_mul] at hlt
    linarith only [hmin, hlt, hx2.2 x1 hx1.1]
  refine ⟨himage, ?_⟩
  have hderiv (x : NecoaraNG.Chain.E n) :
      fderiv ℝ (fun z => g (A z)) x = (fderiv ℝ g (A x)).comp A :=
    ((hgdiff (A x)).hasFDerivAt.comp x A.hasFDerivAt).fderiv
  unfold gradient
  rw [hderiv, hderiv, himage]
