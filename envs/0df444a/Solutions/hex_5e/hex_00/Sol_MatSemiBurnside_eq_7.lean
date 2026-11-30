-- Prove2me | solution 1 for MatSemiBurnside.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T15:10:24.527882+00:00
-- url     : https://prove2.me/submissions/807f7538-f018-4a13-92cf-c247af33ba90

import Definitions.hex_3c.hex_be.Def_MatSemiBurnside_rowKer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
namespace MatSemiBurnside

/-- **Eq. (7).** Guttenberg, Lhote, Shirmohammadi, Worrell, *Burnside Problems for Matrix Semigroup Quotients
with Applications to Border Complexity*, STOC 2027 submission (held version, sha256 1bc61d4e…), Appendix A, eq. (7), p.29: "For rank-r matrices a, b, restriction of b to im(a)
gives rank(ab) = r − dim(im(a) ∩ ker(b))."

**Formalization Note.** Kernels and images are those of the row action `x ↦ xa`. The subtraction is
in ℕ; `im(a) ∩ ker(b)` is a subspace of `im(a)`, of dimension at most r, so it is never truncated. -/
theorem _root_.solution {d : ℕ} (hd : 0 < d) (r : ℕ) (a b : Matrix (Fin d) (Fin d) ℚ) (ha : a.rank = r) (hb : b.rank = r) :
    (a * b).rank = r - Module.finrank ℚ ↥(rowIm a ⊓ rowKer b) := by
  let A := Matrix.vecMulLinear a
  let B := Matrix.vecMulLinear b
  let f := B.domRestrict (LinearMap.range A)
  have hrank (M : Matrix (Fin d) (Fin d) ℚ) :
      M.rank = Module.finrank ℚ (LinearMap.range (Matrix.vecMulLinear M)) := by
    rw [← Matrix.rank_transpose M, Matrix.rank, Matrix.mulVecLin_transpose]
  have hab : Matrix.vecMulLinear (a * b) = B.comp A := by
    apply LinearMap.ext
    intro x
    exact (Matrix.vecMul_vecMul x a b).symm
  have hrange : LinearMap.range f = LinearMap.range (Matrix.vecMulLinear (a * b)) := by
    rw [hab]
    change LinearMap.range (B.comp (LinearMap.range A).subtype) = LinearMap.range (B.comp A)
    simp only [LinearMap.range_comp, Submodule.range_subtype]
  have hk : (LinearMap.ker f).map (LinearMap.range A).subtype = rowIm a ⊓ rowKer b := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxA, hxB⟩
      exact ⟨⟨x, hxA⟩, hxB, rfl⟩
  have hdK : Module.finrank ℚ (LinearMap.ker f) = Module.finrank ℚ ↥(rowIm a ⊓ rowKer b) := by
    rw [← hk, Submodule.finrank_map_subtype_eq]
  have hdim := f.finrank_range_add_finrank_ker
  change Module.finrank ℚ (LinearMap.range f) + Module.finrank ℚ (LinearMap.ker f) =
    Module.finrank ℚ (LinearMap.range (Matrix.vecMulLinear a)) at hdim
  rw [hrange, ← hrank (a * b), hdK, ← hrank a, ha] at hdim
  omega


end MatSemiBurnside
