-- Prove2me | solution 1 for GlobalTheory.FlagZ.smoothOfRelativeDimension_str_of_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:13.951028+00:00
-- url     : https://prove2.me/submissions/4664df8f-4e55-457c-8ccd-9228840b5530

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_1e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersionStatement
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCellStatement
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Theorems.hex_99.hex_36.Thm_GlobalTheory_Adelic_isStandardSmooth_mvPolynomial
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
namespace GlobalTheory.FlagZ
theorem _root_.solution (ho : ∀ w, IsOpenImmersion (cell a l w))
    (hc : ∀ x : Part a l, ∃ w, x ∈ Set.range (cell a l w)) :
    SmoothOfRelativeDimension (Nat.card (CellVar a l)) (str a l) := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := @SmoothOfRelativeDimension.{0} (Nat.card (CellVar a l)))
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (Nat.card (CellVar a l))))
  let 𝒰 : (Part a l).OpenCover := Scheme.Cover.mkOfCovers (ι → Equiv.Perm (Fin N))
    (fun _ => Sp (MvPolynomial (CellVar a l) ℤ)) (cell a l) hc ho
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{0} (Nat.card (CellVar a l))) 𝒰
    fun (w : ι → Equiv.Perm (Fin N)) => ?_
  change SmoothOfRelativeDimension _ (cell a l w ≫ _)
  rw [toZ_ext (cell a l w ≫ _) (Spec.map (CommRingCat.ofHom (algebraMap ℤ (MvPolynomial (CellVar a l) ℤ))))]
  refine (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card (CellVar a l)))).2 ?_
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2
    (Adelic.isStandardSmooth_mvPolynomial ℤ (CellVar a l))
end GlobalTheory.FlagZ
