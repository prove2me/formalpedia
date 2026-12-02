-- Prove2me | solution 1 for UnitaryProducts.PaperProof.width_jumpSegment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:17:21.54708+00:00
-- url     : https://prove2.me/submissions/8fe13e4e-54dd-470b-b2c8-24b4a2bbdff1

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Theorems.hex_d0.hex_a0.Thm_UnitaryProducts_PaperProof_affine_spectral_extrema
public import Theorems.hex_7f.hex_07.Thm_UnitaryProducts_Paper_eigen_interval


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A B : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w s : ℝ}
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w)
    (hs : s ∈ J) (p q : Fin d) :
    |(isHermitian_jumpSegment hA hB s).eigenvalues p -
      (isHermitian_jumpSegment hA hB s).eigenvalues q| ≤ w := by
  letI : NeZero d := ⟨Nat.ne_of_gt ((Nat.zero_le p.val).trans_lt p.isLt)⟩
  have hupperA : sSup (range hA.eigenvalues) ≤ sInf (range hA.eigenvalues) + w := by
    have hne : (range hA.eigenvalues).Nonempty := ⟨_, p, rfl⟩
    apply csSup_le hne
    rintro x ⟨r, rfl⟩
    exact (eigen_interval hA hAw r).2
  have hupperB : sSup (range hB.eigenvalues) ≤ sInf (range hB.eigenvalues) + w := by
    have hne : (range hB.eigenvalues).Nonempty := ⟨_, p, rfl⟩
    apply csSup_le hne
    rintro x ⟨r, rfl⟩
    exact (eigen_interval hB hBw r).2
  have hextrema := affine_spectral_extrema hA hB hs
  have hbounds (r : Fin d) : (isHermitian_jumpSegment hA hB s).eigenvalues r ∈
      Icc ((1 - s) * sInf (range hA.eigenvalues) + s * sInf (range hB.eigenvalues))
        ((1 - s) * (sInf (range hA.eigenvalues) + w) +
          s * (sInf (range hB.eigenvalues) + w)) := by
    constructor
    · exact hextrema.2.trans (csInf_le (finite_range _).bddBelow ⟨r, rfl⟩)
    · exact (le_csSup (finite_range _).bddAbove ⟨r, rfl⟩).trans
        (hextrema.1.trans (add_le_add
          (mul_le_mul_of_nonneg_left hupperA (sub_nonneg.mpr hs.2))
          (mul_le_mul_of_nonneg_left hupperB hs.1)))
  have hp := hbounds p
  have hq := hbounds q
  have hlength : ((1 - s) * (sInf (range hA.eigenvalues) + w) +
      s * (sInf (range hB.eigenvalues) + w)) -
      ((1 - s) * sInf (range hA.eigenvalues) + s * sInf (range hB.eigenvalues)) = w := by ring
  exact (abs_sub_le_of_le_of_le hp.1 hp.2 hq.1 hq.2).trans_eq hlength
end UnitaryProducts.PaperProof
