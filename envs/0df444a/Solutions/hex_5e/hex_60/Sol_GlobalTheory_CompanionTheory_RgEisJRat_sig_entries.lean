-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisJRat.sig_entries
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:56:51.975332+00:00
-- url     : https://prove2.me/submissions/616d8fcb-db2a-499f-af07-01448f9ec0b6

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_17.hex_70.Thm_GlobalTheory_CompanionTheory_RgEisJRat_conj_apply
import Theorems.hex_65.hex_07.Thm_GlobalTheory_CompanionTheory_RgEisJRat_det_two
import Theorems.hex_17.hex_3b.Thm_GlobalTheory_CompanionTheory_RgEisJRat_ring_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {E R : Type} [Field E] [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (A : Ad E R) (ε : ℤˣ) (t : Rˣ) (ht : A.σ t = -(((ε : ℤ) : R) * t)) (i : ι)
    (hi : ∀ x, x = i) (g : GL (ι ⊕ ι) R) (hg : g ∈ A.uSub ε ι) (m n : ι ⊕ ι) :
    ((Matrix.GeneralLinearGroup.det g : Rˣ) : R) *
      A.σ (((dg ι t * g * (dg ι t)⁻¹ : GL (ι ⊕ ι) R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R) m n) =
      ((dg ι t * g * (dg ι t)⁻¹ : GL (ι ⊕ ι) R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R) m n := by
  haveI : Unique ι := ⟨⟨i⟩, hi⟩
  have hd : (default : ι) = i := hi _
  have hg' : (g : Matrix (ι ⊕ ι) (ι ⊕ ι) R)ᵀ * Ad.J R ε ι * (g : Matrix (ι ⊕ ι) (ι ⊕ ι) R).map A.σ = Ad.J R ε ι := hg
  rw [conj_apply, Matrix.GeneralLinearGroup.val_det_apply, det_two i hi]
  set M : Matrix (ι ⊕ ι) (ι ⊕ ι) R := (g : Matrix (ι ⊕ ι) (ι ⊕ ι) R) with hM
  set e : R := ((ε : ℤ) : R) with he'
  have he : e * e = 1 := by
    rw [he', ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have entry : ∀ a b, (Mᵀ * Ad.J R ε ι * M.map A.σ) a b = Ad.J R ε ι a b := fun a b => by rw [hg']
  have h1 := entry (Sum.inl i) (Sum.inl i)
  have h2 := entry (Sum.inl i) (Sum.inr i)
  have h3 := entry (Sum.inr i) (Sum.inl i)
  have h4 := entry (Sum.inr i) (Sum.inr i)
  have hone : (1 : Matrix ι ι R) i default = 1 := by rw [hd, Matrix.one_apply_eq]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Ad.J, hd, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
    Matrix.map_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_zero, mul_one,
    zero_add, add_zero, zero_mul, ← he', hone] at h1 h2 h3 h4
  set T : R := ((t⁻¹ : Rˣ) : R) with hTd
  have hT : (t : R) * T = 1 := Units.mul_inv t
  have hs : -(e * (t : R)) * A.σ T = 1 := by rw [← ht, ← map_mul, hT, map_one]
  have hσT : A.σ T = -(e * T) := by
    linear_combination (-(e * T)) * hs - A.σ T * he - (e * e * A.σ T) * hT
  obtain ⟨c1, c2, c3, c4⟩ := ring_id _ _ _ _ _ _ _ _ e (t : R) T he h1 h2 h3 h4
  rcases m with a | a <;> rcases n with b | b <;> rw [hi a, hi b] <;>
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, mul_one, map_mul, ht, hσT]
  · exact c1
  · exact c2
  · exact c3
  · exact c4
