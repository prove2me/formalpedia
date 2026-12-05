-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisJRat.sub_rat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:41:13.725937+00:00
-- url     : https://prove2.me/submissions/f21690f4-94ec-4070-863b-7acca082256d

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_b3.hex_ca.Thm_GlobalTheory_CompanionTheory_RgEisJRat_dg_map
import Theorems.hex_1e.hex_ae.Thm_GlobalTheory_CompanionTheory_RgEisJRat_map_map_rat
import Theorems.hex_91.hex_1a.Thm_GlobalTheory_CompanionTheory_RgEisJRat_map_scalar_val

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
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution {ε : ℤˣ} (A : Ad E R) (ν : 𝔸[F] →+* R)
    (hrat : ∀ y : F, ν (algebraMap F 𝔸[F] y) = A.i (algebraMap F E y)) (δ : Eˣ)
    (j : cover A ν ι →* A.U ε ι) (hj : IsJ δ j) (x : cover A ν ι) (hx : x ∈ cΓ A ν ι) :
    j x ∈ A.uΓ ε ι := by
  obtain ⟨⟨e, he⟩, ⟨h₀, hh⟩⟩ := Subgroup.mem_subgroupOf.1 hx
  refine Subgroup.mem_subgroupOf.2 ⟨Matrix.GeneralLinearGroup.scalar (ι ⊕ ι) e *
    ((dg ι δ)⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) h₀ * dg ι δ), ?_⟩
  apply Units.ext
  rw [hj x]
  have hh' : x.1.2 = Matrix.GeneralLinearGroup.map (algebraMap F 𝔸[F]) h₀ := hh.symm
  rw [hh', ← he, map_mul, Units.val_mul, map_scalar_val, Matrix.smul_mul, Matrix.one_mul, map_mul, map_mul, map_inv,
    dg_map, map_map_rat A ν hrat]
  rfl
