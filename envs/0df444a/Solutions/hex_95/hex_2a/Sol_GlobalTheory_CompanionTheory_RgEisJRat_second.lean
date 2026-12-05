-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisJRat.second
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:03.761356+00:00
-- url     : https://prove2.me/submissions/aa69a4bb-1599-4497-bd4f-a9e6f756d60d

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_9a.hex_1e.Thm_GlobalTheory_CompanionTheory_RgEisJRat_det_dg
import Theorems.hex_b3.hex_ca.Thm_GlobalTheory_CompanionTheory_RgEisJRat_dg_map
import Theorems.hex_04.hex_85.Thm_GlobalTheory_CompanionTheory_RgEisJRat_dg_mem_stab
import Theorems.hex_89.hex_15.Thm_GlobalTheory_CompanionTheory_RgEisJRat_mem_cover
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
theorem solution (A : Ad E R) (ν : 𝔸[F] →+* R) (i : ι) (hi : ∀ x, x = i) (g : GL (ι ⊕ ι) 𝔸[F])
    (hg : g ∈ (adStd F).ratGL (ι ⊕ ι)) :
    ∃ γ ∈ cΓ A ν ι, g * (prj A ν ι γ)⁻¹ ∈ stab 𝔸[F] ({Sum.inl i} : Set (ι ⊕ ι)) := by
  obtain ⟨g₀, rfl⟩ := hg
  let hF : GL (ι ⊕ ι) F := (dg ι (Matrix.GeneralLinearGroup.det g₀))⁻¹ * g₀
  let h : GL (ι ⊕ ι) 𝔸[F] := Matrix.GeneralLinearGroup.map (algebraMap F 𝔸[F]) hF
  have hF1 : Matrix.GeneralLinearGroup.det hF = 1 := by
    simp only [hF, map_mul, map_inv, det_dg i hi, inv_mul_cancel]
  have hdet : Matrix.GeneralLinearGroup.det h = 1 := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    have : algebraMap F 𝔸[F] (hF : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det = 1 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, hF1, Units.val_one, map_one]
    rw [← this, RingHom.map_det]
    rfl
  have hc : ((1 : Rˣ), h) ∈ cover A ν ι := by
    rw [mem_cover]
    simp [hdet]
  refine ⟨⟨(1, h), hc⟩, Subgroup.mem_subgroupOf.2 ⟨one_mem _, ⟨hF, rfl⟩⟩, ?_⟩
  have : Matrix.GeneralLinearGroup.map (adStd F).i g₀ * (prj A ν ι ⟨(1, h), hc⟩)⁻¹ =
      dg ι (Units.map (algebraMap F 𝔸[F]).toMonoidHom (Matrix.GeneralLinearGroup.det g₀)) := by
    rw [← dg_map]
    show Matrix.GeneralLinearGroup.map (algebraMap F 𝔸[F]) g₀ *
      (Matrix.GeneralLinearGroup.map (algebraMap F 𝔸[F]) hF)⁻¹ = _
    rw [← map_inv, ← map_mul]
    congr 1
    simp [hF]
  rw [this]
  exact dg_mem_stab _ i
