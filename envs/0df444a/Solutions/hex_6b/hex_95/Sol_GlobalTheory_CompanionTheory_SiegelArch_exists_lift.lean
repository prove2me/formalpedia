-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelArch.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:02:49.538417+00:00
-- url     : https://prove2.me/submissions/fdf8f529-5388-4e14-8ac6-3d329aee10ab

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_8b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdaptedMajorant
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqDiagonalOfUpperTriangularOfUnitary
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Theorems.hex_37.hex_93.Thm_GlobalTheory_CompanionTheory_SiegelArch_cT_conj
import Theorems.hex_38.hex_cd.Thm_GlobalTheory_CompanionTheory_SiegelArch_det_map_ne
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} {w : InfinitePlace F}
theorem solution (hcm : IsCMExt F E σ) (hdet : J.det ≠ 0) (τ : EmbOver E w) {m : Matrix (Fin n) (Fin n) ℂ}
    (hm : mᴴ * J.map τ.1 * m = J.map τ.1) : ∃ y : GArch σ J w, archMat σ J τ y = m := by
  have hJ := det_map_ne J hdet τ.1
  have hd : m.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hm
    rw [Matrix.det_mul, h0, mul_zero] at h
    exact hJ h.symm
  let u : GL (Fin n) ℂ := Matrix.nonsingInvUnit m (isUnit_iff_ne_zero.2 hd)
  have hu : u ∈ Formalism.UG.UJ (starRingEnd ℂ) (J.map τ.1) := by
    change cT (starRingEnd ℂ) m * J.map τ.1 * m = J.map τ.1
    rw [cT_conj]
    exact hm
  refine ⟨(archEquiv J hcm τ).symm ⟨u, hu⟩, ?_⟩
  rw [GlobalTheory.Orb.archMat_eq_archEquiv J hcm, MulEquiv.apply_symm_apply]
  rfl
