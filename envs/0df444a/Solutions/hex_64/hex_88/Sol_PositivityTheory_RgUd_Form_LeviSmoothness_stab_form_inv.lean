-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.stab.form_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:57:27.368295+00:00
-- url     : https://prove2.me/submissions/694068c9-6803-4980-8617-e7908951043f

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_d7.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_MirabolicVectors_ContinuousMulVec
import Definitions.hex_7d.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCosetRepsOpenInCompactStatement
import Definitions.hex_66.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardCosetRepsEqRelIndexStatement
import Definitions.hex_cd.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCharacterSeparatingLatticeStatement
import Mathlib
import Definitions.hex_7a.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_AnnAnti
import Theorems.hex_20.hex_fa.Thm_GlobalTheory_BZMir_glEmb_mem_Mir
import Theorems.hex_99.hex_2c.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_blkAt_glEmb
import Theorems.hex_ed.hex_5f.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_det_glEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.stab
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.stab
theorem _root_.solution (hB : Lv ψ h π s B) (g : GL (Fin (m + 1)) k) (hg : nabs k (Matrix.GeneralLinearGroup.det g) = 1)
    (a b : V) : B (π (blkAt k (m + 1) N (by omega) g) a) (π (blkAt k (m + 1) N (by omega) g) b) = B a b := by
  have e := hB.mir (glEmb k (m + 1) g) (glEmb_mem_Mir k (m + 1) g) a b
  rw [ColumnElementGluing.blkAt_glEmb h g, ColumnElementGluing.det_glEmb, hg, Real.one_rpow, Complex.ofReal_one, one_mul] at e
  exact e
end PositivityTheory.RgUd.Form.LeviSmoothness.stab
