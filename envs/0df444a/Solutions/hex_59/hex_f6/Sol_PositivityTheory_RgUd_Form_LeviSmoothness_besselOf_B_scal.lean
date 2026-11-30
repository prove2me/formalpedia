-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.besselOf.B_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:42:31.887768+00:00
-- url     : https://prove2.me/submissions/3258c52e-e477-4b13-81d6-e836817e225c

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_86.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterAnnihilatorIntegerLatticeStatement
import Definitions.hex_e9.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsScaledNontrivialCharacterStatement
import Definitions.hex_d6.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_BesselEstimates_ValLtOneOfNabs
import Theorems.hex_16.hex_23.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_besselOf_nabs_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
theorem _root_.solution (hB : Lv ψ h π s B) (z : kˣ) (i : ℕ) (a b : V) :
    B (π (scalAt k (m + 1) N (by omega) (z ^ i)) a) (π (scalAt k (m + 1) N (by omega) (z ^ i)) b) =
      ((nabs k z ^ ((i : ℝ) * (m + 1) * s) : ℝ) : ℂ) * B a b := by
  set g : GL (Fin (m + 1)) k := Units.map (algebraMap k (Matrix (Fin (m + 1)) (Fin (m + 1)) k)).toMonoidHom (z ^ i)
    with hg
  have hmem : glEmb k (m + 1) g ∈ Mir k (m + 1) := glEmb_mem_Mir k (m + 1) g
  have e := hB.mir _ hmem a b
  rw [ColumnElementGluing.blkAt_glEmb h g, ColumnElementGluing.det_glEmb] at e
  have hdet : Matrix.GeneralLinearGroup.det g = (z ^ i) ^ (m + 1) := by
    refine Units.ext ?_
    rw [Matrix.GeneralLinearGroup.val_det_apply, hg, Units.coe_map]
    change (algebraMap k (Matrix (Fin (m + 1)) (Fin (m + 1)) k) ((z ^ i : kˣ) : k)).det = _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    push_cast
    rfl
  rw [hdet, nabs_pow, nabs_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (nabs_pos' k z).le] at e
  show B (π (blkAt k (m + 1) N (by omega) g) a) (π (blkAt k (m + 1) N (by omega) g) b) = _
  rw [e]
  congr 3
  push_cast
  ring
end PositivityTheory.RgUd.Form.LeviSmoothness.besselOf
