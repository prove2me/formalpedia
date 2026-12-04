-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.line_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:11:12.413768+00:00
-- url     : https://prove2.me/submissions/9ef31510-e042-45d5-b782-7c634f039e0d

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_f1.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IwasawaParabolicCompactFactorizationStatement
import Definitions.hex_59.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompactStatement
import Definitions.hex_f0.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBoundStatement
import Definitions.hex_2a.hex_71.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsGradedMatrixEigenBoundStatement
import Definitions.hex_da.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InverseGramEigenvaluesSumHsStatement
import Definitions.hex_ad.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EigenvalueGapExistsStatement
import Definitions.hex_83.hex_0a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteNetOfGradedProjectionsStatement
import Definitions.hex_b1.hex_f8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GeometricStatement
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2d.hex_2f.Thm_GlobalTheory_CompanionTheory_GradLine_aLine_mem
import Theorems.hex_79.hex_ce.Thm_GlobalTheory_CompanionTheory_PSubFlag_psubEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Pointwise
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs
namespace GlobalTheory.CompanionTheory.UGeo
theorem _root_.solution (hA : IsGrad ε A) (x : PSub ε A) (t : ℝ) :
    ∃ y : PSub ε A, S7.toM (y : S7.UJ ε) = S7.toM (x : S7.UJ ε) * aT A t := by
  have h1N : (1 : Formalism.REAL.UJ ε) ∈ GlobalTheory.FlagMeas.flagN ε (CompanionTheory.RgExh.Dec.N.S.W A) := by
    refine ⟨fun i y _ => ?_, fun y _ => ?_⟩ <;>
      · rw [GlobalTheory.FlagLeviGroup.uMat_one, Matrix.one_mulVec, sub_self]
        exact Submodule.zero_mem _
  let a : Formalism.REAL.UJ ε := GlobalTheory.CompanionTheory.GradLine.aLine hA t
  have ha0 : a ∈ PSub ε A := (psubEq n ε A hA a).2 ⟨1, h1N, a, GlobalTheory.CompanionTheory.GradLine.aLine_mem hA t, (one_mul _).symm⟩
  let a' : S7.UJ ε := a
  have ha : a' ∈ PSub ε A := ha0
  have hm : S7.toM a' = aT A t := rfl
  refine ⟨⟨(x : S7.UJ ε) * a', (PSub ε A).mul_mem x.2 ha⟩, ?_⟩
  show S7.toM (x : S7.UJ ε) * S7.toM a' = _
  rw [hm]
end GlobalTheory.CompanionTheory.UGeo
