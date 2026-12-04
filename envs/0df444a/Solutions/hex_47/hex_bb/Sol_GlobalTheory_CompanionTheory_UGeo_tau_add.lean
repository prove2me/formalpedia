-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.tau_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:19:12.839668+00:00
-- url     : https://prove2.me/submissions/741b1915-6a1d-4820-bf29-f6477a40b143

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
import Theorems.hex_d6.hex_1c.Thm_GlobalTheory_CompanionTheory_UGeo_prod_pos
import Theorems.hex_82.hex_ca.Thm_GlobalTheory_CompanionTheory_UGeo_hs_line_Pm
import Theorems.hex_2c.hex_b4.Thm_GlobalTheory_CompanionTheory_UGeo_hs_line_Pz
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
theorem _root_.solution (hA : IsGrad ε A) (x : S7.UJ ε) (t : ℝ) :
    tauG A (S7.toM x * aT A t) = tauG A (S7.toM x) + t := by
  unfold tauG
  rw [hs_line_Pm hA, hs_line_Pz hA, mul_assoc, Real.log_mul (by positivity) (prod_pos hA x).ne', Real.log_pow,
    Real.log_exp]
  push_cast
  ring
end GlobalTheory.CompanionTheory.UGeo
