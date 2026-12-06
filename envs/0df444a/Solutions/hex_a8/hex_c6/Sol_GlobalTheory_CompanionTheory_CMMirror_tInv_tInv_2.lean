-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CMMirror.tInv_tInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:45:47.822482+00:00
-- url     : https://prove2.me/submissions/65cc8bf4-bd4a-4f3c-8575-c20508e42092

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_d6.hex_ed.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_coe
import Theorems.hex_2b.hex_be.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_inv_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {R R' : Type} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.CMMirror
theorem _root_.solution (g : GL ι R) : tInv (tInv g) = g := by
  ext r c
  rw [tInv_coe, tInv_inv_coe, Matrix.transpose_transpose]
end GlobalTheory.CompanionTheory.CMMirror
