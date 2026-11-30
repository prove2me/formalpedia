-- Prove2me | solution 1 for GlobalTheory.RealSymplForm.cartan_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:49:53.700752+00:00
-- url     : https://prove2.me/submissions/e0d20074-a81b-49da-98d9-6b17fd237d49

import Mathlib
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_RealSymplForm_cartan_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
open GlobalTheory GlobalTheory.RealSymplForm
open scoped ComplexOrder MatrixOrder
variable {k m n : ℕ}
namespace GlobalTheory.RealSymplForm
theorem _root_.solution {G s : Matrix (Fin k) (Fin k) ℂ} (h : IsCartanInv G s) : Gᴴ = G := by
  have h1 : (G * s)ᴴ = G * s := h.2.2.1
  have h2 : sᴴ * sᴴ = 1 := by rw [← conjTranspose_mul, h.1, conjTranspose_one]
  rw [conjTranspose_mul, ← cartan_swap h] at h1
  calc Gᴴ = sᴴ * (sᴴ * Gᴴ) := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    _ = G := by rw [h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]
end GlobalTheory.RealSymplForm
