-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiCusp.isCuspidal_comp_ti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:48.567137+00:00
-- url     : https://prove2.me/submissions/42a58faf-2be8-4f9d-a276-4c73db2d76f9

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_75.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInv
import Theorems.hex_b4.hex_a8.Thm_GlobalTheory_CompanionTheory_TiCusp_constantTerm_ti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiCusp
variable {r s : ℕ} {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.TiCusp
theorem _root_.solution :
    ∀ φ : G3 → ℂ, IsLeftInvariant φ → IsCuspidal φ → IsCuspidal (fun g : G3 => φ (ti g)) := by
  intro φ hφ hc r hr hr3 g
  rw [constantTerm_ti hφ (s := 3 - r) (by omega)]
  exact hc (3 - r) (by omega) (by omega) _
end GlobalTheory.CompanionTheory.TiCusp
