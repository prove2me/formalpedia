-- Prove2me | solution 1 for GlobalTheory.T.stabilizer_lattice_iff_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:45:28.438438+00:00
-- url     : https://prove2.me/submissions/a28bbb5d-3a2f-4e22-a45e-d5206cf9337d

import Mathlib
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHat
import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_f3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHatStatement
import Theorems.hex_15.hex_4d.Thm_GlobalTheory_KMStab_isKM_one_iff_stabHat_of_isSA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (L : Set (Fin r → E)) (k : Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)), IsSA G k →
    (IsKM (IsCMField.complexConj E) G L 1 k ↔ GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E) L k) := by
  first | exact @GlobalTheory.KMStab.isKM_one_iff_stabHat_of_isSA | exact GlobalTheory.KMStab.isKM_one_iff_stabHat_of_isSA | (intros; apply GlobalTheory.KMStab.isKM_one_iff_stabHat_of_isSA <;> assumption)
end _root_.GlobalTheory.T
