-- Prove2me | solution 1 for PositivityTheory.KB.StabilizationIso.isIso_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:39:47.838001+00:00
-- url     : https://prove2.me/submissions/ec258d31-ff15-409c-87aa-4a842580130b

import Definitions.hex_e1.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_KStability
import Definitions.hex_89.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_DedekindSR
import Definitions.hex_39.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_GrpHComp
import Definitions.hex_a5.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_BaseChangeStability_BaseChangeBijective
import Theorems.hex_f7.hex_1a.Thm_PositivityTheory_KB_StabilizationIso_stab_self
import Theorems.hex_e4.hex_41.Thm_PositivityTheory_KB_StabilizationIso_stab_comp
import Theorems.hex_f0.hex_2e.Thm_PositivityTheory_v8_KStability_kStability
import Theorems.hex_8b.hex_ab.Thm_UpperTheory_V_KL_dedekindSR
import Theorems.hex_cb.hex_e2.Thm_UpperTheory_V_KL_grpHComp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StabilizationIso
namespace PositivityTheory.KB.StabilizationIso
theorem _root_.solution (R : Type) [CommRing R] [IsDedekindDomain R] (i n : ℕ) (hn : 2 * i + 4 ≤ n) :
    ∀ (m : ℕ) (h : n ≤ m), IsIso (grpHMap (stab R n m h) i) := by
  intro m h
  induction m, h using Nat.le_induction with
  | base =>
    rw [stab_self, grpHComp.1]
    infer_instance
  | succ m hm ih =>
    rw [stab_comp R hm (Nat.le_succ m), grpHComp.2]
    have := PositivityTheory.v8.KStability.kStability R 2 (dedekindSR R) i m (by omega)
    infer_instance
end PositivityTheory.KB.StabilizationIso
