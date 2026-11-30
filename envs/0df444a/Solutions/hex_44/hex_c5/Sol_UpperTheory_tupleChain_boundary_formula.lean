-- Prove2me | solution 1 for UpperTheory.tupleChain_boundary_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:16:43.04246+00:00
-- url     : https://prove2.me/submissions/e1aba964-6ae9-407e-8862-873c9de415dd

import Definitions.hex_64.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LeftMultiplication_Lmul
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Definitions.hex_86.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TupleChainBoundaryFormula
import Theorems.hex_44.hex_93.Thm_UpperTheory_V_ZK_bd_toInh
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_88.hex_18.Thm_UpperTheory_V_ZK_hbd_cone
import Theorems.hex_d5.hex_b7.Thm_UpperTheory_V_ZK_hbd_cone_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.ZK.cone_single


section
open UpperTheory.V.ZK UpperTheory.V.ZK.PM
private theorem hbd_eq (A : Type) [CommRing A] (G : Type) [Group G] :
    ∀ (m : ℕ) (z : Ch A G (m + 1)), PM.hbd A G m z = UpperTheory.V.ZK.hbd A G m z
  | 0, z => ch_ext A (fun x => by
      have h := hbd_cone_zero A (x 0) (Finsupp.single (Fin.tail (α := fun _ => G) x) 1)
      rw [cone_single, Fin.cons_self_tail] at h
      rw [h, PM.hbd, Finsupp.linearCombination_single, one_smul]) z
  | m + 1, z => ch_ext A (fun x => by
      have h := hbd_cone A (x 0) m (Finsupp.single (Fin.tail (α := fun _ => G) x) 1)
      rw [cone_single, Fin.cons_self_tail] at h
      rw [h, PM.hbd, Finsupp.linearCombination_single, one_smul, hbd_eq A G m]
      rfl) z
end

set_option autoImplicit false
open UpperTheory.V.ZK UpperTheory.V.ZK.PM
namespace UpperTheory
theorem _root_.solution :
    ∀ (A : Type) [CommRing A] (G : Type) [Group G] (m : ℕ) (z : Ch A G (m + 2)), bd A G m (pr A G (m + 1) z) = pr A G m (PM.hbd A G (m + 1) z) := by
  intro A _ G _ m z
  rw [hbd_eq]
  exact bd_toInh A m z
end UpperTheory
