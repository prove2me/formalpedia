-- Prove2me | solution 1 for Formalism.L2.Col.chiSymF_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:43:18.305927+00:00
-- url     : https://prove2.me/submissions/62d1b142-174d-4468-9258-600c752f5904

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Theorems.hex_5e.hex_7f.Thm_Formalism_L2_Col_HPsym_eq_unipSym
import Theorems.hex_64.hex_42.Thm_Formalism_L2_Col_chiSym_eq_symHom
import Theorems.hex_96.hex_45.Thm_Formalism_L2_Col_symEdge_symPerm_iff
import Theorems.hex_ba.hex_64.Thm_Formalism_L2_Col_chiSymF_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution {n k rS : ℕ} (hn : n = k + 2 * rS + 1) (ψ : AddChar κ K) (M : ↥(HPsymF κ n k rS)) :
    ((chiSymF ψ n k rS M : Kˣ) : K) = ψ (supSum n (SPsymF n k) (M.1 : Matrix (Fin n) (Fin n) κ)) := by
  have hM : toSymOrd κ n k rS M.1 ∈ Formalism.L2.DIV.unipSym κ n rS k := by
    have := M.2
    rw [mem_HPsymF, HPsym_eq_unipSym] at this
    exact this
  rw [chiSymF_apply, chiSym_eq_symHom ψ n k rS _ hM]
  show ψ (Formalism.L2.DIV.edgeSum (Formalism.L2.DIV.symEdge rS k) (toSymOrd κ n k rS M.1)) = _
  congr 1
  unfold Formalism.L2.DIV.edgeSum supSum
  rw [← Equiv.sum_comp (symPerm n k rS)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (symPerm n k rS)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toSymOrd_val']
  by_cases hE : Formalism.L2.DIV.symEdge rS k (symPerm n k rS i) (symPerm n k rS j)
  · rw [if_pos hE, if_pos ((symEdge_symPerm_iff hn i j).mp hE)]
  · rw [if_neg hE, if_neg (fun h => hE ((symEdge_symPerm_iff hn i j).mpr h))]
end Formalism.L2.Col
