-- Prove2me | solution 1 for Formalism.L2.Col.chiSym_eq_symHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:48.563632+00:00
-- url     : https://prove2.me/submissions/b7b10d0f-5449-4f58-8491-d326ac97729a

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Theorems.hex_e0.hex_45.Thm_Formalism_L2_Col_sym_sum_split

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
theorem _root_.solution (ψ : AddChar κ K) (r k rS : ℕ) (M : ↥(HPsym κ r k rS)) (hM : M.1 ∈ Formalism.L2.DIV.unipSym κ r rS k) :
    ((chiSym ψ r k rS M : Kˣ) : K) = ((Formalism.L2.DIV.addCharHom ψ (Formalism.L2.DIV.symHom κ r rS k) ⟨M.1, hM⟩ : Kˣ) : K) := by
  show ψ (supSum r (SPsym r k rS) (M.1 : Matrix (Fin r) (Fin r) κ)) * ψ (offSum k rS (M.1 : Matrix (Fin r) (Fin r) κ)) =
    ψ (Formalism.L2.DIV.edgeSum (Formalism.L2.DIV.symEdge rS k) M.1)
  rw [← AddChar.map_add_eq_mul, sym_sum_split]
end Formalism.L2.Col
