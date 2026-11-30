-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Rodier.LeviPart.whit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:37:25.18513+00:00
-- url     : https://prove2.me/submissions/81a11a0c-f73d-4c69-adb5-bccda1f322fd

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_40.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellLeviUnipotentConjugation
import Theorems.hex_25.hex_a5.Thm_GlobalTheory_CompanionTheory_Rodier_LeviPart_sum_superdiag
import Theorems.hex_4d.hex_5b.Thm_GlobalTheory_CompanionTheory_Rodier_LeviPart_ent_same
import Theorems.hex_bd.hex_92.Thm_GlobalTheory_CompanionTheory_Rodier_LeviPart_ent_ne
import Theorems.hex_35.hex_97.Thm_GlobalTheory_CompanionTheory_Rodier_LeviPart_addChar_sum
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.LeviPart
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N)
variable {d hd}
variable {A : GL (Fin N) k} {m : Levi k fun a => Fin (d a)}
namespace GlobalTheory.CompanionTheory.Rodier.LeviPart
theorem _root_.solution (ψ : AddChar k Circle) (hA : A ∈ unipB k (Fin N)) (hm' : m ∈ unipM k d)
    (hm : pm k (wOpen d hd) * A * (pm k (wOpen d hd))⁻¹ = leviEmb k (stdBlocks d hd) m) :
    whitChar ψ N ⟨A, hA⟩ = whitM d ψ ⟨m, hm'⟩ := by
  show Circle.toUnits (ψ _) = ∏ a : Fin h, Circle.toUnits (ψ _)
  rw [← map_prod, ← addChar_sum]
  refine congrArg _ (congrArg _ ?_)
  refine (sum_superdiag d hd (fun p q => (A : Matrix (Fin N) (Fin N) k) p q) (ent_ne hm)).trans ?_
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => (ent_same hm b p.1 p.2).symm
end GlobalTheory.CompanionTheory.Rodier.LeviPart
