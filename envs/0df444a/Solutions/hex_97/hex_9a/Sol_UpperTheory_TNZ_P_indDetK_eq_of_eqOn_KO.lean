-- Prove2me | solution 1 for UpperTheory.TNZ.P_indDetK.eq_of_eqOn_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:23.351135+00:00
-- url     : https://prove2.me/submissions/a2e901f2-dfb7-44c3-8fdd-aa044aa5496a

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_52.hex_ab.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PIndDetK
import Theorems.hex_f4.hex_90.Thm_GlobalTheory_SmGL_MultiIrr_exists_parab_mul
import Theorems.hex_69.hex_68.Thm_GlobalTheory_SmGL_parInd_law


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.P_indDetK
namespace UpperTheory.TNZ.P_indDetK
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {s n : ℕ} (d : Fin s → ℕ) (hd : ∑ a, d a = n) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W) (F F' : IndSp (stdBlocks d hd) ρ)
    (h : ∀ κ ∈ KO k (Fin n), F.1.1 κ = F'.1.1 κ) : F = F' := by
  have hfun : F.1.1 = F'.1.1 := by
    funext x
    obtain ⟨p, w, hw, rfl⟩ :=
      GlobalTheory.SmGL.MultiIrr.exists_parab_mul (GlobalTheory.SmGL.stdBlocks d hd) x
    rw [GlobalTheory.SmGL.parInd_law, GlobalTheory.SmGL.parInd_law,
      h w hw]
  exact Subtype.ext (Subtype.ext hfun)
end UpperTheory.TNZ.P_indDetK
