-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__93e770cb0c3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:08.224488+00:00
-- url     : https://prove2.me/submissions/db2d177d-f163-4342-a5ec-3bb5fd4b7e1f

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_e7.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_StableHulls_IsStableHull
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3 PositivityTheory.Rg.BcB.E.E3.asm
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.E.E3.asm
theorem _root_.solution {ι : Type} (f : ι → H E a b → ℂ) (i : ι) (h₂ : ∀ i m₁, ∃ φ : Sm E b, φ.1 = fun x => f i (m₁, x))
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ (slices₂ f))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x y => f i (x, y))) := by
  have hle : Submodule.span ℂ (Set.range fun x y => f i (x, y)) ≤
      (Submodule.span ℂ (slices₂ f)).map (Sm E b).subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨φ, hφ⟩ := h₂ i x
    exact ⟨φ, Submodule.subset_span (show ∃ j m, φ.1 = fun y => f j (m, y) from ⟨i, x, hφ⟩), hφ⟩
  exact Submodule.finiteDimensional_of_le hle
end PositivityTheory.Rg.BcB.E.E3.asm
