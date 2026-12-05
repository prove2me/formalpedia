-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.basis_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:22.139666+00:00
-- url     : https://prove2.me/submissions/e6f60fe5-bc04-461e-bb64-dcb0ac99777e

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Theorems.hex_92.hex_45.Thm_GlobalTheory_Mem_LiftForms_span_range_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (μ : D.what₂.Tup) (j : ℕ) {n : ℕ} (e : (Fin n → D.what₂.LL) ≃ₗ[D.what₂.LL] D.what₂.MtL μ j) :
    (LinearIndependent ℂ fun k => ((D.what₂.jMt μ j).comp e.toLinearMap) (Pi.single k 1)) ∧
      Submodule.span ℂ (Set.range fun k => ((D.what₂.jMt μ j).comp e.toLinearMap) (Pi.single k 1)) = ⊤ := by
  obtain ⟨hli, hsp⟩ := D.what₂.jMt_basis μ j (Module.Free.chooseBasis _ _)
  have := hli.finite
  have := Fintype.ofFinite (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL μ j))
  have hspan : Submodule.span ℂ (Set.range fun k => ((D.what₂.jMt μ j).comp e.toLinearMap) (Pi.single k 1)) = ⊤ := by
    have h1 := span_range_mulVec ((D.what₂.jMt μ j).comp e.toLinearMap) (1 : Matrix (Fin n) (Fin n) D.what₂.LL)
    simp only [Matrix.one_mulVec] at h1
    rw [← h1, eq_top_iff, ← hsp]
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    refine ⟨e.symm (Module.Free.chooseBasis _ _ k), ⟨_, rfl⟩, ?_⟩
    simp
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_, hspan⟩
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge),
    ← Module.finrank_eq_card_basis (Module.Free.chooseBasis D.what₂.LL (D.what₂.MtL μ j)), ← e.finrank_eq]
  simp
