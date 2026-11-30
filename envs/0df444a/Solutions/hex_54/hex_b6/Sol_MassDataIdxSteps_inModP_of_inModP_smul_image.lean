-- Prove2me | solution 1 for MassDataIdxSteps.inModP_of_inModP_smul_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:22.958899+00:00
-- url     : https://prove2.me/submissions/d09cf731-8da9-4619-ace5-50e3d206e38c

import Definitions.hex_be.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGOthNotDvd
import Definitions.hex_f0.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAInModPSplit
import Theorems.hex_32.hex_b0.Thm_MassDataIdxSteps_imA_OEp_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) (m : ℕ) (S : Set (Fin X.B.I.n → Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E))
    {t : Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E} (ht : t ∈ OEp X p)
    {y : Fin X.B.I.n → Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E} (h : InModP X p m ((fun s => t • s) '' S) y) :
    InModP X p m S y := by
  unfold InModP at h ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
  refine Submodule.add_mem_sup ?_ hb
  have hle : Submodule.span (p.1.adicCompletionIntegers X.B.I.F)
        {w | ∃ t' ∈ OEp X p, ∃ s ∈ (fun s => t • s) '' S, w = t' • s} ≤
      Submodule.span (p.1.adicCompletionIntegers X.B.I.F) {w | ∃ t' ∈ OEp X p, ∃ s ∈ S, w = t' • s} := by
    apply Submodule.span_mono
    rintro w ⟨t', ht', _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨t' * t, imA_OEp_mul X p ht' ht, s, hs, (mul_smul t' t s).symm⟩
  exact hle ha
end MassDataIdxSteps
