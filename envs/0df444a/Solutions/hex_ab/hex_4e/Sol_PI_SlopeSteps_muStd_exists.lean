-- Prove2me | solution 1 for PI.SlopeSteps.muStd_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:28:01.584228+00:00
-- url     : https://prove2.me/submissions/d8d5263d-8a4e-4e4e-8292-851232e8f5bd

import Definitions.hex_ca.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_NablaOperatorBasis
import Definitions.hex_9d.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_Inhabit
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_61.hex_57.Thm_Formalism_L2_DIV_we_nabla_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SlopeSteps
open MvPolynomial Formalism.GradedWeylDivisibility
namespace PI.SlopeSteps
theorem _root_.solution (N : ℕ) (ν : Fin N → ℕ) (hν : Antitone ν) : ∃ μ, PI.MuStd ν μ := by
  have hfg : (weyl ℤ N N le_rfl ν).FG :=
    (Formalism.L2.DIV.we_nabla_fg N N ν).of_le (weylLeDual ℤ N N le_rfl ν hν)
  have : Module.Finite ℤ (weyl ℤ N N le_rfl ν) := Module.Finite.iff_fg.mpr hfg
  let e := (Module.Free.chooseBasis ℤ (weyl ℤ N N le_rfl ν)).reindex (Fintype.equivFin _)
  have hmem : hw ℤ le_rfl ν ∈ weyl ℤ N N le_rfl ν := Submodule.subset_span ⟨[], rfl⟩
  have hne : (⟨hw ℤ le_rfl ν, hmem⟩ : weyl ℤ N N le_rfl ν) ≠ 0 := fun h0 =>
    hwNe ℤ N N le_rfl ν (congrArg Subtype.val h0)
  have : Nontrivial (weyl ℤ N N le_rfl ν) := nontrivial_of_ne _ _ hne
  exact ⟨_, _, e, Fin.pos_iff_nonempty.mpr e.index_nonempty, rfl⟩
end PI.SlopeSteps
