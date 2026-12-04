-- Prove2me | solution 1 for GlobalTheory.Pst.Dpst_resTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:50:48.985297+00:00
-- url     : https://prove2.me/submissions/21f4f5dd-e0a1-4413-a9a4-ae65e091fb17

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
  (V : Type) [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable {LL V}
variable {K : FinExt l} (ρ : Representation LL ↥(GK K) V)
namespace GlobalTheory.Pst
theorem _root_.solution {K' : FinExt l} (h : K.1 ≤ K'.1) : Dpst P (resTo ρ h) = Dpst P ρ := by
  ext x
  rw [mem_Dpst, mem_Dpst]
  constructor
  · rintro ⟨K₁, hx⟩
    exact ⟨supExt K' K₁, fun g hg => hx ⟨g, GK_le (K' := supExt K' K₁) le_sup_left hg⟩
      (GK_le (K' := supExt K' K₁) le_sup_right hg)⟩
  · rintro ⟨K₁, hx⟩
    exact ⟨K₁, fun g hg => hx ⟨g, GK_le h g.2⟩ hg⟩
end GlobalTheory.Pst
