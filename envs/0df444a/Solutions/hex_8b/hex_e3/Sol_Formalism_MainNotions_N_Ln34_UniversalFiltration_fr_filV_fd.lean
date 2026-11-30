-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.fr_filV_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:39.286997+00:00
-- url     : https://prove2.me/submissions/7e7bf80f-85f4-4eba-8bfc-978eaca33685

import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_fe.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrMultVOfNotJump
import Theorems.hex_f1.hex_36.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_filV_anti
import Theorems.hex_64.hex_b9.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_filV_exh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.Ln34.UniversalFiltration
theorem _root_.solution (U : Submodule LL (V ⊗[Qp] BdR)) [FiniteDimensional LL ↥U] :
    ∃ a : ℤ, U ≤ FilV PD (LL := LL) (V := V) a := by
  classical
  have hfin : ∀ s : Finset (V ⊗[Qp] BdR), ∃ a : ℤ, ∀ x ∈ s, x ∈ FilV PD (LL := LL) (V := V) a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert y s hy ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := fr_filV_exh PD (LL := LL) y
      refine ⟨min a b, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact fr_filV_anti PD (min_le_right a b) hb
      · exact fr_filV_anti PD (min_le_left a b) (ha x hx)
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional U).2 inferInstance
  obtain ⟨a, ha⟩ := hfin s
  exact ⟨a, hs ▸ Submodule.span_le.2 fun x hx => ha x hx⟩
end Formalism.MainNotions.N.Ln34.UniversalFiltration
