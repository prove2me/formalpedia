-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.stabAut_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:11:01.575003+00:00
-- url     : https://prove2.me/submissions/b8161163-c27b-40f3-87ee-361c46289dc4

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_2e.hex_22.Thm_GlobalTheory_Mem_Col2_stepY_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (b : β) (p : (stepY ST y β Λ Θ pref).D b) : Function.Injective (stabAut y β Λ Θ pref b p) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  exact Subtype.ext (stepY_eq_one y β Λ Θ pref b g.1 p g.2 (Subtype.ext (congrArg (fun a : autO p.1.1.deco.1.N => a.1) hg)))
end GlobalTheory.Mem.Col2
