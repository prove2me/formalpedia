-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.stepY_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:29:16.530089+00:00
-- url     : https://prove2.me/submissions/052e8275-ba1c-470a-b6c6-9ae49c521ffb

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_2e.hex_22.Thm_GlobalTheory_Mem_Col2_stepY_eq_one
import Theorems.hex_34.hex_6a.Thm_Formalism_L2_Col_DecoSet_decoration_stabilizer_trivial_unipotent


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
theorem _root_.solution (hX : X.Ok) {Pr : Primes X} (hPr : Pr.Ok) (i : Fin 2) (w : SG) (hw : w.1 ∈ Pr.vG i)
    (hbig : 2 * X.f * n < Pr.g i - 1)
    (hu : ∀ b, ∀ k ∈ (Λ b w).H, IsNilpotent ((k : Matrix (Fin n) (Fin n) (𝓞 X.E ⧸ w.1.asIdeal)) - 1)) :
    (stepY ST y β Λ Θ pref).Free := by
  intro b g p h
  have h2 : ((g.1, g.2.1.1) : UF X.E n × GLG X.E n SG) • p.1.1.deco = p.1.1.deco := congrArg (fun q => q.1.1.deco) h
  have h3 := DecoSet.decoration_stabilizer_trivial_unipotent hX hPr _ h2 i w hw hbig (hu b _ (g.2.1.2 w (Set.mem_univ w)))
  exact stepY_eq_one y β Λ Θ pref b g p h (congrArg Prod.fst h3)
end GlobalTheory.Mem.Col2
