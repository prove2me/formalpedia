-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.mv_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:19:28.624501+00:00
-- url     : https://prove2.me/submissions/dceff107-2d4c-4a44-a716-2014237cb244

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_73.hex_9f.Thm_GlobalTheory_Mem_Col2_PtY_mv_spec
import Theorems.hex_2f.hex_43.Thm_Formalism_L2_Col_DecoSet_up_val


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
  (pref : DecoF X.E n ST SG Q → Prop) (T : ℕ)
variable {y}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (p : PtY ST SG Q y) (P : ST) (hP : MoveHyp ST SG P)
    (hT : (T : 𝓞 X.E) ∈ P.1.asIdeal ∧ (T : 𝓞 X.E) ∉ P.1.asIdeal ^ 2) (hQ : ∀ w : Q, w.1 ≠ P.1 ∧ w.1 ≠ conjPrime₂ P.1)
    (hy : y.Off P.1) {x : Sp X.E n} (hx : x ∈ p.1.1.deco.1.N) (hf : p.1.1.deco.1.f P x = 1) :
    (p.mv (p.1.1.deco.up P (T : 𝓞 X.E) x)).1.1.deco.1 = p.1.1.deco.1.up P (T : 𝓞 X.E) x ∧
      (p.mv (p.1.1.deco.up P (T : 𝓞 X.E) x)).1.1.1.2 = p.1.1.1.2 ∧ (p.mv (p.1.1.deco.up P (T : 𝓞 X.E) x)).1.2 = p.1.2 := by
  have e := p.1.1.deco.up_val P hP hT.1 hT.2 hx hf
  have hs := (upN_spec p.1.1.deco.2.lat p.1.1.deco.2.uni P.1 hP.ne hx).2.2.1
  have h := p.mv_spec (p.1.1.deco.up P (T : 𝓞 X.E) x)
    (fun w => by rw [e]; exact (hs w.1 (hQ w).1 (hQ w).2).localization_eq)
    (hy _ _ fun w h1 h2 => by rw [e]; exact (hs w h1 h2).localization_eq)
  exact ⟨by rw [h.1, e], h.2⟩
end GlobalTheory.Mem.Col2
