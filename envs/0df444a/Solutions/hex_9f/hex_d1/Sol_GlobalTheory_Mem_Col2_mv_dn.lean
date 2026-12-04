-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.mv_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:10:44.867772+00:00
-- url     : https://prove2.me/submissions/8fec852c-f02c-4591-b08c-fe7ab06514ed

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_73.hex_9f.Thm_GlobalTheory_Mem_Col2_PtY_mv_spec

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
theorem _root_.solution (p : PtY ST SG Q y) (P : ST) (hP : MoveHyp ST SG P) (hQ : ∀ w : Q, w.1 ≠ P.1 ∧ w.1 ≠ conjPrime₂ P.1)
    (hy : y.Off P.1) {g : Sp X.E n → Res P.1} (hg : (p.1.1.deco.1.dn P g).Ok) :
    (p.mv (p.1.1.deco.dn P g)).1.1.deco.1 = p.1.1.deco.1.dn P g ∧
      (p.mv (p.1.1.deco.dn P g)).1.1.1.2 = p.1.1.1.2 ∧ (p.mv (p.1.1.deco.dn P g)).1.2 = p.1.2 := by
  have e : (p.1.1.deco.dn P g).1 = p.1.1.deco.1.dn P g := by
    unfold DecoSet.dn
    rw [dif_pos hg]
  have hs := (p.1.1.deco.2.dnN_spec P hP.ne).2.2.1
  have h := p.mv_spec (p.1.1.deco.dn P g)
    (fun w => by rw [e]; exact (hs w.1 (hQ w).1 (hQ w).2).localization_eq)
    (hy _ _ fun w h1 h2 => by rw [e]; exact (hs w h1 h2).localization_eq)
  exact ⟨by rw [h.1, e], h.2⟩
end GlobalTheory.Mem.Col2
