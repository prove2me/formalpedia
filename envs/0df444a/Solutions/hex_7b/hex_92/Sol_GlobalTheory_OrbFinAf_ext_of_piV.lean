-- Prove2me | solution 1 for GlobalTheory.OrbFinAf.ext_of_piV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:20.436337+00:00
-- url     : https://prove2.me/submissions/edb9741f-57ed-426a-8833-f2bfbfe42ea4

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_6a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPointExtOfComponents
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_OrbFinAf_finiteAdeleRingAway_eq_of_forall_eval_eq
import Theorems.hex_f2.hex_5f.Thm_GlobalTheory_OrbFinAf_basV_repr_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf
namespace GlobalTheory.OrbFinAf
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (g g' : G.GAf),
    (∀ v : AwayP p, piV G v g = piV G v g') → g = g' := by
  intro p _ G g g' h
  have h1 : ∀ v : AwayP p, Algebra.TensorProduct.map (AfP.eval v) (AlgHom.id ℚ G.C)
      (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : AfP p ⊗[ℚ] G.C)) =
      Algebra.TensorProduct.map (AfP.eval v) (AlgHom.id ℚ G.C)
      (((g' : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : AfP p ⊗[ℚ] G.C)) := fun v =>
    congrArg (fun z : Gv G v => (((z : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1 : Qv v ⊗[ℚ] G.C))) (h v)
  have h2 : ∀ v : AwayP p, AfP.eval v (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2 : AfP p)) =
      AfP.eval v (((g' : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2 : AfP p)) := fun v =>
    congrArg (fun z : Gv G v => (((z : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).2 : Qv v))) (h v)
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply (Algebra.TensorProduct.basis (AfP p) (Module.finBasis ℚ G.C)).ext_elem
    intro i
    apply finiteAdeleRingAway_eq_of_forall_eval_eq
    intro v
    rw [← basV_repr_map, ← basV_repr_map, h1 v]
  · apply Units.ext
    exact finiteAdeleRingAway_eq_of_forall_eval_eq h2
end GlobalTheory.OrbFinAf
