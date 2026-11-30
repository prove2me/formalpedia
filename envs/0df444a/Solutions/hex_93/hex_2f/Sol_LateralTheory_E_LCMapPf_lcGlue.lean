-- Prove2me | solution 1 for LateralTheory.E.LCMapPf.lcGlue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:07:18.994189+00:00
-- url     : https://prove2.me/submissions/6a37ce1b-39cc-463c-a6c6-63f7315f5a34

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
import Definitions.hex_15.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_LCMapPf
import Theorems.hex_1d.hex_33.Thm_LateralTheory_E_LCMapPf_res_comp
import Theorems.hex_a8.hex_9b.Thm_LateralTheory_E_LCMapPf_fibS_mem
import Theorems.hex_fd.hex_5a.Thm_LateralTheory_E_LCMapPf_isSheafT
import Theorems.hex_26.hex_15.Thm_LateralTheory_E_LCMapPf_sec_empty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LCMapPf
namespace LateralTheory.E.LCMapPf
theorem _root_.solution : LCGlue := by
  intro R _ F B _ Y φ s
  let x : Presieve.FamilyOfElements (F.obj ⋙ forget (ModuleCat.{1} (ULift.{1} R))) (fibS B φ).arrows :=
    fun V g hg => Sec.res g (s hg.choose)
  have key : ∀ (V : Scheme.{0}) (g : V ⟶ Spec (CommRingCat.of B)) (c d : Y), (∀ v : V, φ (g.base v) = c) →
      (∀ v : V, φ (g.base v) = d) → Sec.res g (s c) = Sec.res g (s d) := by
    intro V g c d hc hd
    by_cases hV : Nonempty V
    · obtain ⟨v⟩ := hV
      rw [← hc v, ← hd v]
    · have : IsEmpty V := not_nonempty_iff.1 hV
      exact sec_empty F V _ _
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W g k hg
    change Sec.res (k ≫ g) (s _) = Sec.res k (Sec.res g (s _))
    rw [← res_comp]
    exact key W (k ≫ g) _ _ ((fibS B φ).downward_closed hg k).choose_spec (fun w => hg.choose_spec (k.base w))
  obtain ⟨t, ht, -⟩ := (isSheafT F) _ (fibS_mem B φ) x hx
  refine ⟨t, fun V g c hc => ?_⟩
  have h1 := ht g ⟨c, hc⟩
  refine h1.trans (key V g _ _ (Exists.choose_spec (p := fun c => ∀ v : V, φ (g.base v) = c) ⟨c, hc⟩) hc)
end LateralTheory.E.LCMapPf
