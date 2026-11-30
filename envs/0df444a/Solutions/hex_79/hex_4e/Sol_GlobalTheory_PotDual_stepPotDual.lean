-- Prove2me | solution 1 for GlobalTheory.PotDual.stepPotDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:33:40.706888+00:00
-- url     : https://prove2.me/submissions/68392b43-ee8f-4688-94a9-4a41b90facba

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsU
import Definitions.hex_f4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualFamiliesContinuous
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousLoc
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_PotDual_continuous_loc
import Theorems.hex_54.hex_94.Thm_GlobalTheory_PotDual_isDual1_loc
import Theorems.hex_6d.hex_fc.Thm_GlobalTheory_Pass_FamCont_stepCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
noncomputable section
open GlobalTheory GlobalTheory.PotDual
set_option maxHeartbeats 1600000
namespace GlobalTheory.PotDual
theorem _root_.solution : StepPotDual := by
  classical
  intro D hT i r hr Xs w hw n ⟨K', h, hN, hF, hS, Sig, Fr, hFr, hst, h1, hc, hx⟩
  refine ⟨K', h, hN, hF, hS, Sig.image (fun a => a⁻¹), Fr, hFr, ?_, ?_,
    le_trans Finset.card_image_le hc, fun x => ?_⟩
  · intro a ha
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb, hab⟩ := hst a ha'
    refine ⟨b⁻¹, Finset.mem_image.2 ⟨b, hb, rfl⟩, fun g g' hg => ?_⟩
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, hab g g' hg]
  · exact Finset.mem_image.2 ⟨1, h1, inv_one⟩
  · have hcont := GlobalTheory.Pass.FamCont.stepCont D i r hr x
    exact (hT (D.nd.l i) (D.nbr i w hw).Kw K' (D.nbr i w hw).LL h hN hF hS
      (bundle _ _ (Br.loc D.nbr i w hw (rTwO D.nd i r x)) (continuous_loc D i w hw _ hcont.1))
      (bundle _ _ (Br.loc D.nbr i w hw (rDuO D.nd i r x)) (continuous_loc D i w hw _ hcont.2))
      Sig (Sig.image (fun a => a⁻¹)) (hx x).1 (hx x).2).2 (dotProductBilin _ _)
      (isDual1_loc D i w hw r x)
      (fun b => by
        rw [Finset.mem_image]
        exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩⟩)
end GlobalTheory.PotDual
