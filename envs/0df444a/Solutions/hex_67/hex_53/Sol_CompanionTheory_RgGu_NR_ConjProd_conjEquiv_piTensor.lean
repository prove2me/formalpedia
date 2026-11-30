-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.ConjProd.conjEquiv_piTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:13:56.152405+00:00
-- url     : https://prove2.me/submissions/8ccc9b3b-7050-4d18-a3ab-356711845074

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2e.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ConjProd
import Theorems.hex_0e.hex_93.Thm_CompanionTheory_RgGu_NR_ConjProd_semiInv_apply
import Theorems.hex_01.hex_54.Thm_P2M_CompanionTheory_RgGu_NR_ConjProd_semiInv_apply__25861102915d
import Theorems.hex_27.hex_23.Thm_CompanionTheory_RgGu_NR_ConjProd_tmap_tprod
import Theorems.hex_66.hex_a0.Thm_CompanionTheory_RgGu_NR_ConjProd_tmap_comp
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.ConjProd
namespace CompanionTheory.RgGu.NR.ConjProd
theorem _root_.solution {α : Type} [Fintype α] {Γ X Y : α → Type} [∀ a, Group (Γ a)]
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)]
    (π : ∀ a, Representation ℂ (Γ a) (X a)) (σ : ∀ a, Representation ℂ (Γ a) (Y a))
    (h : ∀ a, ConjEquiv (π a) (σ a)) : ConjEquiv (piTensor π) (piTensor σ) := by
  choose φ hφ heq using h
  refine ⟨tmap φ, ⟨fun s t hst => ?_, fun t => ⟨tmap (fun a => semiInv (φ a) (hφ a)) t, ?_⟩⟩, fun g t => ?_⟩
  · have := congrArg (tmap (fun a => semiInv (φ a) (hφ a))) hst
    rwa [tmap_comp _ _ (fun a x => semiInv_apply' (φ a) (hφ a) x),
      tmap_comp _ _ (fun a x => semiInv_apply' (φ a) (hφ a) x)] at this
  · exact tmap_comp (fun a => semiInv (φ a) (hφ a)) φ (fun a y => semiInv_apply (φ a) (hφ a) y) t
  · induction t using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, piTensor_tprod, tmap_tprod, tmap_tprod, piTensor_tprod]
      congr 2
      funext a
      exact heq a (g a) (x a)
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
end CompanionTheory.RgGu.NR.ConjProd
