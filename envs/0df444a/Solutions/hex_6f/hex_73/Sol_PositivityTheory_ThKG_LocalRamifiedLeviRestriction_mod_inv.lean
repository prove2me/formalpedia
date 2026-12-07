-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mod_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:21.715688+00:00
-- url     : https://prove2.me/submissions/c7526d30-2491-498c-930f-f90d1c749966

import Definitions.hex_87.hex_77.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
import Definitions.hex_5d.hex_63.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_LocalMultiplicityOneIrreducibleGL
import Theorems.hex_e6.hex_54.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_trans_inv
import Theorems.hex_2b.hex_50.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_comp_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c7.hex_e8.Thm_GlobalTheory_WeilM_invariant_comp_mulVec
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]
  {n d d₁ : ℕ} (e : Fin d₁ ⊕ Bool ≃ Fin d) {W : Type} [AddCommGroup W] [Module ℂ W]
variable {e} {ν : kˣ →* ℂˣ} {L : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] W}
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution (hL : Inv e ν L) {ψ : Matrix (Fin n) (Fin d₁) k → ℂ} (h : Full ψ) {f f' : (Fin n → k) → ℂ} (hf : f ∈ SB _)
    (hf' : f' ∈ SB _) (g : GL (Fin n) k) :
    ((GlobalTheory.SplitWeil.nabs k (GeneralLinearGroup.det g) : ℝ) : ℂ) • L (tn e ψ f fun x => f' (g.val *ᵥ x)) = L (tn e ψ f f') := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro m
  rw [map_sub, map_smul, sub_eq_zero]
  exact invariant_comp_mulVec (m ∘ₗ L ∘ₗ tn₃ e ψ f) (fun φ hφ a => congrArg m (trans_inv hL h hf hφ a)) g hf' (comp_mem hf' g)
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
