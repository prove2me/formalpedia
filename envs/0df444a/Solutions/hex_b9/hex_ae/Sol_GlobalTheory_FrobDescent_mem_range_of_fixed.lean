-- Prove2me | solution 1 for GlobalTheory.FrobDescent.mem_range_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:13:26.620637+00:00
-- url     : https://prove2.me/submissions/b259a65e-e95f-4456-9267-171ef925c7e8

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_84.hex_3f.Thm_P2M_GlobalTheory_FrobDescent__root_pow_acb1d9ad208b
import Theorems.hex_44.hex_7d.Thm_GlobalTheory_FrobDescent_tf_RW
import Theorems.hex_14.hex_bb.Thm_GlobalTheory_FrobDescent_meet_RW
import Theorems.hex_30.hex_12.Thm_P2M_GlobalTheory_FrobDescent_near___a3e0ff0efcb8
import Theorems.hex_d6.hex_09.Thm_GlobalTheory_FrobDescent_dvd_or
import Theorems.hex_43.hex_ea.Thm_GlobalTheory_FrobDescent_exists_near
import Theorems.hex_e5.hex_b5.Thm_GlobalTheory_FrobDescent_ioE_fixed
import Theorems.hex_91.hex_40.Thm_P2M_GlobalTheory_FrobDescent_ioE___ea100504e991
import Theorems.hex_1c.hex_62.Thm_GlobalTheory_FrobDescent_algebraMap_mem_perfE
import Theorems.hex_8d.hex_d5.Thm_GlobalTheory_FrobDescent_mem_perfE_of_io
import Theorems.hex_28.hex_93.Thm_GlobalTheory_FrobDescent_exists_inv_perfE
import Theorems.hex_37.hex_33.Thm_GlobalTheory_FrobDescent_mem_perfE_of_iterate
import Theorems.hex_12.hex_46.Thm_GlobalTheory_FrobDescent_descent_of_tie
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_FrobDescent_Hinf_le_GK
import Theorems.hex_11.hex_09.Thm_P2M_GlobalTheory_FrobDescent_res__eq_one_c35fd9718fda
import Theorems.hex_2b.hex_d1.Thm_GlobalTheory_FrobDescent_frob_iter_teich
import Theorems.hex_f5.hex_c4.Thm_GlobalTheory_FrobDescent_piR_add_one_pow
import Theorems.hex_9a.hex_4d.Thm_GlobalTheory_FrobDescent_lift_closure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_44.hex_26.Thm_GlobalTheory_EtaleExact_sep_RW
import Theorems.hex_fb.hex_5b.Thm_GlobalTheory_TorsionBoundCompare_tmul_iter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.FrobDescent
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))) (E : EtSit P AI K s LL h W) (ι : Type) [Fintype ι] (M : ι → ι → W.EE) (c : ι → W.EE) (w : ι → RW LL), (∀ g : ↥(GK K), W.resΓ g = 1 → ∀ i, AI.gRW LL (g : GQ l) (w i) = w i) → (∀ i, w i = ∑ j, E.tie.ioE (M i j) * φRW LL (w j) + E.tie.ioE (c i)) → ∀ i, ∃ e : W.EE, E.tie.ioE e = w i := by
  intro l _ P AI K s LL h W E I _ M c w hw hc i
  have hO : Function.Injective (algebraMap ↥(OL LL) ↥LL.1) := Subtype.val_injective
  refine descent_of_tie E.tie hO (P.PD_p K) (Fact.out : l.Prime).two_le (near_φ AI LL s)
    (meet_RW AI LL s) (tf_RW LL) (GlobalTheory.EtaleExact.sep_RW LL) (dvd_or P LL) (fun x hx m => ?_)
    M c w hw hc i
  obtain ⟨u, hu, hu'⟩ := exists_inv_perfE E.tie hO l
  refine exists_near AI K LL s _ (algebraMap_mem_perfE E.tie hO l) u hu hu'
    (lift_closure _ _ ?_) (fun g hg => ?_)
    x (fun g hg => hx ⟨g, Hinf_le_GK h hg⟩ (resΓ_eq_one P K LL W _ hg)) m
  · rintro y (⟨j, rfl⟩ | ⟨z, hz, k, hk, hl, hzk, hy⟩)
    · refine mem_perfE_of_iterate E.tie hO l j (l ^ s) _ ?_
      refine (GlobalTheory.TorsionBoundCompare.tmul_iter LL j _).trans ?_
      rw [frob_iter_teich, εroot_pow]
      exact piR_add_one_pow AI LL s
    · have hint : ∀ i, W.emb i ⟨z, hz⟩ ∈ OL LL := fun i => by
        refine IsIntegral.of_pow hk ?_
        have : (⟨z, hz⟩ : ↥(K0 K)) ^ k = 1 := Subtype.ext hzk
        rw [← map_pow, this, map_one]
        exact isIntegral_one
      have h1 := E.inertia_action_on_roots ⟨z, hz⟩ k hk hl hzk y hy (fun i => ⟨_, hint i⟩) fun _ => rfl
      exact mem_perfE_of_io E.tie hO l h1
  · have h1 := ioE_fixed E.tie hO ⟨g, Hinf_le_GK h hg⟩ (resΓ_eq_one P K LL W _ hg)
      (algebraMap (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) W.EE letπ)
    rw [ioE_π E.tie] at h1
    exact h1
end GlobalTheory.FrobDescent
