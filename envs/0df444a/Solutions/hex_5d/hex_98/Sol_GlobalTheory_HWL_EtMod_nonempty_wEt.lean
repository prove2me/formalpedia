-- Prove2me | solution 1 for GlobalTheory.HWL.EtMod.nonempty_wEt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:47:51.326423+00:00
-- url     : https://prove2.me/submissions/a9e3f829-bce3-4c8d-b39a-86bddf0ddaa7

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInterStatement
import Definitions.hex_ea.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWachStatement
import Definitions.hex_d7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResEqOneIff
import Theorems.hex_4e.hex_3a.Thm_GlobalTheory_HWL_EtMod_exists_et
import Theorems.hex_d5.hex_af.Thm_GlobalTheory_HWL_EtMod_gRW_mul
import Theorems.hex_80.hex_f6.Thm_GlobalTheory_HWL_EtMod_phi_gRW
import Theorems.hex_7e.hex_80.Thm_GlobalTheory_HWL_EtMod_res_eq_one_iff
import Theorems.hex_80.hex_11.Thm_GlobalTheory_T_fixedByCyclotomicKernel_etalePhi_solution_mem_wach
import Theorems.hex_40.hex_8a.Thm_GlobalTheory_T_wachInclusion_injective_saturated_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.EtMod
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
namespace GlobalTheory.HWL.EtMod
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → (∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)), ∃ e : Module.Basis (Fin (Module.finrank ↥(OL LL) ↥T.L.T)) (RW LL) (TW (RW LL) T), EtBasis I T e) → Nonempty (WEt I) := by
  intro l _ P AI K s LL hg Γ R I hI h
  choose e he using h
  obtain ⟨h1, h2, -⟩ := GlobalTheory.T.wachInclusion_injective_saturated_inter l P AI K s LL hg Γ R I hI
  refine exists_et I (fun g h x => gRW_mul AI LL _ _ x) (fun g x => phi_gRW AI LL _ x) h1 h2
    (fun p q A A' U hA hA' hU hφ => GlobalTheory.T.fixedByCyclotomicKernel_etalePhi_solution_mem_wach l P AI K s LL hg Γ R I hI p q A A' 0 U hA hA'
      (fun i j g hgK hχ => hU i j ⟨g, hgK⟩ ((res_eq_one_iff Γ _).2 hχ)) ?_) e
    (fun T g hg => (he T).1 g ((res_eq_one_iff Γ g).1 hg)) (fun T => (he T).2)
  rw [hφ, Matrix.map_zero _ (map_zero _), add_zero]
end GlobalTheory.HWL.EtMod
