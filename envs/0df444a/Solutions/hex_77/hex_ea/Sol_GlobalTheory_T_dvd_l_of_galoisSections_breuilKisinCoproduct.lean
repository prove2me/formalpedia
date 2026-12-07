-- Prove2me | solution 1 for GlobalTheory.T.dvd_l_of_galoisSections_breuilKisinCoproduct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:03:37.636153+00:00
-- url     : https://prove2.me/submissions/4e327793-fdd2-4365-9796-29d535d8b0e2

import Mathlib
import Definitions.hex_ff.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdLOfGaloisSectionsBreuilKisinCoproduct
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdLOfGaloisSectionsBreuilKisinCoproductStatement
import Theorems.hex_9e.hex_3f.Thm_GlobalTheory_BSP_dvd_l_of_sections_env_bk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (En : Env bk bk.prism (bk.toP bk.E) (bk.toP X)) (κ : Type) [Fintype κ] (x : κ → En.Q.A) (c : κ → κ → En.Q.A) (h : ℕ), (∀ j, BK.hf En.inl bk.E ^ h * x j = ∑ i, En.Q.D.φ (x i) * c i j) → (∀ (g : ↥(GK K)) (σ : Hom En.Q (ainfObj K)), σ.comp En.inl = bk.ι → σ.comp En.inr = (ainfHom K g).comp bk.ι → ∀ j, ((l : ℕ) : (ainfObj K).A) ∣ σ.f (x j)) → ∀ j, ((l : ℕ) : En.Q.A) ∣ x j := by
  first | exact @GlobalTheory.BSP.dvd_l_of_sections_env_bk | exact GlobalTheory.BSP.dvd_l_of_sections_env_bk | (intros; apply GlobalTheory.BSP.dvd_l_of_sections_env_bk <;> assumption)
end _root_.GlobalTheory.T
