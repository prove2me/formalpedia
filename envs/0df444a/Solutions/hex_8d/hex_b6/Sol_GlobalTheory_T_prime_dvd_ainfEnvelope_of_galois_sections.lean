-- Prove2me | solution 1 for GlobalTheory.T.prime_dvd_ainfEnvelope_of_galois_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:30.628684+00:00
-- url     : https://prove2.me/submissions/a65a3aff-532d-4932-8e3d-b5b332052794

import Mathlib
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeDvdAinfEnvelopeOfGaloisSections
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_6d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeDvdAinfEnvelopeOfGaloisSectionsStatement
import Theorems.hex_01.hex_8a.Thm_GlobalTheory_BSP_l_dvd_of_galois_sections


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (En : Env bk (ainfObj K) (bk.ev bk.E) (bk.ev X)) (κ : Type) [Fintype κ] (x : κ → En.Q.A) (c : κ → κ → En.Q.A) (h : ℕ), (∀ j, En.inl.f (bk.ev bk.E) ^ h * x j = ∑ i, En.Q.D.φ (x i) * c i j) → (∀ (g : ↥(GK K)) (s : Hom En.Q (ainfObj K)), s.comp En.inl = Hom.id _ → s.comp En.inr = (ainfHom K g).comp bk.ι → ∀ j, ((l : ℕ) : (ainfObj K).A) ∣ s.f (x j)) → ∀ j, ((l : ℕ) : En.Q.A) ∣ x j := by
  first | exact @GlobalTheory.BSP.l_dvd_of_galois_sections | exact GlobalTheory.BSP.l_dvd_of_galois_sections | (intros; apply GlobalTheory.BSP.l_dvd_of_galois_sections <;> assumption)
end _root_.GlobalTheory.T
