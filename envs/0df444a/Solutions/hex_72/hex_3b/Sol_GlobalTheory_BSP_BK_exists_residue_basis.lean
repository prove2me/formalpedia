-- Prove2me | solution 1 for GlobalTheory.BSP.BK.exists_residue_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:47:11.026934+00:00
-- url     : https://prove2.me/submissions/5c94ceb7-d46f-4aee-a5b7-9f94ab8d4353

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTer
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealSpanPrimeVariableBasis
import Theorems.hex_0e.hex_27.Thm_GlobalTheory_BSP_exists_residue_basis_of_isMaximal
import Theorems.hex_51.hex_e7.Thm_GlobalTheory_BSP_isMaximal_span_l_sup_span_X
import Theorems.hex_37.hex_2f.Thm_GlobalTheory_BSP_BK_map_span_l_sup_span_X_ne_top
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum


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
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
namespace BK
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K),
    ∃ (ι : Type) (b : ι → Ainf l) (i₀ : ι), b i₀ = 1 ∧
      (∀ x : Ainf l, ∃ a : ι →₀ bk.S, x - a.sum (fun i y => bk.ev y * b i) ∈
        (Ideal.span {(l : bk.S)} ⊔ Ideal.span {(X : bk.S)}).map bk.ev) ∧
      ∀ a : ι →₀ bk.S, a.sum (fun i y => bk.ev y * b i) ∈
        (Ideal.span {(l : bk.S)} ⊔ Ideal.span {(X : bk.S)}).map bk.ev →
        ∀ i, a i ∈ Ideal.span {(l : bk.S)} ⊔ Ideal.span {(X : bk.S)} := by
  intro l _ K bk
  haveI := isMaximal_span_l_sup_span_X l bk.a
  exact exists_residue_basis_of_isMaximal bk.ev _ bk.map_span_l_sup_span_X_ne_top
end BK
end GlobalTheory.BSP
