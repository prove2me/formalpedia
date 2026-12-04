-- Prove2me | solution 1 for GlobalTheory.T.galois_inv_complexPadic_periodMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:31.95857+00:00
-- url     : https://prove2.me/submissions/4bac0a9a-c109-4d2f-a23a-68b713c93d8f

import Mathlib
import Definitions.hex_df.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisInvComplexPadicPeriodMatrix
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisInvComplexPadicPeriodMatrixStatement
import Theorems.hex_38.hex_cc.Thm_GlobalTheory_PMon_galois_inv_period_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (ρ : ↥(GK K) →* GL n ℚ_[l]) (M : GL n ℂ_[l]), (∀ g : ↥(GK K), (ρ g : Matrix n n ℚ_[l]).map (algebraMap ℚ_[l] ℂ_[l]) * (M : Matrix n n ℂ_[l]).map (Formalism.Per.σC (g : GQ l)) = M) → ∀ g : ↥(GK K), ((M⁻¹ : GL n ℂ_[l]) : Matrix n n ℂ_[l]).map (Formalism.Per.σC (g : GQ l)) = ((M⁻¹ : GL n ℂ_[l]) : Matrix n n ℂ_[l]) * (ρ g : Matrix n n ℚ_[l]).map (algebraMap ℚ_[l] ℂ_[l]) := by
  first | exact @GlobalTheory.PMon.galois_inv_period_matrix | exact GlobalTheory.PMon.galois_inv_period_matrix | (intros; apply GlobalTheory.PMon.galois_inv_period_matrix <;> assumption)
end _root_.GlobalTheory.T
