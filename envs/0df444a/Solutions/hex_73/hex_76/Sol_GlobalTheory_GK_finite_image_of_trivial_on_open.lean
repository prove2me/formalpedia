-- Prove2me | solution 1 for GlobalTheory.GK.finite_image_of_trivial_on_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:18.100182+00:00
-- url     : https://prove2.me/submissions/7cdb21d8-18a0-4b34-a7f9-50e8b716f88f

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ef.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexOfIsOpenAbsGaloisFinExtStatement
import Definitions.hex_a5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageFiniteOfTrivialOnInfFiniteIndexStatement
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteImageOfTrivialOnOpen
import Theorems.hex_a3.hex_a4.Thm_GlobalTheory_T_finiteIndex_of_isOpen_absGalois_finExt
import Theorems.hex_2f.hex_a9.Thm_GlobalTheory_T_finite_image_of_trivial_on_inf_finiteIndex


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
open GlobalTheory
namespace GlobalTheory
namespace GK
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (Q : Type) [Group Q] (ρ : ↥(GK K) →* Q)
      (J H : Subgroup ↥(GK K)), IsOpen (H : Set ↥(GK K)) → (∀ g ∈ J, g ∈ H → ρ g = 1) →
      (ρ '' (J : Set ↥(GK K))).Finite := by
  intro l _ K Q _ ρ J H hH hρ
  haveI := GlobalTheory.T.finiteIndex_of_isOpen_absGalois_finExt l K H hH
  exact GlobalTheory.T.finite_image_of_trivial_on_inf_finiteIndex _ Q ρ J H inferInstance hρ
end GK
end GlobalTheory
