-- Prove2me | solution 1 for GlobalTheory.SelAssemble.thmS_of_selmer_functor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:46:32.622759+00:00
-- url     : https://prove2.me/submissions/86e33b9a-2c52-4d9b-9f2c-8cac5a353a05

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_33.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfFinite
import Definitions.hex_b6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerTheoremOfLocalComponents
import Theorems.hex_50.hex_24.Thm_GlobalTheory_SelAssemble_complete_of_finite
import Theorems.hex_d5.hex_a8.Thm_GlobalTheory_SelAssemble_tors_of_nsmul
import Theorems.hex_52.hex_7e.Thm_GlobalTheory_SelAssemble_exists_matrix
import Theorems.hex_26.hex_f5.Thm_GlobalTheory_SelAssemble_isLocalRing_lam
import Theorems.hex_96.hex_2e.Thm_GlobalTheory_SelAssemble_finite_lam
import Theorems.hex_18.hex_58.Thm_GlobalTheory_SelAssemble_finite_lam_padic
import Theorems.hex_7d.hex_80.Thm_GlobalTheory_SelAssemble_setup_of_auxiliary_characters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelAssemble
namespace GlobalTheory.SelAssemble
theorem _root_.solution : KernelRep → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X), (∀ (i : X.Tw) (s : X.Sig i) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ] (κ : GE N →* Λˣ) (Q : Finset (PlE D.host)), Setup bkP i s κ Q → SelMaps bkP i s κ Q ∧ SelLeft bkP i s κ Q ∧ SelColim bkP i s κ Q ∧ SelObs bkP i s κ Q) → ThmS bkP := by
  intro hK D N X bkP h i s hG M ι _ P d Q _ hA hQ
  have := isLocalRing_lam X i M ι
  have := finite_lam X i M ι
  have := finite_lam_padic X i M ι
  have hS := setup_of_auxiliary_characters i bkP s hG P d Q hA hQ
  obtain ⟨hM, h1, h2, h3⟩ := h i s _ _ Q hS
  have := IsNoetherianRing.of_finite (X.O0 i) (abelian₂ X i M ι)
  have := complete_of_finite ℤ_[X.l i] (abelian₂ X i M ι)
  have : Finite (IsLocalRing.ResidueField (abelian₂ X i M ι)) := by
    have := hS.2.1
    have := X.twistBaseCoefficientRing_residueField_finite i
    exact Module.finite_of_finite (IsLocalRing.ResidueField (X.O0 i))
  obtain ⟨a, Φ, hΦ, e, he⟩ := exists_matrix hM hK h1 h2 h3
  exact ⟨a, Φ, ⟨fun B _ _ _ _ hB => e B (tors_of_nsmul (X.l i) _ B hB),
    fun B B' _ _ _ _ _ _ _ _ hB hB' => he B B' _ _⟩, hΦ⟩
end GlobalTheory.SelAssemble
