-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.Model.conclusion_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:39:16.378246+00:00
-- url     : https://prove2.me/submissions/1ee42bae-a028-4dc7-9a46-7c6955fc7088

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
import Theorems.hex_15.hex_44.Thm_GlobalTheory_UnitaryBC_Model_isBaseChange_const
import Theorems.hex_2a.hex_54.Thm_GlobalTheory_UnitaryBC_isAutRepU_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.UnitaryBC.Model
theorem _root_.solution : IsAutRepU (constU E 1) ∧
    ∃ (c : ℕ) (N : Fin c → ℕ) (h : ∑ i, N i = 1) (V : ∀ i, Submodule ℂ (Sm E (N i)))
      (σ : ∀ i (w : HeightOneSpectrum (𝓞 E)), SmIrr (GL (Fin (N i)) (w.adicCompletion E)))
      (m : Fin c → (E →+* ℂ) → Multiset ℂ), IsBaseChange (constU E 1) h V σ m :=
  ⟨isAutRepU_const, _, _, _, _, _, _, isBaseChange_const⟩
end GlobalTheory.UnitaryBC.Model
