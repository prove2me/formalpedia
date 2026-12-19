-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_TzE.step_TzE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:24:38.724359+00:00
-- url     : https://prove2.me/submissions/63edd6f4-7b42-49d5-a510-0bf75709a892

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_4f.hex_22.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_IsClosedUnipRad
import Theorems.hex_75.hex_3c.Thm_UpperTheory_TNZ_Grp_P_TzE_finite_quot
import Theorems.hex_a2.hex_e3.Thm_UpperTheory_TNZ_Grp_P_TzE_eig_Tz
import Theorems.hex_e2.hex_e2.Thm_Formalism_FourierDecayAlt_P_A5x3_finite_quot
import Theorems.hex_fd.hex_46.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_finite_quot
import Theorems.hex_5b.hex_6d.Thm_Formalism_HermitianLattices_Ext_L3_BoxSum_finite_quot
import Theorems.hex_47.hex_d1.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_finite_quot
import Theorems.hex_5c.hex_05.Thm_Formalism_HermitianLattices_Ext_L3_NormResidues_finite_quot
import Theorems.hex_c8.hex_2c.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_finite_quot
import Theorems.hex_62.hex_6c.Thm_GlobalTheory_CMVal_PicFin_finite_quot
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_5d.hex_7f.Thm_GlobalTheory_HeckeVal_finite_quot
import Theorems.hex_47.hex_a7.Thm_GlobalTheory_HermitianGauss_finite_quot
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_db.hex_ea.Thm_GlobalTheory_ThetaInter_finite_quot
import Theorems.hex_97.hex_7f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_finite_quot_bc450d17568e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_TzE
variable {n : ℕ} (G : Grp k n)
variable {G}
variable (G)
namespace UpperTheory.TNZ.Grp.P_TzE
theorem _root_.solution (H : Hyp G) : ∀ (ϖ : kˣ), IsUnif ϖ → ∀ m : ℕ, Finite (↥G.NO ⧸ G.zN ϖ m) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
      ∀ x ∈ G.Eig π, G.Tz π ϖ m x ∈ G.Eig π := by
  intro ϖ hϖ m
  have := finite_quot G ϖ m
  exact ⟨inferInstance, fun V _ _ π x hx => eig_Tz H ϖ hϖ m V π x hx⟩
end UpperTheory.TNZ.Grp.P_TzE
