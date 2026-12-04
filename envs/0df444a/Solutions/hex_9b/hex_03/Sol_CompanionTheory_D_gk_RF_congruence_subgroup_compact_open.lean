-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.congruence_subgroup_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:23:56.707953+00:00
-- url     : https://prove2.me/submissions/a040d277-85f2-40d7-a51d-5bf5e75fa418

import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Definitions.hex_6e.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictGen
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Definitions.hex_ef.hex_ef.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LocalPointData
import Theorems.hex_72.hex_b7.Thm_CompanionTheory_D_gk_RF_exists_sandwich
import Theorems.hex_2b.hex_f8.Thm_CompanionTheory_D_gk_RF_cong_Lf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_44.hex_e7.Thm_Formalism_UG_Final_RatPtsLe
import Theorems.hex_9e.hex_d9.Thm_PIW_AdelClassFin_DictGen_natSmul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology Module
open scoped TensorProduct
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.SG.Pf.Tau PIW.AdelClassFin
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : CongK := by
  intro I U hU
  obtain ⟨g, hg, hsub⟩ := I.topf_basis U hU
  obtain ⟨c, hc, h1, h2⟩ := exists_sandwich I
  refine ⟨g * c * c, Nat.mul_pos (Nat.mul_pos hg hc) hc, ?_⟩
  rintro x ⟨γ, hγ, hx⟩
  have hf : Formalism.UG.bc (Formalism.UG.inclE (F := I.F) (Af I.F)) γ ∈ Formalism.UG.UPts I.cm.sig I.J (Af I.F) :=
    Formalism.UG.Final.RatPtsLe I.F I.E (Fin I.n) I.cm.sig I.J (Af I.F) (Subgroup.mem_map_of_mem _ hγ.1)
  have st : ∀ {A : Matrix (Fin I.n) (Fin I.n) I.E}, Cong I (g * c * c) A → ∀ y ∈ I.Lf,
      A.map (Formalism.UG.inclE (F := I.F) (Af I.F)) *ᵥ y ∈ I.Lf := fun hA y hy => by
    obtain ⟨z, hz, e⟩ := cong_Lf I h1 h2 hA y hy
    rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at e
    rw [e]
    exact I.Lf.add_mem (DictGen.natSmul_mem I g hz) hy
  refine ⟨⟨_, hf⟩, hsub ⟨fun y => ⟨st hγ.2.1 y, fun hy => ?_⟩, cong_Lf I h1 h2 hγ.2.1⟩, γ, hγ.1, hx, rfl⟩
  have := st hγ.2.2 _ hy
  change _ *ᵥ ((γ : Matrix (Fin I.n) (Fin I.n) I.E).map (Formalism.UG.inclE (F := I.F) (Af I.F)) *ᵥ y) ∈ I.Lf at this
  rwa [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at this
end CompanionTheory.D.gk.RF
