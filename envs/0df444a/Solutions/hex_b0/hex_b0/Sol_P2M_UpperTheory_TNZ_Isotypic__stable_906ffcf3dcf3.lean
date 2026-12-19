-- Prove2me | solution 1 for P2M_UpperTheory_TNZ_Isotypic__stable_906ffcf3dcf3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:17:37.163853+00:00
-- url     : https://prove2.me/submissions/093bd55d-c6d0-4489-9acf-ffa7782f0294

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_73.hex_28.Thm_P2M_UpperTheory_TNZ_Isotypic__exists_conj_5534615d203d
import Theorems.hex_6c.hex_6b.Thm_P2M_UpperTheory_TNZ_Isotypic__mem_eig_iff_38ad43a38685
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_c5.hex_7b.Thm_Formalism_MainNotions_ExistsIdealDenominator_exists_conj
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_CompRat_Weber_exists_conj
import Theorems.hex_fc.hex_de.Thm_GlobalTheory_ConjPoly_exists_conj
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_EmbThroughCompletion_exists_conj
import Theorems.hex_84.hex_e3.Thm_GlobalTheory_EmbUnitBallConj_exists_conj
import Theorems.hex_9d.hex_16.Thm_GlobalTheory_EtaConjExist_exists_conj
import Theorems.hex_b8.hex_4a.Thm_GlobalTheory_EtaProduct_exists_conj
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GLp_OneLabel_exists_conj
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_LFun_IsInertChart_exists_conj
import Theorems.hex_97.hex_82.Thm_GlobalTheory_LFun_IsSplitChart_exists_conj
import Theorems.hex_a1.hex_07.Thm_GlobalTheory_LevSplit_exists_conj
import Theorems.hex_e9.hex_19.Thm_GlobalTheory_LocalConditionCount_exists_conj
import Theorems.hex_63.hex_46.Thm_GlobalTheory_LocalConjugacy_exists_conj
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_26.hex_89.Thm_GlobalTheory_ThetaCoord_exists_conj
import Theorems.hex_9e.hex_5a.Thm_GlobalTheory_TraceLattice_mem_eig_iff
import Theorems.hex_17.hex_ff.Thm_GlobalTheory_TripleLocal_exists_conj
import Theorems.hex_03.hex_1d.Thm_GlobalTheory_UU_Weight_exists_conj
import Theorems.hex_c2.hex_85.Thm_GlobalTheory_UnRep_NormOne_exists_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace UpperTheory.TNZ.Isotypic₂
theorem _root_.solution (a : WDRep h V) {m : ℕ} (ψ : Fin m → Weil h →* ℂˣ) (b : Fin m) (σ : Weil h) {v : V}
    (hv : v ∈ eigSub (Rg a ψ) (chig a ψ b)) : a.ρ σ v ∈ eigSub (Rg a ψ) (chig a ψ b) := by
  rw [mem_eig_iff] at hv ⊢
  intro t
  obtain ⟨t', ht'⟩ := exists_conj σ t
  have e1 : ineIncl h t * σ = σ * ineIncl h t' := by
    rw [ht']
    group
  have e2 : ψ b (ineIncl h t') = ψ b (ineIncl h t) := by
    rw [ht', map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
  calc a.ρ (ineIncl h t) (a.ρ σ v) = a.ρ (ineIncl h t * σ) v := by rw [map_mul, Module.End.mul_apply]
    _ = a.ρ σ (a.ρ (ineIncl h t') v) := by rw [e1, map_mul, Module.End.mul_apply]
    _ = (ψ b (ineIncl h t) : ℂ) • a.ρ σ v := by rw [hv t', map_smul, e2]
end UpperTheory.TNZ.Isotypic₂
