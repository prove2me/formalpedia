-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.iw_hasIwahoriFact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:11.613624+00:00
-- url     : https://prove2.me/submissions/84808e7b-3a66-4568-82de-cee5086d2f40

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_70.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsValueSubset
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_2c.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_IwFacts
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_9d.hex_76.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_mem_tor_of_offDiag
import Theorems.hex_9a.hex_b8.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_tor_offDiag
import Theorems.hex_fa.hex_42.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mem_Nlo_of
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mem_Nup_of
import Theorems.hex_eb.hex_02.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_exists_contract
import Theorems.hex_ff.hex_6f.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_exists_value_subset
import Theorems.hex_c7.hex_1c.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_levi_comm
import Theorems.hex_81.hex_97.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_lo_entries
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_ratio_lt_one
import Theorems.hex_ca.hex_24.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_sub_one_le
import Theorems.hex_19.hex_4b.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_torEmb_diag
import Theorems.hex_cd.hex_d4.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_up_entries
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_val_inv_diag
import Theorems.hex_82.hex_be.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_diag_ne_zero_of_offDiag
import Theorems.hex_3d.hex_00.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_nlo_entries
import Theorems.hex_d1.hex_d3.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_nup_entries
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_IwahoriTraceProof_iwahori_factorisation
import Theorems.hex_99.hex_9b.Thm_GlobalTheory_IwahoriTraceProof_mem_unipBLower
import Theorems.hex_09.hex_11.Thm_GlobalTheory_IwahoriTraceProof_mem_unipO_iff
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_SmGL_KOne_le_iwahori
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
open GlobalTheory.CompanionTheory.LbElem.JPredDom (torEmb_diag up_entries lo_entries ratio_lt_one exists_contract exists_value_subset
  sub_one_le levi_comm val_inv_diag)
open GlobalTheory.CompanionTheory.LbElem.MonomialInJ (nup_entries nlo_entries diag_ne_zero_of_offDiag)
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (tor_offDiag mem_tor_of_offDiag)
open GlobalTheory.CompanionTheory.LbElem.IwahoriLDU (mem_Nup_of mem_Nlo_of)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution (n : ℕ) : HasIwahoriFact k n (iwahori k (Fin n)) (ones n) (sum_ones n) := by
  intro x hx
  obtain ⟨u, hu, d, hd, c, hc, he⟩ := GlobalTheory.IwahoriTraceProof.iwahori_factorisation (Subgroup.inv_mem _ hx)
  have hx' : x = c⁻¹ * (diagT k (Fin n) d)⁻¹ * u⁻¹ := by
    rw [← inv_inv x, he]
    group
  have huI : u ∈ iwahori k (Fin n) := (GlobalTheory.IwahoriTraceProof.mem_unipO_iff hu.1).2 hu
  have hcI : c ∈ iwahori k (Fin n) := GlobalTheory.SmGL.KOne_le_iwahori k (Fin n) hc.2
  have hDI : diagT k (Fin n) d ∈ iwahori k (Fin n) := GlobalTheory.SmGL.diagT_mem_iwahori hd
  have hc' := GlobalTheory.IwahoriTraceProof.mem_unipBLower.1 hc.1
  have hu' := (GlobalTheory.SmGL.mem_unipB k).1 hu.1
  have hDt : diagT k (Fin n) d ∈ Tor k n := by
    apply mem_tor_of_offDiag
    intro i j hij
    rw [GlobalTheory.SmGL.val_diagT, Matrix.diagonal_apply_ne _ hij]
  have hcN : c⁻¹ ∈ Nlo k n := Subgroup.inv_mem _ (mem_Nlo_of c hc'.1 hc'.2)
  have huN : u⁻¹ ∈ Nup k n := Subgroup.inv_mem _ (mem_Nup_of u hu'.1 hu'.2)
  have hDT : (diagT k (Fin n) d)⁻¹ ∈ Tor k n := Subgroup.inv_mem _ hDt
  exact ⟨c⁻¹, Subgroup.mem_inf.2 ⟨Subgroup.inv_mem _ hcI, hcN⟩, (diagT k (Fin n) d)⁻¹,
    Subgroup.mem_inf.2 ⟨Subgroup.inv_mem _ hDI, hDT⟩, u⁻¹, Subgroup.mem_inf.2 ⟨Subgroup.inv_mem _ huI, huN⟩, hx'⟩
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
