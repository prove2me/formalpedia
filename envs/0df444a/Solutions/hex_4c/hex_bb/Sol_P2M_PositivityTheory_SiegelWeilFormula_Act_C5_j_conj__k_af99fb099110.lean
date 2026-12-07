-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Act_C5_j_conj__k_af99fb099110
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:36:20.281481+00:00
-- url     : https://prove2.me/submissions/d9623e12-46f6-4965-9e17-b6a5e7def68b

import Definitions.hex_ef.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_HomExtensionByZeroOrthDecompRational
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_e3.hex_df.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_LiftedSchrodingerDatum
import Definitions.hex_6e.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_UnipotentNilpotentMulEqZero
import Definitions.hex_da.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_BlockDiagonalPreservesFormIff
import Definitions.hex_3f.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_BMatK
import Definitions.hex_d1.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_EisensteinSecondTerm
import Definitions.hex_10.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ExtensionByZeroAtBaseIndex
import Theorems.hex_e6.hex_b2.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_isPad_j_k
import Theorems.hex_ff.hex_6f.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_Kmul_k
import Theorems.hex_fc.hex_84.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_Jmul_k
import Theorems.hex_99.hex_61.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_isPad_inv_k
import Theorems.hex_97.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_continuous_QQ_k
import Theorems.hex_aa.hex_8b.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_conj_eq_k
import Theorems.hex_4a.hex_da.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_mem_ratV_iff_k
import Theorems.hex_b4.hex_1a.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_j_entries_rat_k
import Theorems.hex_9d.hex_6a.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_cmp_rat_k
import Theorems.hex_dc.hex_95.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_cmpEquiv_apply_k
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
open JC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ} (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d) (L : _root_.PositivityTheory.SiegelWeilFormula.LD_k d)
variable {R L}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C5
theorem _root_.solution (h : _root_.PositivityTheory.SiegelWeilFormula.Act.C5.Hyp_k L nb uM nb' w₁ cM δ) (γ' : G2 σ L.Y) :
    ∃ (Λ : ((Fin L.n → AE F E) × (Fin L.n → AE F E)) ≃ₜ+ ((Fin L.n → AE F E) × (Fin L.n → AE F E)))
      (Q : (Fin L.n → AE F E) × (Fin L.n → AE F E) → AF F), Continuous Q ∧
      (∀ b u a, L.j γ' * (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.sM_k R L b * cM (u, a)) = _root_.PositivityTheory.SiegelWeilFormula.Act.C5.sM_k R L (Λ (b, u)).1 * cM ((Λ (b, u)).2, a + Q (b, u)) * L.j γ') ∧
      (γ' ∈ rat2 σ L.Y → ∀ w, w ∈ (L.ratV.prod L.ratV : AddSubgroup _) ↔ Λ w ∈ (L.ratV.prod L.ratV : AddSubgroup _)) := by
  refine ⟨_root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.cmpEquiv_k L (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.isPad_j_k L γ') (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.isPad_inv_k L γ') (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.Kmul_k L γ') (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.Jmul_k L γ'), _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.QQ_k L δ (inFrame d.b (L.j γ')⁻¹),
    _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.continuous_QQ_k L δ _, fun b u a => _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.conj_eq_k h γ' b u a, fun hr w => ?_⟩
  have hK : ∀ r s, inFrame d.b (L.j γ')⁻¹ r s ∈ (inclR (F := F) (E := E) (AF F)).range := fun r s => by
    have := _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.j_entries_rat_k L (inv_mem hr) r s
    rwa [map_inv] at this
  have hJ : ∀ r s, inFrame d.b (L.j γ') r s ∈ (inclR (F := F) (E := E) (AF F)).range := _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.j_entries_rat_k L hr
  rw [_root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.cmpEquiv_apply_k, AddSubgroup.mem_prod, AddSubgroup.mem_prod, _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.mem_ratV_iff_k, _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.mem_ratV_iff_k, _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.mem_ratV_iff_k,
    _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.mem_ratV_iff_k]
  constructor
  · rintro ⟨h1, h2⟩
    exact _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.cmp_rat_k hK h1 h2
  · rintro ⟨h1, h2⟩
    have := _root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.cmp_rat_k hJ h1 h2
    rwa [_root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.cmp_cmp_k (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.isPad_inv_k L γ') (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.JC.Kmul_k L γ')] at this
end PositivityTheory.SiegelWeilFormula.Act.C5
