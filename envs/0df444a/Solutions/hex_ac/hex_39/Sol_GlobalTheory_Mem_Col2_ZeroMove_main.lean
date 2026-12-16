-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ZeroMove.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:30:52.732359+00:00
-- url     : https://prove2.me/submissions/4734f4bd-a06d-48d7-b78c-ac768e6a110a

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_db.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwists
import Definitions.hex_82.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotMemUnderLevelPrimes
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalGroupElementEqLevelComponentBadPrime
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_29.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditions
import Definitions.hex_63.hex_0a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitC
import Definitions.hex_c1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyEquivClassSet
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberRepresentativeMovedAtTwistEqTupleFrames
import Theorems.hex_b7.hex_f5.Thm_GlobalTheory_Mem_Col2_ZeroMove_coreGen
import Theorems.hex_02.hex_f9.Thm_GlobalTheory_Mem_Col2_ZeroMove_not_underQ
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_6c.hex_b8.Thm_GlobalTheory_Mem_Col2_AdT_keeps_one
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_Mem_Col2_ClsZero_stepZero_corresponding_representatives_same_deco
import Theorems.hex_8d.hex_d6.Thm_GlobalTheory_Mem_Col2_ColIn_Q_subset_SQ
import Theorems.hex_e6.hex_b1.Thm_GlobalTheory_Mem_Col2_ColIn_twistPrimes_reference_tuple_eq_empty
import Theorems.hex_30.hex_69.Thm_GlobalTheory_Mem_Col2_IsPtOf_extTo
import Theorems.hex_79.hex_02.Thm_GlobalTheory_Mem_Col2_PtTwist_exists_ptOf_twists
import Theorems.hex_b5.hex_df.Thm_GlobalTheory_Mem_LevTwist_T_notMem_under_uSG
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ZeroMove
set_option maxHeartbeats 800000
namespace GlobalTheory.Mem.Col2.ZeroMove
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) {Ch0 : ℕ → Type} {chOf0 : ∀ i, ((I.rec7 l Z).mem u).C.cls i → Ch0 i} (F : FormsTiedSym (I.rec7 l Z) u Ch0 chOf0) (a : I.ι) (Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))), (∀ v, v ∈ Q ↔ I.UnderQ a v) → I.StdF l Z u F → ∀ (k : GA B (B.R.N 0)), I.Reads u I.mu0 0 (fun _ => ()) (fun _ => F.to0.cls0.lev.Lb) (fun _ => F.to0.cls0.lev.U) (fun _ => F.to0.cls0.lev.chi) (fun c => (F.to0.cls0.y c).1) (fun c s => (F.to0.cls0.stabI c s).1) (fun _ => k) → ∀ c, ∃ κ : F.to0.cls0.lev.U, (∀ v, v ∉ Q → bc (prV (E := (I.rec7 l Z).host.E) v) κ.1 = 1) ∧ F.to0.cls0.lev.chi κ = 1 ∧ PtOf (B := B) ((show GA B (B.R.N 0) from (F.to0.cls0.y c).1 * κ.1) * k) (extTo I.SQ ((I.stp u a 0).rep (I.eCls0 l u a c)).1.1) := by
  intro B X I hOk hPins l Z u Ch0 chOf0 F a Q hQ hStd k hR c
  classical
  have hk : ∀ v ∈ Q, bc (prV (E := (I.rec7 l Z).host.E) v) k = 1 := by
    intro v hv
    obtain ⟨P, hP, hPv⟩ := (hQ v).1 hv
    refine hR.k_off () v ?_ ?_ (Or.inl rfl)
    · rw [← hPv]
      exact LevTwist.T_notMem_under_uSG B X I hOk u P (Finset.mem_union_right _ (ColIn.Q_subset_SQ I a hP))
    · rintro ⟨P', hP', -⟩
      rw [ColIn.twistPrimes_reference_tuple_eq_empty] at hP'
      exact Finset.notMem_empty _ hP'
  have hdeco : ((I.stp u a 0).rep (I.eCls0 l u a c)).1.1.deco = ((I.stp u I.mu0 0).rep c).1.1.deco :=
    ClsZero.stepZero_corresponding_representatives_same_deco hOk u a (l.idx0 a).some c
  obtain ⟨g1, hg1⟩ := PtTwist.exists_ptOf_twists I hOk u _ (extTo I.SQ ((I.stp u a 0).rep (I.eCls0 l u a c)).1.1)
  have hQ0 : ∀ P, P ∉ I.Q I.mu0 := fun P h => by
    rw [ColIn.twistPrimes_reference_tuple_eq_empty] at h
    exact Finset.notMem_empty _ h
  obtain ⟨κ, hκout, h1, h0⟩ := coreGen B.sp.cm Q _ _ hdeco hQ0 (fun P h => (hQ _).2 ⟨P, h, rfl⟩)
    (fun P hP hv => not_underQ I hOk u a hP ((hQ _).1 hv)) _ k g1 hk (hR.pt c) hg1
  have e1 : (I.stp u I.mu0 0).act c.1 1 ((I.stp u I.mu0 0).rep c) = (I.stp u I.mu0 0).rep c :=
    @one_smul _ _ _ ((I.stp u I.mu0 0).actD c.1) _
  have hkeep := AdT.keeps_one I ((I.stp u I.mu0 0).rep c)
  have hmem : κ ∈ F.to0.cls0.lev.U :=
    (hR.lev c κ _ h0).2 ⟨1, hkeep.1, by rw [e1], hkeep.2⟩
  have hchi : F.to0.cls0.lev.chi ⟨κ, hmem⟩ = 1 := by
    have h := hR.chr c ⟨κ, hmem⟩ 1 hkeep.1 (by rw [e1]; exact h0)
    rw [map_one, Units.val_one, map_one] at h
    exact Units.ext h
  exact ⟨⟨κ, hmem⟩, hκout, hchi, h1⟩
end GlobalTheory.Mem.Col2.ZeroMove
