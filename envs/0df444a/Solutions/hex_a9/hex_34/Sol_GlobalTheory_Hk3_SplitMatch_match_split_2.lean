-- Prove2me | solution 2 for GlobalTheory.Hk3.SplitMatch.match_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:57:41.832557+00:00
-- url     : https://prove2.me/submissions/80b25839-fafc-4670-ad9f-8a14130593e6

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsInvHeckeElementSplitPlace
import Definitions.hex_9c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMulStatement
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Theorems.hex_18.hex_77.Thm_GlobalTheory_Hk3_SplitMatch_exists_isIdemAt
import Theorems.hex_af.hex_a0.Thm_GlobalTheory_Hk3_SplitMatch_mem_hyp
import Theorems.hex_e4.hex_7f.Thm_GlobalTheory_Hk3_SplitMatch_one_mem_hyp
import Theorems.hex_e5.hex_f8.Thm_GlobalTheory_Hk3_SplitMatch_unr
import Theorems.hex_a8.hex_68.Thm_GlobalTheory_Hk3_SplitMatch_exists_data
import Theorems.hex_10.hex_5d.Thm_GlobalTheory_Hk3_SplitMatch_opOf_trunc
import Theorems.hex_4d.hex_23.Thm_GlobalTheory_Hk3_SplitMatch_dualC_splitC
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_FlagData_exists_data
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_7c.hex_f9.Thm_GlobalTheory_SplitHecke_hecke_identity_split
import Theorems.hex_6d.hex_53.Thm_GlobalTheory_T_spherical_label_operators_on_hyperspecial_fixed_vectors
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SplitMatch
open Formalism.L2.NTheta
variable {D : D7}
set_option maxHeartbeats 1000000
namespace GlobalTheory.Hk3.SplitMatch
theorem _root_.solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (P : Pl D.host.E), IsWeilDatumO ψ S T χS χT om → conjPl P ≠ P → UnrPl P χS → UnrPl P χT → VacFix ψ om P ∧ ∀ (e : AE D) (ϖ : 𝓞 D.host.E) (x : (AE D)ˣ) (t : ℕ), Formalism.L2.NTheta.IsIdemAt e P → ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 → (x : AE D) = e * incA D (ϖ : D.host.E) + (1 - e) → (T.rank = S.rank + t → ∀ k, k ≤ T.rank → Match ψ om P (dualC (splitC S.rank fun j => if j ≤ k then (Ideal.absNorm P.asIdeal : ℂ) ^ ((S.rank - j) * (k - j)) * (Formalism.L2.Col.gaussBin (Ideal.absNorm P.asIdeal) t (k - j) : ℂ) * ((χS x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ S.rank)⁻¹ ^ k * ((χT x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ T.rank) ^ j else 0)) (Finsupp.single (splitLab T.rank k) 1)) ∧ (S.rank = T.rank + t → ∀ k, k ≤ S.rank → Match ψ om P (dualC (Finsupp.single (splitLab S.rank k) 1)) (splitC T.rank fun j => if j ≤ k then (Ideal.absNorm P.asIdeal : ℂ) ^ ((T.rank - j) * (k - j)) * (Formalism.L2.Col.gaussBin (Ideal.absNorm P.asIdeal) t (k - j) : ℂ) * ((χT x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ T.rank)⁻¹ ^ k * ((χS x : ℂ) * (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ S.rank) ^ j else 0)) := by
  intro D ψ S T χS χT om P hW hP hS hT
  have main : ∀ (e : AE D) (ϖ : 𝓞 D.host.E) (x : (AE D)ˣ) (t : ℕ) (he : IsIdemAt e P) (h1 : ϖ ∈ P.asIdeal)
      (h2 : ϖ ∉ P.asIdeal ^ 2) (hx : (x : AE D) = e * incA D (ϖ : D.host.E) + (1 - e)) f (hf : IsVacAt ψ S T P f)
      αS αT RS RT a b, _ := fun e ϖ x t he h1 h2 hx f hf αS αT RS RT a b =>
    GlobalTheory.SplitHecke.hecke_identity_split ψ S T χS χT om P e ϖ x f αS αT RS RT t hW he h1 h2 hx
      (fun y a b c => ⟨unr he hS y a b c, unr he hT y a b c⟩) hf.1 (hf.2 e _ (Or.inl ⟨he, rfl⟩)) a b
  have fix : VacFix ψ om P := by
    intro f hf k hk k' hk'
    obtain ⟨e, he⟩ := exists_isIdemAt hP
    obtain ⟨ϖ, h1, h2⟩ := SetLike.exists_of_lt
      (Ideal.pow_lt_self P.asIdeal P.ne_bot P.isPrime.ne_top 2 le_rfl)
    have h0 : (ϖ : D.host.E) ≠ 0 := fun h => h2 (by
      rw [show ϖ = 0 from Subtype.ext h]; exact zero_mem _)
    have hi : incA D (ϖ : D.host.E) * incA D (ϖ : D.host.E)⁻¹ = 1 := by
      rw [← RingHom.map_mul, mul_inv_cancel₀ h0, RingHom.map_one]
    obtain ⟨αS, RS, -, a, -, -, -⟩ := exists_data he h1 h2 S
    obtain ⟨αT, -, RT, -, b, -, -⟩ := exists_data he h1 h2 T
    exact (main e ϖ (Units.mkOfMulEqOne _ _ (GlobalTheory.SplitHecke.idem_mul_inv he.1.1 hi)) 0 he h1 h2 rfl f hf
      αS αT RS RT a b).1 k (mem_hyp he hk) k' (mem_hyp he hk')
  refine ⟨fix, fun e ϖ x t he h1 h2 hx => ?_⟩
  obtain ⟨αS, RS, -, a, -, a', -⟩ := exists_data he h1 h2 S
  obtain ⟨αT, -, RT, -, b, -, b'⟩ := exists_data he h1 h2 T
  have eS : ∀ f, IsVacAt ψ S T P f → ∀ j, j ≤ S.rank → ∑ γ ∈ RS j, om (γ, 1) f =
      opOf (om.comp (MonoidHom.inl _ _)) P (Finsupp.single (dualLab (splitLab S.rank j)) 1) f := fun f hf j hj =>
    ((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors S P).1 _ _ (a' j hj)).2 _ (om.comp (MonoidHom.inl _ _)) f
      fun k hk => fix f hf k hk 1 (one_mem_hyp he T)
  have eT : ∀ f, IsVacAt ψ S T P f → ∀ j, j ≤ T.rank → ∑ γ ∈ RT j, om (1, γ) f =
      opOf (om.comp (MonoidHom.inr _ _)) P (Finsupp.single (splitLab T.rank j) 1) f := fun f hf j hj =>
    ((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors T P).1 _ _ (b' j hj)).2 _ (om.comp (MonoidHom.inr _ _)) f
      fun k hk => fix f hf 1 (one_mem_hyp he S) k hk
  refine ⟨fun hr k hk f hf => ?_, fun hr k hk f hf => ?_⟩
  · rw [dualC_splitC, opOf_trunc, ← eT f hf k hk, (main e ϖ x t he h1 h2 hx f hf αS αT RS RT a b).2.1 hr k hk]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eS f hf j (by rw [Finset.mem_range] at hj; omega)]
  · rw [splitC, opOf_trunc, dualC, Finsupp.mapDomain_single, ← eS f hf k hk,
      (main e ϖ x t he h1 h2 hx f hf αS αT RS RT a b).2.2 hr k hk]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eT f hf j (by rw [Finset.mem_range] at hj; omega)]
end GlobalTheory.Hk3.SplitMatch
