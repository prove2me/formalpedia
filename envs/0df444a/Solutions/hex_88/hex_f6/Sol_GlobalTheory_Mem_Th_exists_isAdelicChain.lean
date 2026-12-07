-- Prove2me | solution 1 for GlobalTheory.Mem.Th.exists_isAdelicChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:57:06.566636+00:00
-- url     : https://prove2.me/submissions/1720da9c-dd66-4f64-bb56-571f2e61c867

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_Mem_Th_EEat_le
import Theorems.hex_28.hex_03.Thm_GlobalTheory_Mem_Th_EEat_le_triv
import Theorems.hex_d4.hex_44.Thm_GlobalTheory_Mem_Th_exists_factor
import Theorems.hex_61.hex_f8.Thm_GlobalTheory_Mem_Th_eq_mul_of_eq_inv_mul
import Theorems.hex_2d.hex_9e.Thm_GlobalTheory_Mem_Th_e_eE_mem
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_be.hex_1c.Thm_GlobalTheory_Mem_SideTie_eE_injective
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks} {F : Face D A} {tup : T → D.what₂.Tup} {b : Bool} {EE : Type} [NormedAddCommGroup EE]
  [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] {S : RowSide D EE}
attribute [instance] HChain.nSp HChain.iSp HChain.fSp
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Th
theorem _root_.solution (Y : SideTie R F tup b S) (hE : R.models_HE) (hK : KeepsLevel R F b) (t : T)
    (hH : ∀ j, j < D.R.m → ∃ H : HMod (R.CC t j), H.Is (lvlPart R (R.levR F b) t j)
      fun U U' => (((RealDat.nP F b)⁻¹ : ℝ) : ℂ) * ipCC R t j U U') :
    ∃ c, IsAdelicChain Y t c := by
  have hm := D.R.two_le_m
  obtain ⟨k0, k1, k2⟩ := hK t
  have key : ∀ j, ∃ H : HMod (R.CC t j), (0 < j → j < D.R.m → H.Is (lvlPart R (R.levR F b) t j)
      fun U U' => (((RealDat.nP F b)⁻¹ : ℝ) : ℂ) * ipCC R t j U U') ∧ (D.R.m ≤ j → Nonempty (H.H ≃ₗᵢ[ℂ] S.Amb (tup t))) ∧
      (j = 0 → ∃ z : H.H ≃ₗᵢ[ℂ] EE, ∀ x, HEq (toMM R t j (H.e x)) (R.HE.e (Y.eE (z x)))) := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · obtain ⟨e, he⟩ := exists_factor (toMM R t 0) (toMM_injective R t 0) (R.HE.e ∘ₗ Y.eE) fun x => by
        rw [range_toMM]; exact multAt_le R _ t 0 (EEat_le R _ t (e_eE_mem Y x))
      exact ⟨⟨EE, e⟩, fun h => absurd h (lt_irrefl _), fun h => by omega,
        fun _ => ⟨LinearIsometryEquiv.refl ℂ EE, fun x => heq_of_eq (he x)⟩⟩
    · by_cases hj : j < D.R.m
      · obtain ⟨H, h⟩ := hH j hj
        exact ⟨H, fun _ _ => h, fun h => by omega, fun h => by omega⟩
      · exact ⟨⟨S.Amb (tup t), 0⟩, fun _ h => absurd h hj, fun _ => ⟨LinearIsometryEquiv.refl ℂ _⟩, fun h => by omega⟩
  choose H h1 h2 h3 using key
  obtain ⟨top⟩ := h2 D.R.m le_rfl
  obtain ⟨z, hz⟩ := h3 0 rfl
  have hz' : ∀ x, toMM R t 0 ((H 0).e x) = R.HE.e (Y.eE (z x)) := fun x => eq_of_heq (hz x)
  have mem : ∀ j, 0 < j → j < D.R.m → ∀ x, (H j).e x ∈ lvlPart R (R.levR F b) t j := fun j a c x =>
    (h1 j a c).2.1.le (LinearMap.mem_range_self _ x)
  obtain ⟨f0, hf0⟩ := exists_factor (R.HE.e ∘ₗ Y.eE) (hE.1.comp Y.eE_injective) (botLift R t ∘ₗ (H 1).e) fun x => by
    have a := k0 _ (mem 1 one_pos (by omega) x)
    obtain ⟨y, hy⟩ := hE.2.1.ge (EEat_le_triv R _ a)
    obtain ⟨w, hw⟩ := Y.eE_range.ge (show y ∈ (R.EEat (R.levR F b)).comap R.HE.e from
      (congrArg (· ∈ R.EEat (R.levR F b)) hy).mpr a)
    exact ⟨w, (congrArg R.HE.e hw).trans hy⟩
  obtain ⟨f1, hf1⟩ := exists_factor (H (D.R.m - 1)).e (h1 _ (by omega) (by omega)).1
    (topLift R t ∘ₗ Y.eA t ∘ₗ top.toLinearEquiv.toLinearMap ∘ₗ
      (famCast (fun j => (H j).H) (pred_m_add_one D)).toLinearEquiv.toLinearMap) fun x => by
    have a : LinearMap.range (Y.eA t) ≤ (lvlPart R (R.levR F b) t (D.R.m - 1)).comap (topLift R t) := by
      refine (Y.eA_range t).le.trans (Submodule.span_le.2 fun y hy => hy.elim fun f hf => ?_)
      exact (congrArg (fun w => topLift R t w ∈ lvlPart R (R.levR F b) t (D.R.m - 1)) hf.2).mp (k2 f hf.1)
    exact (h1 _ (by omega) (by omega)).2.1.ge (a (LinearMap.mem_range_self _ _))
  have key2 : ∀ j, ∃ f : (H (j + 1)).H →ₗ[ℂ] (H j).H, (j = 0 → HEq f (z.symm.toLinearEquiv.toLinearMap ∘ₗ f0)) ∧
      (0 < j → j + 1 < D.R.m → ∀ x, (H j).e (f x) = R.ioY t j ((H (j + 1)).e x)) ∧ (j = D.R.m - 1 → HEq f f1) := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact ⟨_, fun _ => HEq.rfl, fun h => absurd h (lt_irrefl _), fun h => by omega⟩
    · by_cases hj : j + 1 < D.R.m
      · obtain ⟨f, hf⟩ := exists_factor (H j).e (h1 j h0 (by omega)).1 (R.ioY t j ∘ₗ (H (j + 1)).e) fun x => by
          exact (h1 j h0 (by omega)).2.1.ge (k1 j h0 hj _ (mem _ (by omega) hj x))
        exact ⟨f, fun h => by omega, fun _ _ => hf, fun h => by omega⟩
      · by_cases hj' : j = D.R.m - 1
        · subst hj'
          exact ⟨f1, fun h => by omega, fun _ h => absurd h hj, fun _ => HEq.rfl⟩
        · exact ⟨0, fun h => by omega, fun _ h => absurd h hj, fun h => absurd h hj'⟩
  choose io i0 i1 i2 using key2
  refine ⟨{ Sp := fun j => (H j).H, bot := z, top := top, io := io }, fun j => (H j).e, hz', fun j a c => (h1 j a c).2.1,
    fun j a c x y => ?_, fun x => ?_, i1, fun x => ?_⟩
  · exact eq_mul_of_eq_inv_mul (RealDat.nP_pos (F := F) b) ((h1 j a c).2.2 x y)
  · refine (hz' _).trans (Eq.trans ?_ (hf0 x))
    exact congrArg (fun w => R.HE.e (Y.eE w))
      ((congrArg z (LinearMap.congr_fun (eq_of_heq (i0 0 rfl)) x)).trans (z.apply_symm_apply _))
  · exact (congrArg (H (D.R.m - 1)).e (LinearMap.congr_fun (eq_of_heq (i2 _ rfl)) x)).trans (hf1 x)
end GlobalTheory.Mem.Th
