-- Prove2me | solution 1 for GlobalTheory.LowKMultOne.map_eq_zero_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:30:10.413487+00:00
-- url     : https://prove2.me/submissions/3c4ad5b3-7a3e-4f26-8ae8-72fae6207741

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartFiniteDimensionalStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_40.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeKEquivariantStatement
import Definitions.hex_83.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLowPartKEquivariant
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_84.hex_ed.Thm_GlobalTheory_CharPair_SDown_key
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_96.hex_be.Thm_GlobalTheory_IndLine_fockDeg_mono
import Theorems.hex_e7.hex_7d.Thm_GlobalTheory_IndLine_pol_eq_iSup_fockDeg
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_9f.hex_70.Thm_GlobalTheory_KFixIrr_EvenStepTens_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c1.hex_c0.Thm_GlobalTheory_T_lowPart_finite_dimensional
import Theorems.hex_aa.hex_b9.Thm_GlobalTheory_T_low_degree_K_equivariant
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LowKMultOne
namespace GlobalTheory.LowKMultOne
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ S : R.Pi →ₗ[ℂ] R.Pi, KEqOn B G.M om R.p (lowPartInf B G.M R.p) S → ∀ N : Submodule ℂ R.Pi,
        (∀ k ∈ KInf σ G.W B.emb, ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a × Fin (a + a')),
          Acts (evI F) (om (1, k)) f f₁ → R.p f ∈ N → R.p f₁ ∈ N) →
        lowPartInf B G.M R.p ⊓ N = ⊥ → (∀ x ∈ lowPartInf B G.M R.p, S x ∈ N) → ∀ x ∈ lowPartInf B G.M R.p, S x = 0 := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM S hS N _hN hVN hSN
  let U : ℕ → Submodule ℂ R.Pi := fun k => (fockDeg G.M B.ψ B.emb k).map R.p
  have hUmono : Monotone U := fun i j h => Submodule.map_mono (fockDeg_mono _ _ _ h)
  have htop : ⨆ k, U k = ⊤ := by
    show ⨆ k, (fockDeg G.M B.ψ B.emb k).map R.p = ⊤
    rw [← Submodule.map_iSup, ← pol_eq_iSup_fockDeg]
    exact hM.real.quot.onto
  have hfin : FiniteDimensional ℂ (lowPartInf B G.M R.p) :=
    GlobalTheory.T.lowPart_finite_dimensional hKP F E σ B a a' G X om om' R Rf hM
  have hfg : ((lowPartInf B G.M R.p).map S).FG :=
    (Module.Finite.iff_fg.1 hfin).map S
  obtain ⟨Y, ⟨m, rfl⟩, hm⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le (Submodule ℂ R.Pi) _).1
    ((Submodule.fg_iff_compact _).1 hfg) (Set.range U) (Set.range_nonempty U)
    hUmono.directed_le.directedOn_range (by rw [sSup_range, htop]; exact le_top)
  have hstep := GlobalTheory.T.low_degree_K_equivariant hKP F E σ B a a' G X om om' R Rf hM
  have key : ∀ j : ℕ, (∀ x ∈ lowPartInf B G.M R.p, S x ∈ U (lowDegInf B G.M R.p + j)) →
      ∀ x ∈ lowPartInf B G.M R.p, S x ∈ U (lowDegInf B G.M R.p) := by
    intro j
    induction j with
    | zero => exact fun h => h
    | succ j ih => exact fun h => ih (hstep _ (Nat.le_add_right _ _) S hS h)
  have hV : ∀ x ∈ lowPartInf B G.M R.p, S x ∈ lowPartInf B G.M R.p := by
    have hm' : ∀ x ∈ lowPartInf B G.M R.p, S x ∈ U m := fun x hx => hm ⟨x, hx, rfl⟩
    rcases le_total m (lowDegInf B G.M R.p) with h | h
    · exact fun x hx => hUmono h (hm' x hx)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
      rw [hj] at hm'
      exact key j hm'
  intro x hx
  have : S x ∈ lowPartInf B G.M R.p ⊓ N := ⟨hV x hx, hSN x hx⟩
  rw [hVN] at this
  exact (Submodule.mem_bot ℂ).1 this
end GlobalTheory.LowKMultOne
