-- Prove2me | solution 1 for GlobalTheory.SplitReps.splitOffBad_of_suppSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:44:19.671607+00:00
-- url     : https://prove2.me/submissions/dc5f2447-c128-44ce-9953-b9e644bfb862

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_SplitReps_idem_eq_sum
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_b8.hex_91.Thm_GlobalTheory_IdemPrime_exists_isIdemAt
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_MovedSplit_exists_splitAt
import Theorems.hex_4e.hex_5f.Thm_GlobalTheory_UnitarySplit_parts_inj
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitReps
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem
variable {D : D7}
namespace GlobalTheory.SplitReps
theorem _root_.solution (V : HSp D) (N : ℕ) (h : GA D V) (hh : h ∈ GfC V)
    (hs : GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) N (finHom V h).1) : FWT.SplitOffBad V N h := by
  classical
  obtain ⟨e₀, h1, h2, h3, h4⟩ := hs
  have hex : ∀ v : h2.toFinset, ∃ (e : AE D) (PP : HeightOneSpectrum (𝓞 D.host.E)), SplitAt D v.1 e ∧
      Formalism.L2.NTheta.IsIdemAt e PP ∧
      PP.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = v.1.asIdeal := by
    intro v
    obtain ⟨e, he⟩ := _root_.GlobalTheory.MovedSplit.exists_splitAt D v.1 (h3 v.1 (h2.mem_toFinset.1 v.2)).1
    obtain ⟨PP, hP⟩ := _root_.GlobalTheory.IdemPrime.exists_isIdemAt D v.1 e he
    exact ⟨e, PP, he, hP⟩
  choose ev Pv hsp hid hco using hex
  have hinj : Function.Injective Pv := fun v w hvw =>
    Subtype.ext (HeightOneSpectrum.ext (by rw [← hco, ← hco, hvw]))
  have hsum : ∑ v, ev v + cA D (∑ v, ev v) = fj D e₀ := by
    refine Eq.trans ?_ (congrArg (fj D) (idem_eq_sum e₀ h1 h2.toFinset (fun v => h2.mem_toFinset))).symm
    rw [map_sum, map_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_coe_sort h2.toFinset]
    exact Finset.sum_congr rfl fun v _ => (hsp v).2.2
  refine ⟨hh, ∑ v, ev v, Finset.univ.image Pv, ⟨⟨Function.extend Pv ev 0, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro PP hPP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hPP
    rw [hinj.extend_apply]
    exact hid v
  · rw [Finset.sum_image fun v _ w _ hvw => hinj hvw]
    exact Finset.sum_congr rfl fun v _ => (hinj.extend_apply _ _ v).symm
  · rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hvw : v = w
    · subst hvw; exact (hsp v).2.1
    · exact (hsp v).orth (hsp w).conj fun e => hvw (Subtype.ext e)
  · intro PP hPP hm
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hPP
    refine (h3 v.1 (h2.mem_toFinset.1 v.2)).2 ?_
    rw [← hco, Ideal.mem_comap, map_natCast]
    exact hm
  · intro i j
    rw [hsum]
    refine GlobalTheory.UnitarySplit.parts_inj D _ _ ?_ ?_
    · have h5 : infPart D ((Formalism.L2.Theta.mt V h - 1) i j) = 0 := by
        have h6 : (Formalism.L2.Theta.mt V h).map (infPart D) = 1 := congrArg Units.val (show infHom V h = 1 from hh)
        have h7 := congrFun (congrFun h6 i) j
        rw [Matrix.sub_apply, RingHom.map_sub, sub_eq_zero]
        refine h7.trans ?_
        by_cases e : i = j
        · subst e; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, RingHom.map_one]
        · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e, RingHom.map_zero]
      rw [RingHom.map_mul, h5, mul_zero]
    · have h5 : finPart D ((Formalism.L2.Theta.mt V h - 1) i j) = ((finHom V h).1 - 1) i j := by
        rw [Matrix.sub_apply, Matrix.sub_apply, RingHom.map_sub]
        congr 1
        by_cases e : i = j
        · subst e; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, RingHom.map_one]
        · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e, RingHom.map_zero]
      rw [RingHom.map_mul, h5]
      exact congrFun (congrFun h4 i) j
end GlobalTheory.SplitReps
