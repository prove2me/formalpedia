-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitChar.eq_one_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:56.584503+00:00
-- url     : https://prove2.me/submissions/ace56500-cdd3-4659-8ceb-f6edc6848e7d

import Mathlib
import Definitions.hex_71.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsSplitAt
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_22.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_DoubledTargetWeilTransportRestrictFirstFactorImp
import Definitions.hex_e3.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitaryCharEqOneOfTrivialRationalSplitPlace
import Theorems.hex_15.hex_a5.Thm_PositivityTheory_ThKW_SplitChar_mt_rfA_rat
import Theorems.hex_0c.hex_ed.Thm_PositivityTheory_ThKW_SplitChar_eq_one_refl
import Theorems.hex_f7.hex_4f.Thm_PositivityTheory_ThKW_SplitChar_exists_proj
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_d7.hex_68.Thm_GlobalTheory_RatSubst_mt_mul
import Theorems.hex_bd.hex_c1.Thm_GlobalTheory_RootExch_mt_ext
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_SplitCharTrivial_cut_rf
import Theorems.hex_0d.hex_0c.Thm_GlobalTheory_SplitCharTrivial_cut_val
import Theorems.hex_c4.hex_54.Thm_GlobalTheory_SplitCharTrivial_eq_one_refl
import Theorems.hex_ec.hex_f0.Thm_GlobalTheory_SplitCharTrivial_exists_proj
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_SplitCharTrivial_exists_seq
import Theorems.hex_aa.hex_1b.Thm_GlobalTheory_SplitCharTrivial_map_cut
import Theorems.hex_b7.hex_de.Thm_GlobalTheory_SplitCharTrivial_map_sub_one
import Theorems.hex_e0.hex_2c.Thm_GlobalTheory_SplitCharTrivial_mt_ext
import Theorems.hex_0b.hex_0d.Thm_GlobalTheory_SplitCharTrivial_mt_mul
import Theorems.hex_86.hex_05.Thm_GlobalTheory_SplitCharTrivial_mt_rfA_rat
import Theorems.hex_35.hex_54.Thm_GlobalTheory_SplitCharTrivial_tendsto_UJ
import Theorems.hex_6c.hex_4a.Thm_GlobalTheory_SplitCharTrivial_tendsto_rf
import Theorems.hex_b9.hex_cc.Thm_GlobalTheory_SplitDetChar_cut_val
import Theorems.hex_b9.hex_00.Thm_GlobalTheory_SplitPlace_mt_mul
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_e8.hex_b0.Thm_PositivityTheory_ThKW_SplitChar_mt_ext
import Theorems.hex_35.hex_0c.Thm_PositivityTheory_ThKW_SplitChar_mt_mul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitIdem
open GlobalTheory.SplitCharTrivial (cut cutH cut_val cT_add cT_smul rf tendsto_UJ tendsto_rf norm_cut cut_rf exists_seq map_sub_one map_cut)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} {c : E ≃ₐ[F] E} {J : Matrix (Fin n) (Fin n) E}
local notation "σ" => (c : E →ₐ[F] E)
variable {ν : GAF (c : E →ₐ[F] E) J →* Circle}
namespace PositivityTheory.ThKW.SplitChar
theorem _root_.solution (hcm : IsCMExt F E σ) (hH : IsHermForm c Jᵀ) (hν : Continuous ν) (hq : ∀ γ ∈ GQF σ J, ν γ = 1)
    (hs : ∀ e, IsSplitIdemF σ e → ∀ g, SuppAtF σ e J g → ν g = 1) (l : List ((Fin n → E) × E))
    (hl : ∀ p ∈ l, hermE c Jᵀ p.1 p.1 ≠ 0 ∧ p.2 * c p.2 = 1) :
    ∀ γ : GAF σ J, mtF σ J γ = (l.map fun p => GlobalTheory.UnRep.refl c Jᵀ p.1 p.2).prod.map (incAF F E) →
      ν (pInf σ J γ) = 1 := by
  induction l with
  | nil =>
    intro γ h
    rw [List.map_nil, List.prod_nil, Matrix.map_one _ (RingHom.map_zero _) (RingHom.map_one _)] at h
    rw [show γ = 1 from mt_ext h, map_one, map_one]
  | cons p l ih =>
    intro γ h
    obtain ⟨hx, hu⟩ := hl p List.mem_cons_self
    obtain ⟨P, hP, hJ, hr⟩ := exists_proj hH p.1 hx
    rw [List.map_cons, List.prod_cons, Matrix.map_mul, hr, ← mt_rfA_rat hP hJ hu] at h
    have h1 := eq_one_refl hP hJ hcm hν hq hs hu
    generalize rfA hP hJ _ (norm_incA hu) = r at h h1
    have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (r⁻¹ * γ) (by
      rw [mt_mul, h, ← mul_assoc, ← mt_mul, inv_mul_cancel]
      exact one_mul _)
    rw [← mul_inv_cancel_left r γ, map_mul, map_mul, h1, h2, mul_one]
end PositivityTheory.ThKW.SplitChar
