-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT.exist_bL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:03.986127+00:00
-- url     : https://prove2.me/submissions/9290f734-bbbc-400a-8186-2d58f47ed5eb

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_f2.hex_11.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_letE_mul_self__7565c717e118
import Theorems.hex_af.hex_6b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_invariant_letter_eq_evaluation
import Theorems.hex_91.hex_e9.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT__D__pow_10adf87fd9f2
import Theorems.hex_8c.hex_6c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_E_phi
import Theorems.hex_17.hex_c5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_pullJ_repr
import Theorems.hex_50.hex_f9.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_coeff_eq
import Theorems.hex_8f.hex_78.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__A_letE_d51e2b292398
import Theorems.hex_42.hex_d0.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_letE_mul_self__5e61ae6cab16
import Theorems.hex_9f.hex_06.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ__A_letE_d55449db49dd
import Theorems.hex_32.hex_fb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__A_letE_65c677a1d848
import Theorems.hex_75.hex_1f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW__D_smulA__1cb2a29d54bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
theorem _root_.solution (hR : Ring9 W) (T : LocLat G Qp LL O) {R : ℕ} (b : Fin R → W.DD T)
    (hb : ∀ m, b m ∈ W.NΔ T) (i : ZMod n) (hb' : IsBas W T i (fun k => (letE i : LetA O n) • b k))
    (j : ℕ) (hli : LinearIndependent W.EE fun m => ((W.φD T) ^ j) (b m)) {x : W.DD T}
    (hx : x ∈ pullJ W T i j) (hxD : DL W T (i + (j : ZMod n)) x) :
    ∃ f : Fin R → PowerSeries O, x = ∑ m, at0 W (f m) • ((W.φD T) ^ j) ((letE i : LetA O n) • b m) := by
  obtain ⟨α, hα⟩ := pullJ_repr W T b i hb' j hx
  have hinv : ∀ m, α m * letE (i + (j : ZMod n)) ∈ W.AΔ := by
    intro m δ hδ
    have h1 : ∑ m, α m • ((W.φD T) ^ j) ((letE i : LetA O n) • b m) =
        ∑ m, W.γA δ (α m) • ((W.φD T) ^ j) ((letE i : LetA O n) • b m) := by
      calc ∑ m, α m • ((W.φD T) ^ j) ((letE i : LetA O n) • b m) = x := hα.symm
        _ = W.γD T δ x := (hxD.2 δ hδ).symm
        _ = _ := by
          rw [hα, map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA' W T, γD_φpow, Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA' W T,
            Formalism.MainNotions.UnusedSlot80.KL.γA_letE W, (hb m).2 δ hδ]
    have h2 := Formalism.MainNotions.UnusedSlot80.SatPW.coeff_eq W T b i j hli _ _ h1 m
    rw [map_mul, Formalism.MainNotions.UnusedSlot80.KL.γA_letE W, ← h2]
  choose f hf using fun m => invariant_letter_eq_evaluation W hR (hinv m) (i + (j : ZMod n))
  refine ⟨f, ?_⟩
  rw [hα]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hE := E_phi W T (y := (letE i : LetA O n) • b m) (by rw [smul_smul, letE_mul_self']) j
  have h3 : α m * letE (i + (j : ZMod n)) = at0 W (f m) * letE (i + (j : ZMod n)) := by
    rw [← hf m, mul_assoc, letE_mul_self']
  rw [← hE, smul_smul, smul_smul, h3]
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
