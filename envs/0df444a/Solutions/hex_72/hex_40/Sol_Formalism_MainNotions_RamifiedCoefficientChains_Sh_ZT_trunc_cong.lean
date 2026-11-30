-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.trunc_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:11:50.088579+00:00
-- url     : https://prove2.me/submissions/ac0cf9db-30c9-42cc-9588-9185d1c942a2

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
import Theorems.hex_8d.hex_08.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_sub
import Theorems.hex_66.hex_da.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evaluation_add
import Theorems.hex_49.hex_68.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_mul
import Theorems.hex_8f.hex_75.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_X_eq_pi0
import Theorems.hex_ea.hex_ea.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_C
import Theorems.hex_a7.hex_f0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_inI_of
import Theorems.hex_d1.hex_4b.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_of____ceb37404764a
import Theorems.hex_4e.hex_d9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_inI_comb
import Theorems.hex_2d.hex_94.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_trunc_lin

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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O} (hR9 : R9 W T) {i : ZMod n} {j X σ r : ℕ}
  (hc1 : ∀ w, InI W T i w → ∃ z, IsTrunc W T i j 1 X σ w z)
  (hc4 : ∀ (a a' : O) (w w' z z' z'' : W.DD T), InI W T i w → InI W T i w' → IsTrunc W T i j 1 X σ w z →
    IsTrunc W T i j 1 X σ w' z' → IsTrunc W T i j 1 X σ (a • w + a' • w') z'' →
      ∃ p ∈ pullJ W T i j, z'' - (a • z + a' • z') = fMX W 1 X • p)
  (hc5 : ∀ w z, InI W T i w → InPN W T 1 w → IsTrunc W T i j 1 X σ w z → ∃ p ∈ pullJ W T i j, z = fMX W 1 X • p)
  {e : Fin r → W.DD T} (he1 : ∀ k, e k ∈ W.N T ∧ DL W T i (e k)) (z : Fin r → W.DD T)
  (hz : ∀ k, IsTrunc W T i j 1 X σ (e k) (z k))
include hR9 hc1 hc4 hc5 he1 hz
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
theorem _root_.solution (hB : ∀ x ∈ W.N T, DL W T i x → ∃! a : Fin r → PowerSeries O, x = ∑ k, at0 W (a k) • e k)
    {w zw : W.DD T} (hw : w ∈ W.N T) (hwI : InI W T i w) (hzw : IsTrunc W T i j 1 X σ w zw) :
    ∃ α : Fin r → O, ∃ p ∈ pullJ W T i j, zw - ∑ k, α k • z k = fMX W 1 X • p := by
  obtain ⟨a, ha⟩ := (hB w hw hwI.1).exists
  set α : Fin r → O := fun k => PowerSeries.constantCoeff (a k)
  set a' : Fin r → PowerSeries O := fun k => PowerSeries.mk fun p => PowerSeries.coeff (p + 1) (a k)
  have hsplit : ∀ k, a k = PowerSeries.C (α k) + PowerSeries.X * a' k := by
    intro k
    have := PowerSeries.sub_const_eq_X_mul_shift (a k)
    rw [← this]; ring
  set w' := ∑ k, α k • e k
  set y := ∑ k, at0 W (a' k) • e k
  have hyN : y ∈ W.N T := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (he1 k).1
  have hdiff : w - w' = W.π₀ • y := by
    rw [ha, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsplit k, evaluation_add W hR9.hz, evalZero_C, evalZero_mul W hR9.hz, evalZero_X_eq_pi0 W hR9.hz, add_smul, smul_smul,
      algebraMap_smul, add_sub_cancel_left]
  have hw'I : InI W T i w' := inI_comb hR9 hc1 hc4 hc5 he1 z hz α Finset.univ
  have hdD : DL W T i (w - w') := dl_sub W hwI.1 hw'I.1
  have hdI : InI W T i (w - w') :=
    inI_of hR9 (Submodule.sub_mem _ hw (Submodule.sum_mem _ fun k _ => Submodule.smul_of_tower_mem _ _ (he1 k).1)) hdD
  have hyD : DL W T i y := dl_of_π₀ hR9 hdD hdiff
  obtain ⟨zw', hzw'⟩ := hc1 w' hw'I
  obtain ⟨zd, hzd⟩ := hc1 (w - w') hdI
  have e1 : (1 : O) • w' + (1 : O) • (w - w') = w := by rw [one_smul, one_smul, add_sub_cancel]
  rw [← e1] at hzw
  obtain ⟨p1, hp1, hp1e⟩ := hc4 1 1 _ _ _ _ _ hw'I hdI hzw' hzd hzw
  obtain ⟨p2, hp2, hp2e⟩ := hc5 _ _ hdI ⟨y, hyN, hyD.2, by rw [pow_one]; exact hdiff⟩ hzd
  obtain ⟨p3, hp3, hp3e⟩ := trunc_lin hR9 hc1 hc4 hc5 he1 z hz α Finset.univ zw' hzw'
  refine ⟨α, p1 + p2 + p3, Submodule.add_mem _ (Submodule.add_mem _ hp1 hp2) hp3, ?_⟩
  rw [smul_add, smul_add, ← hp1e, ← hp2e, ← hp3e, one_smul, one_smul]
  abel
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
