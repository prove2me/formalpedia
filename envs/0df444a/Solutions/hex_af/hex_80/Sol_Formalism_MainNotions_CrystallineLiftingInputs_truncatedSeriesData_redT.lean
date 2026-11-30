-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.redT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:14:15.538387+00:00
-- url     : https://prove2.me/submissions/fa206995-18a1-4d97-83a1-d64633c4d4c4

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerSmulOfLevelOne
import Theorems.hex_0c.hex_48.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_partialSum_pow_shift
import Theorems.hex_2a.hex_8c.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_eY_mono
import Theorems.hex_a7.hex_2f.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_g_mem
import Theorems.hex_42.hex_dd.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_term_id
import Theorems.hex_3e.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_P0
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_ef.hex_18.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lsmul_eq
import Theorems.hex_5c.hex_91.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_smul_3413c69221d1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W) (T : LocLat G Qp LL O) (i : ZMod n) {j M X σ : ℕ}
    {c : ℕ → W.DD T} {r s : ℕ → LetA O n} (hc : ∀ y, Formalism.MainNotions.LiftingTheory.InNΔi W T i (c y))
    (hrs : ∀ y, Formalism.MainNotions.CrystallineLiftingInputs.IsRem W j M X y (r y) ∧
      ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y * s y = ((PD.p : ℕ) : LetA O n) ^ σ * r y) (t : ℕ) :
    ∃ Gv ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T i j,
      ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p (max M X + 1) + t) •
        ∑ y ∈ Finset.range (max M X + 1), s y • ((W.φD T) ^ j) (c y) =
      ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) (((PD.p : ℕ) : O) ^ t • P0 W T (max M X + 1) c) -
        Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • Gv := by
  set K0 := max M X + 1
  set N := Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + t
  have hg := fun y => g_mem W hR (hrs y).1
  choose g hgA hg using hg
  set L : LetA O n := Formalism.MainNotions.ArcLiftingSetup.lA W
  refine ⟨∑ y ∈ Finset.range K0, (L ^ (N - Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y) * L ^ σ * g y) •
      ((W.φD T) ^ j) (c y), ?_, ?_⟩
  · exact (Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sum_mem fun y _ => Pp_gen W T i j
      (W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.pow_mem (lA_mem W) _) (W.AΔ.pow_mem (lA_mem W) _)) (hgA y)) (hc y)
  have e1 : ∀ y ∈ Finset.range K0, ((PD.p : ℕ) : O) ^ N • (s y • ((W.φD T) ^ j) (c y)) =
      ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) (((PD.p : ℕ) : O) ^ (N - Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y) •
        (W.π₀ ^ y • c y)) -
      Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • ((L ^ (N - Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y) * L ^ σ * g y) • ((W.φD T) ^ j) (c y)) := by
    intro y hy
    have hle : Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y ≤ N :=
      le_trans (eY_mono (PD := PD) (le_of_lt (Finset.mem_range.1 hy))) (Nat.le_add_right _ _)
    rw [LinearMap.map_smul_of_tower, φpow_smul, map_pow, lsmul_eq, lsmul_eq, lsmul_eq]
    exact term_id L _ _ _ _ _ hle (hrs y).2 (hg y) _
  rw [Finset.smul_sum, Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← partialSum_pow_shift, map_sum,
    Finset.smul_sum, Finset.smul_sum]
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
