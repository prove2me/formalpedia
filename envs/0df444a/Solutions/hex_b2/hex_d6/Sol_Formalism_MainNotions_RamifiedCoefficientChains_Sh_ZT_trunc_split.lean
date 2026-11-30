-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.trunc_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:31:07.305173+00:00
-- url     : https://prove2.me/submissions/4163e80e-7c2d-4390-8f95-1bb8053e19e1

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
import Theorems.hex_61.hex_e7.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT__pow_mem_pullJ_2e7ec2514949
import Theorems.hex_03.hex_9e.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT__pow____4f02e4d28d8a
import Theorems.hex_70.hex_8f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_smulO_eq
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr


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
variable {W} {T : LocLat G Qp LL O} (hR9 : R9 W T)
include hR9
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
theorem _root_.solution {i : ZMod n} {j X σ : ℕ} {w z : W.DD T} (ht : IsTrunc W T i j 1 X σ w z) :
    ∃ (E : ℕ) (x' : W.DD T), x' ∈ pullJ W T i j ∧
      ((PD.p : ℕ) : O) ^ E • (((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) w - z) = W.π₀ • x' := by
  obtain ⟨c, r', s, hser, hrs, rfl⟩ := ht
  have hdiv : ∀ y, ∃ r'' : LetA O n, r' y • ((W.φD T) ^ j) (c y) = W.π₀ • (r'' • ((W.φD T) ^ j) (c y)) := by
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · refine ⟨0, ?_⟩
      rw [hser.1, map_zero, smul_zero, smul_zero, smul_zero]
    · obtain ⟨-, g, hg⟩ := (hrs y).1
      obtain ⟨h, hh⟩ := φpow_π₀ hR9 j
      refine ⟨W.π₀ ^ (y - 1) * h ^ y - qp W ^ X * g, ?_⟩
      rw [smul_smul]
      congr 1
      have e1 : r' y = (W.φA ^ j) W.π₀ ^ y - fMX W 1 X * g := by rw [← hg]; ring
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      rw [e1, hh, Formalism.MainNotions.CrystallineLiftingInputs.fMX, Nat.add_sub_cancel, pow_one]
      ring
  choose r'' hr'' using hdiv
  set N := max 1 X + 1
  refine ⟨∑ y ∈ Finset.range N, eY PD.p y,
    ∑ y ∈ Finset.range N, (((PD.p : ℕ) : LetA O n) ^ (∑ y ∈ Finset.range N, eY PD.p y - eY PD.p y) *
      ((PD.p : ℕ) : LetA O n) ^ σ * r'' y) • ((W.φD T) ^ j) (c y), ?_, ?_⟩
  · exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (φpow_mem_pullJ W (hser.2.1 y).2 (hser.2.1 y).1 j)
  · rw [sub_sub_cancel, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hle : eY PD.p y ≤ ∑ y ∈ Finset.range N, eY PD.p y :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy
    rw [smulO_eq, smul_smul, smul_smul, map_pow, map_natCast]
    have e2 : ((PD.p : ℕ) : LetA O n) ^ (∑ y ∈ Finset.range N, eY PD.p y) * s y =
        ((PD.p : ℕ) : LetA O n) ^ (∑ y ∈ Finset.range N, eY PD.p y - eY PD.p y) *
          (((PD.p : ℕ) : LetA O n) ^ σ * r' y) := by
      rw [← (hrs y).2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [e2, ← smul_smul, ← smul_smul, hr'' y, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
