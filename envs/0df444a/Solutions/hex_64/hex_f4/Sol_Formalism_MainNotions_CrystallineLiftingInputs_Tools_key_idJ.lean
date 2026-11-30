-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.key_idJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:23:06.900458+00:00
-- url     : https://prove2.me/submissions/ff0659dc-d67f-45b8-ba5c-2aee8a734d50

import Mathlib
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Theorems.hex_d6.hex_a5.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_lO_smul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW] {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW}
    {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai} {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA}
    {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
open Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.SatW
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution {T : LocLat G Qp LL O} (Φ : W.DD T →ₗ[O] W.DD T) (ψ : LetA O n →ₐ[O] LetA O n)
    (hΦ : ∀ (a : LetA O n) (x : W.DD T), Φ (a • x) = ψ a • Φ x)
    (σ J K : ℕ) (e : ℕ → ℕ) (he : ∀ y ∈ Finset.range K, e y ≤ J)
    (w : W.DD T) (cc : ℕ → W.DD T) (r s : ℕ → LetA O n)
    (hrs : ∀ y, ((PD.p : ℕ) : LetA O n) ^ e y * s y = ((PD.p : ℕ) : LetA O n) ^ σ * r y) :
    ((PD.p : ℕ) : LetA O n) ^ J • (((PD.p : ℕ) : O) ^ σ • Φ w -
        ∑ y ∈ Finset.range K, s y • Φ (cc y)) =
      ((PD.p : ℕ) : LetA O n) ^ σ • Φ (((PD.p : ℕ) : LetA O n) ^ J • w -
        ∑ y ∈ Finset.range K, ((PD.p : ℕ) : LetA O n) ^ (J - e y) • (W.π₀ ^ y • cc y)) +
      ∑ y ∈ Finset.range K, ((PD.p : ℕ) : LetA O n) ^ (σ + (J - e y)) •
        ((ψ W.π₀ ^ y - r y) • Φ (cc y)) := by
  set L : LetA O n := ((PD.p : ℕ) : LetA O n)
  have hΦL : ∀ (k : ℕ) (x : W.DD T), Φ (L ^ k • x) = L ^ k • Φ x := fun k x => by
    rw [hΦ, map_pow, map_natCast]
  have hφ : ∀ y, Φ (L ^ (J - e y) • (W.π₀ ^ y • cc y)) =
      L ^ (J - e y) • (ψ W.π₀ ^ y • Φ (cc y)) := fun y => by
    rw [hΦL, hΦ, map_pow]
  have ht : ∀ y ∈ Finset.range K, L ^ J • (s y • Φ (cc y)) =
      L ^ (σ + (J - e y)) • (r y • Φ (cc y)) := by
    intro y hy
    rw [smul_smul, smul_smul]
    congr 1
    calc L ^ J * s y = L ^ (J - e y) * (L ^ e y * s y) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (he y hy)]
      _ = L ^ (σ + (J - e y)) * r y := by rw [hrs y, pow_add]; ring
  have hs : ∀ y ∈ Finset.range K, L ^ (σ + (J - e y)) • ((ψ W.π₀ ^ y - r y) • Φ (cc y)) =
      L ^ σ • (L ^ (J - e y) • (ψ W.π₀ ^ y • Φ (cc y))) -
        L ^ (σ + (J - e y)) • (r y • Φ (cc y)) := by
    intro y _
    rw [sub_smul, smul_sub, smul_smul (L ^ σ), ← pow_add]
  rw [lO_smul, map_sub, map_sum, hΦL, Finset.sum_congr rfl fun y _ => hφ y, smul_sub, smul_sub,
    Finset.smul_sum, Finset.smul_sum, Finset.sum_congr rfl ht, Finset.sum_congr rfl hs,
    Finset.sum_sub_distrib, smul_smul, smul_smul, mul_comm (L ^ J)]
  abel
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
