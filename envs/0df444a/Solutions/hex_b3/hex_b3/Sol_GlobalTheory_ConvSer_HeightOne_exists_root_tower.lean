-- Prove2me | solution 1 for GlobalTheory.ConvSer.HeightOne.exists_root_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:24:01.500805+00:00
-- url     : https://prove2.me/submissions/c13677c2-7e15-4839-a60c-85279b58fc51

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
import Definitions.hex_b0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesEvalTsumOpenPolydiscPropertiesStatement
import Definitions.hex_6f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesEvalTsumUnitDiscPropertiesStatement
import Definitions.hex_ba.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesEvalOpenDiscPropertiesStatement
import Definitions.hex_b0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupHeightOneTorsionTowerStatement
import Definitions.hex_7e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupTorsionTowerExactOrderStatement
import Definitions.hex_5e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormFormalGroupHeightOneTorsionTowerStatement
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralPolynomialTorsionCharacterLevelStatement
import Definitions.hex_c8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLimitPowerSeriesAgreeOnAnnulusPointsStatement
import Definitions.hex_9e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquaresStatement
import Definitions.hex_44.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsoMultiplicative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.HeightOne
namespace GlobalTheory.ConvSer.HeightOne
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (p : ℕ)
    [hp : Fact p.Prime] :
    ∃ ζ : ℕ → K, ζ 0 = 1 ∧ IsPrimitiveRoot (ζ 1) p ∧ (∀ n, ζ (n + 1) ^ p = ζ n) ∧
      ∀ n, ζ n ^ p ^ n = 1 := by
  have hp0 : 0 < p := hp.out.pos
  have : NeZero p := ⟨hp0.ne'⟩
  obtain ⟨z, hz⟩ : ∃ z : K, IsPrimitiveRoot z p := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  choose r hr using fun x : K => IsAlgClosed.exists_pow_nat_eq x hp0
  have h : ∀ n, (fun n : ℕ => Nat.casesOn (motive := fun _ => K) n 1 fun m => r^[m] z) (n + 1) ^ p
      = (fun n : ℕ => Nat.casesOn (motive := fun _ => K) n 1 fun m => r^[m] z) n := by
    intro n
    cases n with
    | zero => exact hz.pow_eq_one
    | succ m =>
      show (r^[m + 1] z) ^ p = r^[m] z
      rw [Function.iterate_succ_apply', hr]
  refine ⟨fun n : ℕ => Nat.casesOn (motive := fun _ => K) n 1 fun m => r^[m] z, rfl, hz, h, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, h n]; exact ih
end GlobalTheory.ConvSer.HeightOne
