-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.stage_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:36:40.741786+00:00
-- url     : https://prove2.me/submissions/5f611692-a52f-4bf8-ac54-41d35f8877fb

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_31.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousEpsilonPowerStatement
import Definitions.hex_d4.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSumStatement
import Definitions.hex_e6.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRootStatement
import Definitions.hex_5d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsCoarsenToLowerLevelStatement
import Definitions.hex_83.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraUniversalProperty
import Theorems.hex_26.hex_12.Thm_GlobalTheory_CompanionTheory_ContUniv_toZModPow_rep
import Theorems.hex_c6.hex_ac.Thm_GlobalTheory_CompanionTheory_ContUniv_toZModPow_rep_of_le
import Theorems.hex_7e.hex_ea.Thm_GlobalTheory_CompanionTheory_ContUniv_stage_apply
import Theorems.hex_81.hex_26.Thm_GlobalTheory_CompanionTheory_ContUniv_map_mem_span
import Theorems.hex_d7.hex_04.Thm_GlobalTheory_CompanionTheory_ContUniv_exists_period
import Theorems.hex_f7.hex_5b.Thm_GlobalTheory_CompanionTheory_PadicShift_exists_period


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution {A t : PAlg l} (φ : A ⟶ t) (e : ∀ m : ℕ, ZMod (l ^ m) → t.A)
    (he : ∀ m, CompleteOrthogonalIdempotents (e m))
    (hc : ∀ (m n : ℕ) (h : m ≤ n) (c : ZMod (l ^ m)),
      e m c = ∑ c' with ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) c' = c, e n c')
    (f : (A.cont ℤ_[l]).A) (k : ℕ) :
    ∃ M, ∀ m, M ≤ m → stage (Hom.f φ) (e m) (he m) f - stage (Hom.f φ) (e M) (he M) f ∈
      Ideal.span {t.pi ^ k} := by
  obtain ⟨M, hM⟩ := exists_period A f k
  refine ⟨M, fun m hm => ?_⟩
  have h1 : stage (Hom.f φ) (e M) (he M) f = ∑ c : ZMod (l ^ m), e m c * Hom.f φ (Hom.f (A.evCont
      (rep (ZMod.castHom (pow_dvd_pow l hm) (ZMod (l ^ M)) c))) f) := by
    rw [stage_apply, ← Finset.sum_fiberwise Finset.univ (ZMod.castHom (pow_dvd_pow l hm) (ZMod (l ^ M)))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hc M m hm d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc' => ?_
    rw [(Finset.mem_filter.1 hc').2]
  rw [h1, stage_apply, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun c _ => ?_
  rw [← mul_sub, ← map_sub]
  refine Ideal.mul_mem_left _ _ (map_mem_span φ (hM _ _ ?_))
  rw [toZModPow_rep_of_le hm, toZModPow_rep]
end GlobalTheory.CompanionTheory.ContUniv
