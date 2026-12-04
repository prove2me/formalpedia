-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.psi_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:46:22.673242+00:00
-- url     : https://prove2.me/submissions/373ec47d-6c43-4801-b584-7fc998e43060

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_1c.hex_c3.Thm_GlobalTheory_CompanionTheory_CechSerre_leadE_eq
import Theorems.hex_83.hex_41.Thm_GlobalTheory_CompanionTheory_CechSerre_lower
import Theorems.hex_85.hex_02.Thm_GlobalTheory_CompanionTheory_CechSerre_lower_vert
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (K : DCx.{w} R) {n : ℕ}
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution : ∀ {R : Type} [CommRing R] (K : DCx.{w} R) (n a q : ℕ), a + q = n → ∃ ψ : Zf K n a →ₗ[R] (colH K q).H a, ∀ z, ψ z = 0 → clsZ K n a z ∈ Ff K n (a + 1) := by
  intro R _ K n a q haq
  refine ⟨leadE K a q, fun z hz => ?_⟩
  have hv : (K.col a).d q (z.1.1.1 a q) = 0 := dv_lead K z.1.1.1 (D_zero K z.1) a q z.2
  have hB : leadC K a q z ∈ (colH K q).B a :=
    ((P.cls_surj (colH K q) a).2.1 _ _).1 ((leadE_eq K a q z).symm.trans hz)
  have hx : z.1.1.1 ∈ K.T n := z.1.1.2
  have h0 : ∀ p q, p < a → z.1.1.1 p q = 0 := z.2
  suffices h : ∃ (v₁ : K.X a q) (W₁ : ∀ p q, K.X p q), (∀ p q, p + q + 1 ≠ n → W₁ p q = 0) ∧
      K.D W₁ = K.sgl a q v₁ ∧ z.1.1.1 a q - v₁ ∈ (K.col a).B q by
    obtain ⟨v₁, W₁, hs, hW₁, hd⟩ := h
    obtain ⟨W, hW, hl⟩ := lower_vert K _ hx haq h0 v₁ W₁ hs hW₁ hd
    exact lower K z W hW hl
  cases a with
  | zero =>
    refine ⟨0, 0, fun _ _ _ => rfl, by simp, ?_⟩
    have h1 : leadC K 0 q z = 0 := (Submodule.mem_bot R).1 hB
    rw [leadC_eq K 0 q z hv, (P.cls_surj _ q).2.1] at h1
    simpa using h1
  | succ a =>
    obtain ⟨c, hc⟩ := hB
    obtain ⟨y, hy, rfl⟩ := (P.cls_surj (K.col a) q).1 c
    have hb : (K.col (a + 1)).d q ((colMap K a).f q y) = 0 := by
      rw [(colMap K a).comm, hy, map_zero]
    have h2 : (colMap K a).mapH q ((K.col a).cls y hy) = leadC K (a + 1) q z := hc
    rw [P.mapH_cls _ q y hy hb, leadC_eq K (a + 1) q z hv] at h2
    have h3 := ((P.cls_surj (K.col (a + 1)) q).2.2.1 _ _ hv hb).1 h2.symm
    refine ⟨K.dh a q y, K.sgl a q y, fun p r h => K.sgl_ne y (by omega), ?_, h3⟩
    rw [K.D_sgl, show K.dv a q y = 0 from hy, map_zero, smul_zero, add_zero]
end GlobalTheory.CompanionTheory.CechSerre
