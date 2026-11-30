-- Prove2me | solution 1 for CrystallineSemistableComparison.P.dc_col_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:40.433385+00:00
-- url     : https://prove2.me/submissions/8f696c7a-bc17-407d-a526-df14c73277cd

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_77.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphismStatement
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Theorems.hex_e2.hex_5e.Thm_CrystallineSemistableComparison_Auxfb_zsm_cancel
import Theorems.hex_41.hex_4e.Thm_CrystallineSemistableComparison_Auxfb_stair_top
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
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {A : Cx.{w'} R} {K : DCx.{w} R} (e : DCx.AugCol A K) (s : R) (n : ℕ), (∀ p q, p + q + 2 = n → ExactUpTo s (K.dv p q) (K.dv p (q + 1))) → (∀ m, m + 1 = n → ExactUpTo s (e.η m) (K.dv m 0)) → InjUpTo s (e.η n) → InjUpTo (s ^ (n + 2)) (e.edge.mapH n) := by
  intro R _ A K e s n hcol hη hinj c hc
  obtain ⟨a, ha, rfl⟩ := (P.cls_surj A n).1 c
  have hb' : K.tot.d n (e.edge.f n a) = 0 := by rw [e.edge.comm, ha, map_zero]
  rw [P.mapH_cls _ n a ha hb', (P.cls_surj K.tot n).2.1] at hc
  rw [← (P.cls_surj A n).2.2.2.2 _ a ha (by rw [map_smul, ha, smul_zero]), (P.cls_surj A n).2.1]
  cases n with
  | zero =>
    have h0 : e.edge.f 0 a = 0 := (Submodule.mem_bot R).1 hc
    have h00 : K.sgl 0 0 (e.η 0 a) 0 0 = 0 := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
    rw [K.sgl_self] at h00
    have hs := hinj a h00
    show _ ∈ (⊥ : Submodule R _)
    rw [Submodule.mem_bot, pow_succ, mul_smul, hs, smul_zero]
  | succ m =>
    obtain ⟨Y, hY⟩ := hc
    have hDY : K.D Y.1 = K.sgl (m + 1) 0 (e.η (m + 1) a) := congrArg Subtype.val hY
    obtain ⟨y, hy, hyy⟩ := Auxfb.stair_top K s m (fun p q h => hcol p q (by omega)) Y.1 Y.2
      (fun p q => by rw [hDY]; exact K.sgl_ne _ (Or.inr (by omega)))
    set w := (s ^ m • Y.1 - K.D y) m 0 with hw
    have hDw : K.D (K.sgl m 0 w) = s ^ m • K.sgl (m + 1) 0 (e.η (m + 1) a) := by
      rw [← hyy, map_sub, K.DD, sub_zero, map_smul, hDY]
    rw [K.D_sgl] at hDw
    have hv : K.dv m 0 w = 0 := by
      have h := congrFun (congrFun hDw m) 1
      simp only [Pi.add_apply, Pi.smul_apply] at h
      rw [K.sgl_ne (K.dh m 0 w) (Or.inl (by omega) : m ≠ m + 1 ∨ 1 ≠ 0), K.sgl_self, zero_add,
        K.sgl_ne (e.η (m + 1) a) (Or.inl (by omega) : m ≠ m + 1 ∨ 1 ≠ 0), smul_zero] at h
      exact Auxfb.zsm_cancel m _ h
    have hh : K.dh m 0 w = s ^ m • e.η (m + 1) a := by
      have h := congrFun (congrFun hDw (m + 1)) 0
      simp only [Pi.add_apply, Pi.smul_apply] at h
      rw [K.sgl_self, K.sgl_self, K.sgl_ne (K.dv m 0 w) (Or.inl (by omega) : m + 1 ≠ m ∨ 0 ≠ 0 + 1),
        smul_zero, add_zero] at h
      exact h
    obtain ⟨b, hb⟩ := hη m rfl w hv
    have h1 : e.η (m + 1) (A.d m b - s ^ (m + 1) • a) = 0 := by
      rw [map_sub, ← e.comm, hb, map_smul, hh, map_smul, smul_smul, ← pow_succ', sub_self]
    have h2 := hinj _ h1
    rw [smul_sub, sub_eq_zero] at h2
    refine ⟨s ^ 2 • b, ?_⟩
    rw [map_smul, pow_two, mul_smul, h2, smul_smul, smul_smul]
    congr 1; ring
end CrystallineSemistableComparison.P
