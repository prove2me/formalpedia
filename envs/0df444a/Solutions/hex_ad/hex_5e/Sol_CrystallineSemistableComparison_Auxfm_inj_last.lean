-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.inj_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:42.179462+00:00
-- url     : https://prove2.me/submissions/841a2439-d793-481d-89f6-88301ff2c7ef

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_ba.hex_b9.Thm_CrystallineSemistableComparison_Auxfm_inj_get
import Theorems.hex_d5.hex_a7.Thm_CrystallineSemistableComparison_Auxfm_sign_eq_zero
import Theorems.hex_00.hex_ef.Thm_CrystallineSemistableComparison_Auxfm_D_at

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ) (hI : InjUpTo s ((φ.col n).mapH 0))
    (e : ∀ p q, K.X p q) (he : e ∈ K.T n) (hDe : K.D e = 0) (hS : Sup K n e) (hΦ : Φ φ e = 0) : s • e = 0 := by
  have hc : K.dv n 0 (e n 0) = 0 := by
    have h := congrFun (congrFun hDe n) (0 + 1)
    rw [D_at K hS 0] at h
    exact sign_eq_zero h
  have hφ : φ.f n 0 (e n 0) = 0 := congrFun (congrFun hΦ n) 0
  have hs := inj_get (φ.col n) s 0 hI _ hc (by show φ.f n 0 (e n 0) ∈ _; rw [hφ]; exact Submodule.zero_mem _)
  have hsb : s • e n 0 = 0 := (Submodule.mem_bot R).1 hs
  funext p q
  simp only [Pi.smul_apply, Pi.zero_apply]
  by_cases hp : p < n
  · rw [hS p q hp, smul_zero]
  · by_cases h : p = n ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h; exact hsb
    · rw [he p q (by omega), smul_zero]
end CrystallineSemistableComparison.Auxfm
