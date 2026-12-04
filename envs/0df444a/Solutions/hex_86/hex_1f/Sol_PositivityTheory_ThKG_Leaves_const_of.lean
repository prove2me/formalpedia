-- Prove2me | solution 1 for PositivityTheory.ThKG.Leaves.const_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:08:16.894867+00:00
-- url     : https://prove2.me/submissions/57daba9a-5532-45d2-a57e-2fe1a91687b8

import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Definitions.hex_89.hex_d1.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
import Theorems.hex_c6.hex_72.Thm_PositivityTheory_ThKG_Leaves_keyB
import Theorems.hex_d4.hex_da.Thm_PositivityTheory_ThKG_Leaves_keyA
import Theorems.hex_ae.hex_d5.Thm_PositivityTheory_ThKG_Leaves_matched
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_20.hex_42.Thm_PositivityTheory_ThKG_polMatch_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Leaves
variable (L : Leaves)
include L
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
variable {R : RealMaps F a a'} {Rf : FinMaps F a a'}
namespace PositivityTheory.ThKG.Leaves
theorem _root_.solution (m : IsMatched B G X om om' R Rf) (hB : Below (G.p + G.q)) : ∃ c, c ≠ 0 ∧ PolConst B G X om om' R Rf c := by
  have t := m.triple
  have hb := t.geo.eBig
  rcases Nat.eq_zero_or_pos G.q with hq | hq
  · rcases Nat.eq_zero_or_pos G.p with hp | hp
    · exact L.polZero F E σ B a a' G X om om' R Rf m hp hq
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    obtain ⟨V, V', W, t₂, G₁, H, H', cfg, om₁, om₁', t₁⟩ := L.towerA F E σ B b a' G X om om' t hq hp
    obtain ⟨R₂, Rf₂, m₂⟩ := L.matched t₂
    obtain ⟨R₁, Rf₁, m₁⟩ := L.matched t₁
    refine L.polRe F E σ B _ _ G X om om' R Rf m V V' W R₂ Rf₂ m₂ ?_
    obtain ⟨e₁, e₂, s, key⟩ := L.keyA
    obtain ⟨C, hC, key⟩ := key F E σ B b a' _ G₁ H H' cfg R₂ R₁
    have hlt : G₁.p + G₁.q < G.p + G.q := by
      have h1 : G₁.p + 1 = G.p := cfg.ep
      have := cfg.q1
      omega
    obtain ⟨⟨c₁, hc₁, pc₁⟩, -⟩ := hB F E σ B _ _ G₁ X om₁ om₁' R₁ Rf₁ m₁ hlt
    obtain ⟨f1, f2⟩ := L.facNe F E σ B _ _ G X om om' t e₁ e₂ s H.𝔟 H'.𝔟 (1 - (((b + 2 - a') / 2 : ℕ) : ℤ))
    refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero hC f1) (f2 ((b + 2 - a') / 2) (by omega))) hc₁,
      L.endA F E σ B _ _ (reG G V V' W) X om om' R₂ Rf₂ m₂ hq hp hB _ G₁.W H' _ _ cfg.hH' _ ?_⟩
    intro Φ Φ' so pm fa fb fa' fb' sp sp' h₁ l hl
    obtain ⟨fa'', sp'', rel⟩ := (key X om om' Rf₂ om₁ om₁' Rf₁ m₂ m₁ hB c₁ pc₁ _ rfl).1 Φ Φ' pm
    have u := ((L.splitEx F E σ B _ _ (reG G V V' W) X om om' t₂ _ G₁.W H' _ _ cfg.hH').2 Φ' ⟨(polMatch_mem pm).2, so⟩).unique
      (y₁ := (fa', fb')) (y₂ := (fa'', 0)) sp' sp''
    obtain rfl : fa' = fa'' := congrArg Prod.fst u
    exact rel fa fb sp h₁ l hl
  · have ha := t.geo.aBig
    obtain ⟨b, rfl⟩ : ∃ b, a' = b + 2 := ⟨a' - 2, by omega⟩
    obtain ⟨V, V', W, t₂, G₁, H, H', cfg, om₁, om₁', t₁⟩ := L.towerB F E σ B a b G X om om' t hq
    obtain ⟨R₂, Rf₂, m₂⟩ := L.matched t₂
    obtain ⟨R₁, Rf₁, m₁⟩ := L.matched t₁
    refine L.polRe F E σ B _ _ G X om om' R Rf m V V' W R₂ Rf₂ m₂ ?_
    obtain ⟨e₁, e₂, s, key⟩ := L.keyB
    obtain ⟨C, hC, key⟩ := key F E σ B a b _ G₁ H H' cfg R₂ R₁
    have hlt : G₁.p + G₁.q < G.p + G.q := by
      have h1 : G₁.p = G.p := cfg.ep
      have h2 : G₁.q + 1 = G.q := cfg.eq
      omega
    obtain ⟨⟨c₁, hc₁, pc₁⟩, -⟩ := hB F E σ B _ _ G₁ X om₁ om₁' R₁ Rf₁ m₁ hlt
    obtain ⟨f1, f2⟩ := L.facNe F E σ B _ _ G X om om' t e₁ e₂ s H.𝔟 H'.𝔟 (-(((a - (b + 2)) / 2 : ℕ) : ℤ))
    have f3 := f2 ((a - (b + 2)) / 2 + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at f3
    have hk := mul_ne_zero (mul_ne_zero hC f1) f3
    refine ⟨_, div_ne_zero hc₁ hk, L.endB F E σ B _ _ (reG G V V' W) X om om' R₂ Rf₂ m₂ hq hB _ G₁.W H' _ _ cfg.hH' _ ?_⟩
    intro Φ Φ' so pm fa fb fa' fb' sp sp' h₁ l hl
    have := (key X om om' Rf₂ om₁ om₁' Rf₁ m₂ m₁ hB).1 c₁ pc₁ Φ Φ' so pm fa fb fa' fb' sp sp' h₁ l hl
    rw [div_mul_eq_mul_div, eq_div_iff hk, mul_comm]
    exact this
end PositivityTheory.ThKG.Leaves
