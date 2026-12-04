-- Prove2me | solution 1 for PositivityTheory.ThKG.keyA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:56.66088+00:00
-- url     : https://prove2.me/submissions/6ad24d8f-c9a4-4509-b736-a9bbaadab586

import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Theorems.hex_92.hex_58.Thm_PositivityTheory_ThKG_alg_A
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_d2.hex_63.Thm_P2M_PositivityTheory_ThKG_pairV__640b72633b7a
import Theorems.hex_b9.hex_27.Thm_PositivityTheory_ThKG_I_smul
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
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
namespace PositivityTheory.ThKG
theorem _root_.solution (h0 : EvZero) (hc : EvCone) (hs : StabEx) (c0 : CTSmallZero) (c1 : CTBigCone) (hl : LocA') (hL : LeviEx)
    (hA : AnAll) (hM : MatchEx) : ∃ e₁ e₂ s, KeyA e₁ e₂ s := by
  obtain ⟨e₁, e₂, s, hl⟩ := hl
  refine ⟨e₁, e₂, s, fun F E _ _ _ _ _ σ B b a' G G₁ H H' cfg R R₁ => ?_⟩
  by_cases hw : ∃ X om om' om₁ om₁', IsTriple B G X om om' ∧ IsTriple B G₁ X om₁ om₁'
  swap
  · exact ⟨1, one_ne_zero, fun X om om' Rf om₁ om₁' Rf₁ m m₁ => (hw ⟨X, om, om', om₁, om₁', m.triple, m₁.triple⟩).elim⟩
  obtain ⟨X₀, o, o', o₁, o₁', t, t₁⟩ := hw
  obtain ⟨⟨e', he'⟩, hon⟩ := h0 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (pairV' t) _ G₁.V' G₁.W H' _ _ G₁.M' cfg.eV cfg.hH' t₁.geo.hM'
  obtain ⟨⟨e, he⟩, -⟩ := hc F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (pairV t) _ _ G₁.V G₁.W H H' _ _ _ _ G₁.M cfg.hH cfg.hH' t₁.geo.hM
  obtain ⟨K, μK, μ, hK, -, hμK, hμ⟩ := hs F E σ B _ G.V _ _ t.base t.geo.hV
  obtain ⟨C₀, hC₀, k0⟩ := c0 F E σ B b a' G G₁ H H' cfg e' he'
  obtain ⟨C₁, hC₁, k1⟩ := c1 F E σ B b a' G G₁ H H' cfg e he K μK μ hK hμK hμ
  obtain ⟨C₂, hC₂, k2⟩ := hl F E σ B b a' G G₁ H H' cfg R R₁ e e' he he' K μK μ hK hμK hμ
  refine ⟨C₂ * C₁ / C₀, div_ne_zero (mul_ne_zero hC₂ hC₁) hC₀, fun X om om' Rf om₁ om₁' Rf₁ m m₁ hB c₁ hc₁ k hk => ?_⟩
  have main : ∀ Φ Φ', PolMatch B G X R Rf Φ Φ' → ∃ fa', RelA G G₁.W H' X (G.M.I om Φ) (G.M'.I om' Φ') fa' k ∧
      ∀ h₁ l, IsLevi (W₁ := G₁.W) H' 1 h₁ l → fa' l = C₀ * G₁.M'.I om₁' (e' Φ') h₁ := by
    intro Φ Φ' hm
    obtain ⟨fa', sp', a0⟩ := k0 X om om' om₁ om₁' m.triple m₁.triple Φ' (polMatch_mem hm).2
    have a0' : ∀ h₁ l, IsLevi (W₁ := G₁.W) H' 1 h₁ l → fa' l = C₀ * G₁.M'.I om₁' (e' Φ') h₁ := fun h₁ l hlv => by
      have := a0 h₁ l hlv 1
      rwa [mul_one, Prod.mk_one_one, map_one, Module.End.one_apply] at this
    refine ⟨fa', ⟨sp', fun fa fb sp h₁ l hlv => ?_⟩, a0'⟩
    have a1 := k1 X om om' om₁ om₁' m.triple m₁.triple Φ (polMatch_mem hm).1 fa fb sp h₁ l hlv 1
    rw [mul_one, Prod.mk_one_one, map_one, Module.End.one_apply] at a1
    have a2 := hA F E σ B _ _ G₁ X om₁ om₁' R₁ Rf₁ m₁ cfg.q1 c₁ hc₁ _ _ (k2 X om om' Rf om₁ om₁' Rf₁ m m₁ hB Φ Φ' hm) h₁
    rw [I_smul] at a2
    rw [a1, a0' h₁ l hlv, a2, hk]
    exact alg_A hC₀
  refine ⟨fun Φ Φ' hm => (main Φ Φ' hm).imp fun _ h => h.1, ?_⟩
  have hlt : G₁.p + G₁.q < G.p + G.q := by have := cfg.ep; have := cfg.q0; have := cfg.q1; omega
  obtain ⟨-, -, Φ₁, ⟨h1, -⟩, hne⟩ := hB F E σ B _ _ G₁ X om₁ om₁' R₁ Rf₁ m₁ hlt
  rw [SetLike.mem_coe, ← hon e' he'] at h1
  obtain ⟨Φ', hΦ', rfl⟩ := h1
  obtain ⟨Φ, hm⟩ := (hM F E σ B _ _ G X om om' R Rf m).2.1 Φ' hΦ'
  obtain ⟨fa', rel, a0⟩ := main Φ Φ' hm
  obtain ⟨h₁, hh⟩ := Function.ne_iff.1 hne
  obtain ⟨l, hlv⟩ := hL F E σ B _ _ G.W G₁.W H' _ _ _ _ t.base t.geo.hW cfg.hH' h₁
  exact ⟨Φ, Φ', fa', hm, rel, h₁, l, hlv, a0 h₁ l hlv ▸ mul_ne_zero hC₀ hh⟩
end PositivityTheory.ThKG
