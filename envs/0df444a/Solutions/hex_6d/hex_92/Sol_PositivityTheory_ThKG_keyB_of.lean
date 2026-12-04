-- Prove2me | solution 1 for PositivityTheory.ThKG.keyB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:42:38.456883+00:00
-- url     : https://prove2.me/submissions/12894055-cabd-4319-8c74-467f545bdda0

import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Theorems.hex_e8.hex_c0.Thm_PositivityTheory_ThKG_alg_B
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
theorem _root_.solution (h0 : EvZero) (hc : EvCone) (hs : StabEx) (c0 : CTBigZero) (c1 : CTSmallCone) (hl : LocB') (hL : LeviEx) :
    ∃ e₁ e₂ s, KeyB e₁ e₂ s := by
  obtain ⟨e₁, e₂, s, hl⟩ := hl
  refine ⟨e₁, e₂, s, fun F E _ _ _ _ _ σ B a b G G₁ H H' cfg R R₁ => ?_⟩
  by_cases hw : ∃ X om om' om₁ om₁', IsTriple B G X om om' ∧ IsTriple B G₁ X om₁ om₁'
  swap
  · exact ⟨1, one_ne_zero, fun X om om' Rf om₁ om₁' Rf₁ m m₁ => (hw ⟨X, om, om', om₁, om₁', m.triple, m₁.triple⟩).elim⟩
  obtain ⟨X₀, o, o', o₁, o₁', t, t₁⟩ := hw
  obtain ⟨⟨e, he⟩, hon⟩ := h0 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (pairV t) _ G₁.V G₁.W H' _ _ G₁.M cfg.eV cfg.hH' t₁.geo.hM
  obtain ⟨-, e', he'⟩ := hc F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (pairV' t) _ _ G₁.V' G₁.W H H' _ _ _ _ G₁.M' cfg.hH cfg.hH' t₁.geo.hM'
  obtain ⟨K, μK, μ, hK, -, hμK, hμ⟩ := hs F E σ B _ G.V' _ _ t.base t.geo.hV'
  obtain ⟨C₀, hC₀, k0⟩ := c0 F E σ B a b G G₁ H H' cfg e he
  obtain ⟨C₁, hC₁, k1⟩ := c1 F E σ B a b G G₁ H H' cfg e' he' K μK μ hK hμK hμ
  obtain ⟨C₂, hC₂, k2⟩ := hl F E σ B a b G G₁ H H' cfg R R₁ e e' he he' K μK μ hK hμK hμ
  refine ⟨C₂ * C₁ / C₀, div_ne_zero (mul_ne_zero hC₂ hC₁) hC₀, fun X om om' Rf om₁ om₁' Rf₁ m m₁ hB => ⟨?_, ?_⟩⟩
  · intro c₁ hc₁ Φ Φ' hΦ' hm fa fb fa' fb' sp sp' h₁ l hlv
    have a0 := k0 X om om' om₁ om₁' m.triple m₁.triple Φ (polMatch_mem hm).1 fa fb sp h₁ l hlv 1
    have a1 := k1 X om om' om₁ om₁' m.triple m₁.triple Φ' ⟨(polMatch_mem hm).2, hΦ'⟩ fa' fb' sp' h₁ l hlv 1
    obtain ⟨so, pm⟩ := k2 X om om' Rf om₁ om₁' Rf₁ m m₁ hB Φ Φ' hΦ' hm
    have a2 := hc₁ _ _ so pm h₁
    rw [I_smul] at a2
    rw [mul_one, Prod.mk_one_one, map_one, Module.End.one_apply] at a0 a1
    rw [a0, a1]
    exact alg_B hC₀ a2
  · have hlt : G₁.p + G₁.q < G.p + G.q := by have := cfg.ep; have := cfg.eq; omega
    obtain ⟨-, ⟨Φ₁, h1, hne⟩, -⟩ := hB F E σ B _ _ G₁ X om₁ om₁' R₁ Rf₁ m₁ hlt
    rw [← hon e he] at h1
    obtain ⟨Φ, hΦ, rfl⟩ := h1
    refine ⟨Φ, hΦ, fun fa fb sp => ?_⟩
    obtain ⟨h₁, hh⟩ := Function.ne_iff.1 hne
    obtain ⟨l, hlv⟩ := hL F E σ B _ _ G.W G₁.W H' _ _ _ _ t.base t.geo.hW cfg.hH' h₁
    have a0 := k0 X om om' om₁ om₁' m.triple m₁.triple Φ hΦ fa fb sp h₁ l hlv 1
    rw [mul_one, Prod.mk_one_one, map_one, Module.End.one_apply] at a0
    exact ⟨h₁, l, hlv, a0 ▸ mul_ne_zero hC₀ hh⟩
end PositivityTheory.ThKG
