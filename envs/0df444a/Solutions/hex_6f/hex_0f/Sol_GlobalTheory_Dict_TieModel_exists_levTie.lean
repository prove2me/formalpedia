-- Prove2me | solution 1 for GlobalTheory.Dict.TieModel.exists_levTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:13:50.637887+00:00
-- url     : https://prove2.me/submissions/0760719b-6f06-4b92-aa3f-bd9d714eca95

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
import Theorems.hex_2b.hex_ce.Thm_GlobalTheory_Dict_TieModel_exists_gens
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_Dict_TieModel_span_of_map
import Theorems.hex_7f.hex_cc.Thm_GlobalTheory_Dict_TieModel_red_iff
import Theorems.hex_4b.hex_21.Thm_GlobalTheory_Dict_TieModel_mem_congGrp
import Theorems.hex_02.hex_67.Thm_GlobalTheory_Dict_TieModel_image_upper
import Theorems.hex_2d.hex_cd.Thm_GlobalTheory_SW_Lev_le_loc
import Theorems.hex_43.hex_75.Thm_GlobalTheory_SW_Lev_span_lats
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open GlobalTheory.SW.Lev
open Formalism.L2.Pj
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {r n : ℕ} {X : Data E r}
variable {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Dict.TieModel
theorem _root_.solution (d : DeltaDat Xo c n) (σ : c.F →+* ℂ) (hI : d.l₂.Mb = l.Mb * d.I)
    (hc : IsCoprime (Mfr l) (Jd d)) (X : Data E (Dw.p + Dw.q)) (hn : Dw.p + Dw.q ≤ n) :
    ∃ D : SW.Level X, LevTie d σ (spanInd d) D hn := by
  have := Dw.fin
  have := Dw.proj
  have hp : Mfr d.l₂ = Mfr l * Jd d := by rw [Mfr, hI, Ideal.map_mul]; rfl
  have hle : Mfr d.l₂ ≤ Mfr l := hp.le.trans Ideal.mul_le_left
  have h0 : Mfr d.l₂ ≠ ⊥ := fun e => by
    have := m_mem d.l₂
    rw [e, Ideal.mem_bot, Nat.cast_eq_zero] at this
    have := d.l₂.three_le
    omega
  obtain ⟨β, h1, h2⟩ := exists_gens h0 _ X.Λ X.Λ_fg
  refine ⟨mkLevel X d.l₂ hle β h1 h2, rfl, hp, hc, rfl, mem_congGrp hle, fun _ _ => rfl, ?_⟩
  intro L hL δ hδ hon
  refine ⟨1, norm_one, fun xs y hup hlow => ?_⟩
  have key := red_iff (mkLevel X d.l₂ hle β h1 h2) hp hc hL (fun i => hδ _) (fun i => (hup i).1)
    (fun i => (hup i).2)
  set S := Submodule.span (𝓞 E) (Set.range fun i => xs (Fin.castLE hn i)) with hS
  have e1 : Submodule.span (𝓞 E) (Set.range fun i => δ (xs (Fin.castLE hn i))) = S.map δ := by
    rw [hS, Submodule.map_span, ← Set.range_comp]; rfl
  have e2 : Submodule.span (𝓞 E) ((fun b => (Submodule.Quotient.mk (xs b) : LaJ Xo c d)) ''
      {b | b.val < Dw.p + Dw.q}) = ⊤ ↔ S ⊔ Jd d • ⊤ = ⊤ := by
    rw [image_upper hn, sup_comm, ← Submodule.map_mkQ_eq_top, hS, Submodule.map_span, ← Set.range_comp]
    rfl
  have e3 : S ⊔ Jd d • ⊤ = ⊤ ↔ L ≤ loc (Jd d) (S.map δ ⊔ Jd d • L) := by
    refine ⟨fun h => le_trans ?_ (le_loc _), span_of_map Dw.rank hL.1.1 (span_lats hL) hδ hon⟩
    refine hon.trans (sup_le ?_ le_sup_right)
    rw [LinearMap.range_eq_map, ← h, Submodule.map_sup, Submodule.map_smul'']
    exact sup_le_sup_left (Submodule.smul_mono le_rfl (by rintro _ ⟨a, -, rfl⟩; exact hδ a)) _
  rw [e1, ← e3, ← e2] at key
  rw [one_mul, spanInd, datF]
  split_ifs with a b b
  · rw [map_one]; rfl
  · obtain ⟨k, hk, hk'⟩ := key.2 a
    exact (b ⟨⟨⟨k, (mem_congGrp hle k).2 hk⟩, hk'⟩, hlow⟩).elim
  · obtain ⟨k, hk⟩ := b.1
    exact (a (key.1 ⟨k.1, (mem_congGrp hle k.1).1 k.2, hk⟩)).elim
  · simp
end GlobalTheory.Dict.TieModel
