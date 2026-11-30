-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.projLieSelf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:56:14.850905+00:00
-- url     : https://prove2.me/submissions/751b4756-5a10-42fc-8be7-64161be1619a

import Definitions.hex_76.hex_eb.Def_Formalism_LocalToGlobal_CharacterGerms_ProjFBOfEig
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
import Theorems.hex_5d.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_ProjLieSelf_keySelf
import Theorems.hex_c5.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLie_linAct_eq
import Theorems.hex_54.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLie_proj_core
import Theorems.hex_ab.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePSplit_split_holds
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePLie RowTiePSplit RowTiePKey
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hE : KeyEigSt) : ProjLieSelfSt := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p ε hε hε1 hεx e he v
  obtain ⟨e0, hidem, hcomm⟩ := proj_core Y ε hε e he
  have hinj : Function.Injective (fun c : ZMod d => p.em c) := by
    intro c c' h
    by_contra hne
    obtain ⟨x, hx⟩ := p.em_sep c c' hne
    have h2 : p.em c = p.em c' := h
    rw [h2, sub_self, AddValuation.map_zero] at hx
    simp at hx
  have hPP : linM e * linM e = linM e := by rw [← lin_comp1 e0, hidem]
  have hPM : ∀ x, linM e * linHom Y x = linHom Y x * linM e := fun x => by
    show linM e * linM (Y.B.A.act x) = linM (Y.B.A.act x) * linM e
    rw [← lin_comp1 (Y.B.A.const x), ← lin_comp1 e0, hcomm x]
  obtain ⟨w, hw, hwe⟩ := split_holds C O dd (ZMod d) (linHom Y) (linM e) (fun c => p.em c) hPP hPM hinj
    (fun x => ProjLieSelf.keySelf hE Y p ε hε hε1 hεx e he x) v
  have hb : ∀ c, ∃ b : I0 → C, (∀ c', p.ty0 c' ≠ c → b c' = 0) ∧ w c = ∑ c', b c' • p.e c' := fun c =>
    p.e_full c (w c) fun x => by rw [linAct_eq]; exact hwe c x
  choose b _ hbw using hb
  refine ⟨fun c' => ∑ c, b c c', ?_⟩
  rw [linAct_eq, hw]
  simp_rw [hbw, Finset.sum_smul]
  exact Finset.sum_comm
end Formalism.L2.FormalSeriesBounds
