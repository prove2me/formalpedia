-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.cong_of_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:05:02.677031+00:00
-- url     : https://prove2.me/submissions/81deffa1-d8df-4715-9f1f-953ab0ff082c

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_98.hex_61.Thm_GlobalTheory_Dict_SumFree_smul_tens
import Theorems.hex_85.hex_23.Thm_GlobalTheory_Dict_SumFree_rows_loc
import Theorems.hex_d9.hex_28.Thm_GlobalTheory_Dict_SumFree_exists_one
import Theorems.hex_e6.hex_6b.Thm_GlobalTheory_Dict_SumFree_cong_zero
import Theorems.hex_6a.hex_26.Thm_GlobalTheory_Dict_SumFree_conj_smul_sh
import Theorems.hex_23.hex_78.Thm_GlobalTheory_SW_Lev_loc_loc
import Theorems.hex_56.hex_29.Thm_GlobalTheory_SW_RecSum_near_of_mem
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_SW_RecSum_tens_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {D : SW.Level X} {M : ℕ} {𝔐 𝔍 𝔞 : Ideal (𝓞 E)} {α : 𝓞 E} {Λ Λ' Λ'' : Lt E n}
  {L N : Lt E r} {y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (hM : (M : 𝓞 E) ∈ D.𝔪) (hΛ' : Λ' ∈ Vset E n M) (hL : L ∈ D.lats)
    (hy : y ∈ tens Λ' (D.sh L)) (k : Fin n) : Cong X D.𝔪 (y k) 0 := by
  obtain ⟨c, hc, -, hc'⟩ := exists_one D.cop.symm
  exact cong_zero.2 (Lev.loc_loc hc' (rows_loc hΛ' hM (near_of_mem hL)
    (tens_mono _ conj_smul_sh (smul_tens hΛ' hc hy)) k))
end GlobalTheory.Dict.SumFree
