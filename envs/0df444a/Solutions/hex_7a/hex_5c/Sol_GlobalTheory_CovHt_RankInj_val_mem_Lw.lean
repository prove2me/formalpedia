-- Prove2me | solution 1 for GlobalTheory.CovHt.RankInj.val_mem_Lw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:02:34.584081+00:00
-- url     : https://prove2.me/submissions/6e9753b1-d407-4eaf-afa2-08c986650475

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_fc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcZeroCuspSec
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoPowMulExp
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaDictionaryComparison
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CanonicalExponents
import Definitions.hex_46.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentsPeterssonOrthogonalAndMasses
import Definitions.hex_38.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRankLeSections
import Theorems.hex_d1.hex_b6.Thm_GlobalTheory_CovHt_RankInj_val_mem_H0
import Theorems.hex_44.hex_01.Thm_GlobalTheory_CovHt_RankInj_exOf_none
import Theorems.hex_3f.hex_62.Thm_GlobalTheory_AllWt_mem_cuspW
import Theorems.hex_15.hex_67.Thm_GlobalTheory_CuspSecFin_mem_SS_of_mem_holSub
import Theorems.hex_c9.hex_54.Thm_GlobalTheory_FlagMod_exOf_none
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_c1.hex_05.Thm_GlobalTheory_ThetaDictCompare_isUnf_toU
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.RankInj
open GlobalTheory.AllWt GlobalTheory.CovHt.Link
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.CovHt.RankInj
theorem _root_.solution (Φ : s.Flag) (k : s.Comp) (la : GlobalTheory.AllWt.Weight S.Dw) {g : Rul s.Xo κ.c}
    (hg : g ∈ cuspW s.Xo κ.c (unf s) (wtOf S.Dw la 0)) : (Φ.C k).val g ∈ (Φ.C k).Y.H0 ((Φ.C k).Lw la) := by
  have hσ : GoodEmb κ.c κ.σ₀ := rfl
  have hu := s.unf κ.σ₀ hσ
  obtain ⟨h1, h2⟩ := mem_cuspW.1 hg
  exact (val_mem_H0 (Φ.C k) hσ ((GlobalTheory.ThetaDictCompare.isUnf_toU _).2 hu.1) (modelWt (unf s κ.σ₀) (wtOf S.Dw la 0))
    (fun k γ _ => hu.2.2.1 k _ γ) (exOf_none la) h1 (GlobalTheory.CuspSecFin.mem_SS_of_mem_holSub _ _ (h2 _ hσ))).1
end GlobalTheory.CovHt.RankInj
