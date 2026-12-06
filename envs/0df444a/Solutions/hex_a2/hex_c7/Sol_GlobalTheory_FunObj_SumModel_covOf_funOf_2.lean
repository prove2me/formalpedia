-- Prove2me | solution 2 for GlobalTheory.FunObj.SumModel.covOf_funOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:21.087338+00:00
-- url     : https://prove2.me/submissions/4ae6cdad-fb03-43b0-91fd-3355f09e92d3

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FrameSignSimple
import Theorems.hex_ec.hex_99.Thm_GlobalTheory_FunObj_SumModel_readOK
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1e.hex_02.Thm_GlobalTheory_FunObj_funForm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SumModel
open GlobalTheory.ChiGrid Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.FunObj.SumModel
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (σ : ι → DomWeight n) (F : VV ℂ σ) : covOf σ (funOf σ F) = F := by
  obtain ⟨Φ, h, -⟩ := funForm (K := ℂ) σ
  have h1 := (h _ _).1 ((readOK σ).1 F)
  have h2 := (h _ _).1 ((readOK σ).2 (funOf σ F))
  exact Φ.injective (h2.symm.trans h1)
end GlobalTheory.FunObj.SumModel
