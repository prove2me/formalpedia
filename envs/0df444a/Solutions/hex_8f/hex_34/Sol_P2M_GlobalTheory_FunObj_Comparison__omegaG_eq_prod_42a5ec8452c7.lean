-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__omegaG_eq_prod_42a5ec8452c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:59:47.629577+00:00
-- url     : https://prove2.me/submissions/efd1357e-8d8a-4beb-8b0f-05d275eea05d

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
open Classical
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution {a b r t j : ℕ} (hr : r ≤ a) (Pg Q : Finset (Pl D.host.E))
    (χ : ℕ → ∀ w : Pl D.host.E, (kP w)ˣ →* ℂˣ) (ξ : ∀ w : Pl D.host.E, (kP w)ˣ →* ℂˣ)
    (y : ∀ w : Pl D.host.E, Matrix (Fin b) (Fin a) (kP w)) (f : Pl D.host.E → ℂ)
    (h0 : ∀ w ∈ Pg, f w ≠ 0 → LowZero a (y w) ∧ ∃ g, TopCond t hr (y w) g)
    (h1 : ∀ w ∈ Pg, LowZero a (y w) → ∀ g, TopCond t hr (y w) g →
      f w = (∏ c ∈ Finset.range j, (χ (c + 1) w (dBlk (blkOf r t) (c + 1) g) : ℂ)) *
        (χ (j + 1) w (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹) :
    omegaG (Formalism.IndefR.Lev.datY a r t j hr Pg Q (LevelP.triv _ _ _) χ ξ .B) (χ (j + 1)) y = ∏ w ∈ Pg, f w := by
  rw [omegaG]
  split_ifs with H
  · have h2 := H.2.choose_spec
    rw [← Finset.prod_coe_sort Pg, Finset.prod_congr rfl fun (w : Pg) _ => h1 w.1 w.2 (H.1 w.1 w.2) (H.2.choose w)
      ⟨h2.1 w, h2.2.1 w, congrFun (Subgroup.mem_bot.1 h2.2.2) w⟩, Finset.prod_mul_distrib]
    exact congrArg (· * _) (one_mul _)
  · refine (Finset.prod_eq_zero_iff.2 (by_contra fun h => H ?_)).symm
    choose h2 g hg using fun w : Pg => h0 w.1 w.2 fun h' => h ⟨w.1, w.2, h'⟩
    exact ⟨fun w hw => h2 ⟨w, hw⟩, g, fun w => (hg w).1, fun w => (hg w).2.1,
      Subgroup.mem_bot.2 (funext fun w => (hg w).2.2)⟩
end GlobalTheory.FunObj.Comparison₂
