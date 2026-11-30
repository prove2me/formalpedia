-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.surj_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:50:09.272685+00:00
-- url     : https://prove2.me/submissions/53b48ec8-6840-415a-b993-2751847a82f3

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
import Theorems.hex_be.hex_0d.Thm_PositivityTheory_HtPt_Sgp_qq_mk
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution {N : Type} [AddCommGroup N] {M : Submodule R (N → C)} {p g : ℕ} (Dv : M →ₗ[R] LieDualModP p R g)
    (S : Set (Fin g → R)) (hS : Submodule.span R S = ⊤)
    (hs : ∀ u ∈ S, ∃ f : M, f.1 0 = 0 ∧ Dv f = Submodule.Quotient.mk u) :
    Function.Surjective (qq p R g ∘ₗ Dv ∘ₗ Submodule.inclusion (aug_le M)) := by
  rw [← LinearMap.range_eq_top]
  set L : (Fin g → R) →ₗ[R] (Fin g → R ⧸ Ideal.span {(p : R)}) :=
    qq p R g ∘ₗ (Ideal.span {(p : R)} • (⊤ : Submodule R (Fin g → R))).mkQ with hL
  have hLu : ∀ u, L u = fun k => Ideal.Quotient.mk _ (u k) := by
    intro u
    simp only [hL, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    exact qq_mk p g u
  have hLs : Function.Surjective L := fun w =>
    ⟨fun k => (Ideal.Quotient.mk_surjective (w k)).choose, by
      rw [hLu]
      funext k
      exact (Ideal.Quotient.mk_surjective (w k)).choose_spec⟩
  have key : Submodule.map L (Submodule.span R S) ≤
      LinearMap.range (qq p R g ∘ₗ Dv ∘ₗ Submodule.inclusion (aug_le M)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨f, hf0, hf⟩ := hs u hu
    have hfa : f.1 ∈ augIdeal M := by
      show f.1 ∈ M ⊓ LinearMap.ker (LinearMap.proj 0)
      exact Submodule.mem_inf.2 ⟨f.2, LinearMap.mem_ker.2 hf0⟩
    refine ⟨⟨f.1, hfa⟩, ?_⟩
    have hinc : Submodule.inclusion (aug_le M) ⟨f.1, hfa⟩ = f := rfl
    simp only [LinearMap.coe_comp, Function.comp_apply, hinc, hf, hL, Submodule.mkQ_apply]
  rw [hS, ← LinearMap.range_eq_map, LinearMap.range_eq_top.2 hLs] at key
  exact eq_top_iff.2 key
end PositivityTheory.HtPt.Sgp
