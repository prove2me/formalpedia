-- Prove2me | solution 1 for GlobalTheory.SmallerParahoric.exists_mem_smaller
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:37.913742+00:00
-- url     : https://prove2.me/submissions/abc4f3af-2daf-4d73-9999-eea228fb3fb1

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_0a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSmallerParahoricLevelModFirstBlocks
import Theorems.hex_f7.hex_cd.Thm_GlobalTheory_SmallerParahoric_exists_cut
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_9a.hex_ab.Thm_Formalism_L2_DIV_lev_le_parLev
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_0f.hex_79.Thm_GlobalTheory_GoodPrimes_eq_or_conj_of_under_eq
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SmallerParahoric
open GlobalTheory.LevelProduct
set_option maxHeartbeats 1600000
namespace GlobalTheory.SmallerParahoric
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)), IsSDFrame V β Λ 1 → ∀ (L : LevDat D.host.E ℂ V.rank) (Q' : Finset (Pl D.host.E)) (xq : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ), L.Q ⊆ Q' → (∀ PP ∈ L.Pg, ∀ PP' ∈ Q', PP ≠ PP' ∧ ¬ Formalism.IndefR.Lev.IsConjPl PP PP' ∧ ¬ Formalism.IndefR.Lev.IsConjPl PP' PP) → ∀ g ∈ (levEnv V β L).Q, ∃ g' ∈ (levEnv V β { L with Q := Q', xq := xq }).Q, g⁻¹ * g' ∈ (levEnv V β L).J := by
  classical
  intro D V β Λ _ L Q' xq hQ hoff g hg
  obtain ⟨_, h, rfl⟩ := g
  have hh : Lev.finE V h ∈ lev D.sp.cm V.gram β (Lev.flagL L) := hg
  obtain ⟨-, hS, hP, hq⟩ := mem_parLev.1 (lev_le_parLev hh)
  obtain ⟨k, hk, hr⟩ := exists_cut V β h hS (L.Pg.image fun PP => PP.under (𝓞 D.host.F))
  have h1 : ∀ PP ∈ L.Pg, redFn β PP (Lev.finE V k) = redFn β PP (Lev.finE V h) := fun PP hPP =>
    (hr PP).1 (Finset.mem_image_of_mem _ hPP)
  have h2 : ∀ PP ∈ Q', redFn β PP (Lev.finE V k) = 1 := fun PP' hPP' => (hr PP').2 fun hm => by
    obtain ⟨PP, hPP, e⟩ := Finset.mem_image.1 hm
    obtain ⟨a, b, -⟩ := hoff PP hPP PP' hPP'
    rcases GlobalTheory.GoodPrimes.eq_or_conj_of_under_eq e.symm with e' | e'
    · exact a e'.symm
    · refine b ?_
      rw [e']
      exact fun c hc => ⟨Formalism.DivisionValues.cO _ c, Ideal.mem_map_of_mem _ hc, rfl⟩
  have hS' : Lev.finE V h⁻¹ ∈ St β := by rw [MonoidHom.map_inv]; exact Subgroup.inv_mem _ hS
  have h3 : ∀ PP, redFn β PP (Lev.finE V (h⁻¹ * k)) = (redFn β PP (Lev.finE V h))⁻¹ * redFn β PP (Lev.finE V k) :=
    fun PP => by rw [MonoidHom.map_mul, redFn_mul hS' hk, MonoidHom.map_inv, redFn_inv hS]
  have A : Lev.finE V k ∈ lev D.sp.cm V.gram β (Lev.flagL { L with Q := Q', xq := xq }) := by
    refine mem_lev.2 ⟨mem_parLev.2 ⟨GlobalTheory.LevSplit.finE_mem_UA V k, hk, fun PP hPP => ?_, fun PP hPP => ?_⟩,
      Subgroup.mem_top _⟩
    · rw [h1 PP hPP]; exact hP PP hPP
    · rw [h2 PP hPP]; exact Subgroup.one_mem _
  have B : Lev.finE V (h⁻¹ * k) ∈ lev D.sp.cm V.gram β (Lev.flag1L L) := by
    refine mem_lev.2 ⟨mem_parLev.2 ⟨GlobalTheory.LevSplit.finE_mem_UA V _, ?_, fun PP hPP => ?_, fun PP hPP => ?_⟩, ?_⟩
    · rw [MonoidHom.map_mul]; exact Subgroup.mul_mem _ hS' hk
    · rw [h3, h1 PP hPP, inv_mul_cancel]; exact Subgroup.one_mem _
    · rw [h3, h2 PP (hQ hPP), mul_one]; exact Subgroup.inv_mem _ (hq PP hPP)
    · have e : rTup β (Lev.flag1L L) (Lev.finE V (h⁻¹ * k)) = 1 := by
        funext PP
        show upperLeftBlock L.hr (redFn β PP.1 (Lev.finE V (h⁻¹ * k))) = 1
        rw [h3, h1 PP.1 PP.2, inv_mul_cancel]; exact blockDiagonalExtendByOnePrimeField_one _ _
      rw [e]; exact Subgroup.one_mem _
  refine ⟨(finHom V).rangeRestrict k, A, ?_⟩
  have e : (⟨finHom V h, h, rfl⟩ : Bridge.Gf V)⁻¹ * (finHom V).rangeRestrict k = (finHom V).rangeRestrict (h⁻¹ * k) := by
    apply Subtype.ext
    exact ((MonoidHom.map_mul (finHom V) _ _).trans (congrArg (· * finHom V k) (MonoidHom.map_inv (finHom V) h))).symm
  rw [e]
  exact B
end GlobalTheory.SmallerParahoric
