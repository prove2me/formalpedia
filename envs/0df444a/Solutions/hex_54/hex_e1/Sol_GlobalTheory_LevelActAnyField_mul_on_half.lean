-- Prove2me | solution 1 for GlobalTheory.LevelActAnyField.mul_on_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:45:15.021966+00:00
-- url     : https://prove2.me/submissions/5b953dd5-74cf-4feb-b614-d256e20b702d

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_36.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelMoveModuliUniqueUniversalTriple
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_dc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCoefficientCompatibility
import Theorems.hex_b3.hex_f8.Thm_GlobalTheory_LevelActAnyField_eq_one_of_full_upper_block_eq_one
import Theorems.hex_20.hex_d3.Thm_GlobalTheory_LevelActAnyField_comb_gen
import Theorems.hex_eb.hex_e4.Thm_GlobalTheory_LevelActAnyField_stab_of_St
import Theorems.hex_8c.hex_e0.Thm_GlobalTheory_LevelActAnyField_cong_of_princ
import Theorems.hex_1a.hex_77.Thm_GlobalTheory_LevelActAnyField_finVec_sub
import Theorems.hex_79.hex_88.Thm_GlobalTheory_LevelActAnyField_exists_div_lat
import Theorems.hex_80.hex_58.Thm_Formalism_IndefR_Lev_lift_div_mem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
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
open GlobalTheory GlobalTheory.LevelActAnyField
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV
  Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.Pj GlobalTheory.Member GlobalTheory.LevSplit
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LevelActAnyField
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (h : IsSDFrame V β Λ 1)
    (L : LevDat D.host.E ℂ V.rank) (hL : V.rank = L.r)
    {J : Ideal (𝓞 D.host.E)} {M : ℕ} (hIJ : (∏ PP ∈ L.Pg, PP.asIdeal) * J = Ideal.span {(M : 𝓞 D.host.E)})
    (hM : M ≠ 0) {La : Type} [AddCommGroup La] [Module (𝓞 D.host.E) La]
    {ι : La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)} (hι : LatEmb V ι) {G : Type} [Group G] (eG : G →* G0 L.Pg L.r)
    (lev : G → La →ₗ[𝓞 D.host.E] La)
    (hlev : ∀ g, ∃ κ, IsLevelLift V β L (eG g) κ ∧
      ∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ∃ w ∈ latGHat V 1,
        finVec V (ι (lev g a)) - (finHom V κ).1.mulVec (finVec V (ι a)) = M • w) :
    (∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ∃ b, lev 1 a - a = M • b) ∧
      ∀ g g', ∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ∃ b, lev (g * g') a - lev g (lev g' a) = M • b := by
  choose κ hκ hk using hlev
  have hmem : ∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ι a ∈ J • latG V 1 := fun a ha => by
    have := Submodule.mem_map_of_mem (f := ι) ha
    rwa [Submodule.map_smul'', Submodule.map_top, hι.2] at this
  have triv : ∀ k : GA D V, finE V k ∈ parLev D.sp.cm V.gram β L → rTup β L (finE V k) = 1 →
      ∀ a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La), ∃ w ∈ latGHat V 1,
        (finHom V k).1 *ᵥ finVec V (ι a) - finVec V (ι a) = M • w := fun k h1 h2 a ha =>
    cong_of_princ h L.Pg hIJ (parLev_St h1) (fun PP hP => eq_one_of_full_upper_block_eq_one L.hr hL (congrFun h2 ⟨PP, hP⟩)) _ (hmem a ha)
  refine ⟨fun a ha => ?_, fun g g' a ha => ?_⟩
  · obtain ⟨w, hw, e⟩ := hk 1 a ha
    obtain ⟨w', hw', e'⟩ := triv (κ 1) (hκ 1).2.1 ((hκ 1).2.2.trans (map_one eG)) a ha
    refine exists_div_lat hι hM (add_mem hw hw') ?_
    rw [map_sub, finVec_sub, smul_add, ← e, ← e', sub_add_sub_cancel]
  · have ha' : lev g' a ∈ J • (⊤ : Submodule (𝓞 D.host.E) La) := by
      have := Submodule.mem_map_of_mem (f := lev g') ha
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    have hp : finE V (κ g * κ g') ∈ parLev D.sp.cm V.gram β L := by
      rw [map_mul]; exact mul_mem (hκ g).2.1 (hκ g').2.1
    have hl : IsLevelLift V β L (eG (g * g')) (κ g * κ g') :=
      ⟨mul_mem (hκ g).1 (hκ g').1, hp, by
        rw [map_mul, rTup_mul (hκ g).2.1 (hκ g').2.1, (hκ g).2.2, (hκ g').2.2, map_mul]⟩
    have hd := lift_div_mem hl (hκ (g * g'))
    obtain ⟨w₁, hw₁, e₁⟩ := hk (g * g') a ha
    obtain ⟨w₂, hw₂, e₂⟩ := hk g _ ha'
    obtain ⟨w₃, hw₃, e₃⟩ := hk g' a ha
    obtain ⟨w₄, hw₄, e₄⟩ := triv _ hd.2.1 hd.2.2 a ha
    have hU : (finHom V (κ g)).1 * (finHom V (κ g')).1 * (finHom V ((κ g * κ g')⁻¹ * κ (g * g'))).1 =
        (finHom V (κ (g * g'))).1 := by
      refine congrArg Units.val (a₁ := finHom V (κ g) * finHom V (κ g') * finHom V ((κ g * κ g')⁻¹ * κ (g * g'))) ?_
      rw [← (finHom V).map_mul, ← (finHom V).map_mul, mul_inv_cancel_left]
    have hw₅ := stab_of_St h (parLev_St hp) _ hw₄
    have hK : (finHom V (κ g * κ g')).1 = (finHom V (κ g)).1 * (finHom V (κ g')).1 :=
      congrArg Units.val ((finHom V).map_mul _ _)
    rw [hK] at hw₅
    refine exists_div_lat hι hM (sub_mem (sub_mem (add_mem hw₁ hw₅) hw₂)
      (stab_of_St h (parLev_St (hκ g).2.1) _ hw₃)) ?_
    exact ((congrArg (finVec V) (ι.map_sub _ _)).trans (finVec_sub V _ _)).trans
      (comb_gen _ _ _ _ hU M _ _ _ _ _ _ _ _ e₁ e₂ e₃ e₄)
end GlobalTheory.LevelActAnyField
