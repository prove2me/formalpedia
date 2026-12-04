-- Prove2me | solution 1 for GlobalTheory.Dict.Setup.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:23:04.456961+00:00
-- url     : https://prove2.me/submissions/7c20d828-4f0f-48b2-a9bf-909332d9f11d

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_72.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsMoveMarked
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatchStatement
import Definitions.hex_e2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkingsStatement
import Definitions.hex_9b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComponentEqOfMatchedLatticesMarkingsStatement
import Definitions.hex_c4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsComponentsLatticesMovedToLevelFamily
import Theorems.hex_bc.hex_f3.Thm_GlobalTheory_Dict_Setup_mem_of_gens
import Theorems.hex_0a.hex_d3.Thm_GlobalTheory_Dict_Setup_exists_glue_gens
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_40.hex_b3.Thm_GlobalTheory_Dict_Stab_cop_mono
import Theorems.hex_1f.hex_91.Thm_GlobalTheory_Dict_TieModel_cong_mono
import Theorems.hex_2b.hex_ce.Thm_GlobalTheory_Dict_TieModel_exists_gens
import Theorems.hex_64.hex_14.Thm_GlobalTheory_Dict_exists_move_marked
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_c5.hex_28.Thm_GlobalTheory_SW_Lev_lin_apply
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_SW_Lev_mem_of_loc
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Setup
open GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X X' : Data E r}
variable {M : Type} [AddCommGroup M] [Module (𝓞 E) M] {𝔞 𝔟 : Ideal (𝓞 E)}
namespace GlobalTheory.Dict.Setup
theorem _root_.solution (D : SW.Level X) (hm : D.𝔪 = 𝔞 * 𝔟) (hc : IsCoprime 𝔞 𝔟) (hΛ : SelfD X X.Λ) {L : Lt E r}
    (hL : SelfD X L) {δ : M →ₗ[𝓞 E] (Fin r → E)} (hδ : ∀ a, δ a ∈ L) (hon : L ≤ LinearMap.range δ ⊔ 𝔞 • L)
    {b : Fin r → M} (hb : Submodule.span (𝓞 E) (Set.range b) ⊔ 𝔞 • (⊤ : Submodule (𝓞 E) M) = ⊤)
    {p : 𝓞 E} (hp : IsCoprime (Ideal.span {p}) 𝔞) :
    ∃ ga : GL (Fin r) E, IsUn X ga ∧ mapL ga L ∈ D.lats ∧ ∀ i, Cong X 𝔞 (p • lin ga (δ (b i))) (D.β i) := by
  have hle : D.𝔪 ≤ 𝔞 := hm.le.trans Ideal.mul_le_left
  have h0 : 𝔟 ≠ ⊥ := fun e => D.ne_bot (by rw [hm, e, Ideal.mul_bot])
  obtain ⟨w, hw, hw'⟩ := TieModel.exists_gens h0 r L hL.1
  obtain ⟨u, hu, h1, h2⟩ := exists_glue_gens hc (v := fun i => p • δ (b i)) (fun i => L.smul_mem _ (hδ _)) hw
    (fun N hN h => hon.trans (sup_le (by
      rintro _ ⟨a, rfl⟩
      exact mem_of_gens hδ hN hb (fun i => mem_of_loc (hδ _) hN ⟨p, hp, h i⟩) a) hN)) hw'
  obtain ⟨ga, hun, hl, hcg⟩ := exists_move_marked E r X D L u hΛ hL hu (hm ▸ h2)
  refine ⟨ga, hun, hl, fun i => cong_trans ?_ (TieModel.cong_mono hle (hcg i))⟩
  obtain ⟨-, s, hs, hLΛ, -⟩ := hl
  refine ⟨s, Stab.cop_mono hle hs.of_mul_right_left, ?_⟩
  rw [← lin_apply, ← map_smul, ← map_sub]
  exact smul_map_mem (lin ga) (fun v hv => hLΛ _ ⟨v, hv, rfl⟩) (h1 i)
end GlobalTheory.Dict.Setup
