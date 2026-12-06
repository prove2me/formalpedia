-- Prove2me | solution 2 for GlobalTheory.GeoLevel.ModHalf.action_mod_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:28.362523+00:00
-- url     : https://prove2.me/submissions/93f5abc2-6be4-4e4f-be2d-c9a69875b251

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExistsStatement
import Definitions.hex_7b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruenceStatement
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLatticeMapExists
import Theorems.hex_3f.hex_2c.Thm_GlobalTheory_GeoLevel_ModHalf_mem_of_coprime
import Theorems.hex_c0.hex_78.Thm_GlobalTheory_GeoLevel_ModHalf_map_mem_smul_top
import Theorems.hex_ee.hex_95.Thm_GlobalTheory_GeoLevel_ModHalf_mem_of_finVec
import Theorems.hex_8d.hex_8f.Thm_GlobalTheory_GeoLevel_ModHalf_isLift_mul
import Theorems.hex_2d.hex_bb.Thm_GlobalTheory_GeoLevel_ModHalf_flip_sub
import Theorems.hex_c1.hex_48.Thm_GlobalTheory_GeoLevel_ModHalf_cocycle
import Theorems.hex_59.hex_87.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeBasisLifts_isLift_one
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LevStab_map_mem_smul_top
import Theorems.hex_ca.hex_b6.Thm_GlobalTheory_Member_AALev_congruences_agree
import Theorems.hex_b6.hex_78.Thm_GlobalTheory_SW_Base_mem_of_coprime
import Theorems.hex_56.hex_c5.Thm_GlobalTheory_SmallExtLift_Rel_cocycle
import Theorems.hex_f4.hex_5e.Thm_GlobalTheory_T_level_group_lift_exists
import Theorems.hex_26.hex_cd.Thm_GlobalTheory_T_level_lift_finite_congruence
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel GlobalTheory.GeoLevel.ModHalf
set_option maxHeartbeats 1600000
namespace GlobalTheory.GeoLevel.ModHalf
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (l : Level H) (V : HSp D) (r : ℕ) (hr : V.rank = r) (β : GL (Fin r) (EAf D)) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)), IsLatBasis V hr β → (∀ w, w ∈ Pg ↔ l.Mb ≤ w.asIdeal) → ∀ (Dw : Datum H) (ι₀ : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E)), LatEmb V (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι₀) → ∀ γ : Formalism.L2.DIV.G0 Pg r → Dw.La →ₗ[𝓞 D.host.E] Dw.La, (∀ g, Induces Dw l V hr ι₀ β Pg g (γ g)) → (∀ a, γ 1 a - a ∈ l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La)) ∧ ∀ g h a, γ (g * h) a - γ g (γ h a) ∈ l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La) := by
  intro D H l V r hr β Pg hβ hPg Dw ι₀ hι γ hγ
  refine ⟨fun a => ?_, fun g h a => ?_⟩
  · refine mem_of_coprime l.coprime (γ 1 - LinearMap.id) (fun a ha => ?_) a
    obtain ⟨w, hw, e⟩ := hγ 1 1 (isLift_one V hr β Pg) a ha
    rw [map_one, Units.val_one, Matrix.one_mulVec] at e
    exact mem_of_finVec l V _ hι (γ 1 a) a (-w) (neg_mem hw) (flip_sub l.M e)
  · refine mem_of_coprime l.coprime (γ (g * h) - γ g ∘ₗ γ h) (fun a ha => ?_) a
    obtain ⟨κ, hκ⟩ := GlobalTheory.T.level_group_lift_exists D H l V r hr β Pg hβ hPg g
    obtain ⟨κ', hκ'⟩ := GlobalTheory.T.level_group_lift_exists D H l V r hr β Pg hβ hPg h
    obtain ⟨w₁, hw₁, e₁⟩ := hγ h κ' hκ' a ha
    obtain ⟨w₂, hw₂, e₂⟩ := hγ g κ hκ (γ h a) (map_mem_smul_top (γ h) ha)
    obtain ⟨w₃, hw₃, e₃⟩ := hγ (g * h) (κ * κ') (isLift_mul hκ hκ') a ha
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec] at e₃
    have hk := (GlobalTheory.Member.AALev.congruences_agree D V κ).1.2
      ((GlobalTheory.T.level_lift_finite_congruence D H l V r hr β Pg hβ hPg).1 g κ hκ) w₁ hw₁
    exact mem_of_finVec l V _ hι (γ (g * h) a) (γ g (γ h a)) _ (sub_mem (add_mem hk hw₂) hw₃)
      (cocycle (Matrix.mulVecLin (finHom V κ).1).toAddMonoidHom l.M e₁ e₂ e₃)
end GlobalTheory.GeoLevel.ModHalf
