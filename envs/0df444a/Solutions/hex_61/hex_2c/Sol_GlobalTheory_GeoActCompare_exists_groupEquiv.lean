-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.exists_groupEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:52.405852+00:00
-- url     : https://prove2.me/submissions/d5f6305c-3bb0-45f7-aacb-e945007b34da

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeModStatement
import Definitions.hex_89.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphismStatement
import Definitions.hex_4f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverseStatement
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProductStatement
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Theorems.hex_0c.hex_1d.Thm_GlobalTheory_GeoActCompare_map_mem_smul_top
import Theorems.hex_94.hex_2b.Thm_GlobalTheory_GeoActCompare_graph_iff
import Theorems.hex_68.hex_39.Thm_GlobalTheory_GeoActCompare_sub_liftLa_mem
import Theorems.hex_28.hex_86.Thm_GlobalTheory_GeoActCompare_redAt_eq_iff
import Theorems.hex_29.hex_66.Thm_GlobalTheory_GeoActCompare_exists_coord
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec
import Theorems.hex_9c.hex_9d.Thm_GlobalTheory_GeoActCompare_chiProd_apply
import Theorems.hex_db.hex_f9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeBasisLifts_chiDetG0_apply
import Theorems.hex_b0.hex_e5.Thm_GlobalTheory_T_completedLattice_stabilizer_iff_basis_integral
import Theorems.hex_87.hex_21.Thm_GlobalTheory_T_level_group_matrix_isomorphism
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory.FormTies (levFull)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.GeoActCompare
theorem _root_.solution (l : Level H) (V : HSp D) {r : ℕ} (hr : V.rank = r) (β : GL (Fin r) (EAf D))
    (hβ : LatticeBasisLifts.IsLatBasis V hr β) (ι₀ : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E))
    (hι : LatEmb V (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι₀))
    (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)) (hP : l.Mb = ∏ w ∈ Pg, w.asIdeal) (hle : ∀ w : ↥Pg, l.Mb ≤ w.1.asIdeal) :
    ∃ ψ : Formalism.L2.DIV.G0 Pg r ≃* LevelLiftConditions.LevGrp Dw l,
      (∀ g κ, LatticeBasisLifts.IsLift V hr β Pg g κ ↔
        LevelLiftConditions.IsLevLift l V (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι₀) (ψ g) κ) ∧
      (∀ (K : Type) [Field K] (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* Kˣ) g,
        chiProd hle χ (LevelLiftConditions.levDet Dw l (ψ g)) = LatticeBasisLifts.chiDetG0 Pg r χ g) ∧
      (∀ g, LatticeBasisLifts.Induces Dw l V hr ι₀ β Pg g (liftLa (ψ g))) ∧
      ∀ g γ, (∃ κ, LatticeBasisLifts.IsLift V hr β Pg g κ) → LatticeBasisLifts.Induces Dw l V hr ι₀ β Pg g γ →
        ∀ a, γ a - liftLa (ψ g) a ∈ l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La) := by
  obtain ⟨φ, hφ⟩ := exists_coord l V hr β hβ _ hι
  obtain ⟨ψ, h1, h2⟩ := GlobalTheory.T.level_group_matrix_isomorphism D.host.E H Dw l Pg hP hle r φ
  have hred : ∀ (g : Formalism.L2.DIV.G0 Pg r) (x : Formalism.L2.DIV.St β),
      (∀ w : ↥Pg, Formalism.L2.DIV.redAt β w.1 x = g w) ↔
        ∀ q, φ (ψ g q) = ((Formalism.L2.DIV.pullFr β x).1.map (resI D.host.F l.Mb (half_ne_bot l))).mulVec (φ q) := by
    intro g x
    have e1 := h1 g ((Formalism.L2.DIV.pullFr β x).1.map (resI D.host.F l.Mb (half_ne_bot l)))
    have e2 := fun w : ↥Pg => redAt_eq_iff β (half_ne_bot l) w.1 (hle w) x (g w)
    exact ⟨fun h => e1.2 fun w => (e2 w).1 (h w), fun h w => (e2 w).2 (e1.1 h w)⟩
  have hlift : ∀ g κ, LatticeBasisLifts.IsLift V hr β Pg g κ ↔
      LevelLiftConditions.IsLevLift l V (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι₀) (ψ g) κ := by
    intro g κ
    have hst := GlobalTheory.T.completedLattice_stabilizer_iff_basis_integral D V r hr β hβ κ
    have hgr := fun h => (hred g ⟨_, h⟩).trans (graph_iff φ _ _ (hφ κ h) (ψ g))
    exact and_congr_right fun _ =>
      ⟨fun ⟨h, hg⟩ => ⟨hst.2 h, (hgr h).1 hg⟩, fun ⟨h, hg⟩ => ⟨hst.1 h, (hgr (hst.1 h)).2 hg⟩⟩
  refine ⟨ψ, hlift, fun K _ χ g => ?_, fun g κ hκ a ha => ?_, fun g γ ⟨κ, hκ⟩ hγ => ?_⟩
  · rw [chiProd_apply, LatticeBasisLifts.chiDetG0_apply]
    exact Finset.prod_congr rfl fun w _ => congrArg (χ w) (h2 g w)
  · exact ((hlift g κ).1 hκ).2.2 a ha _ (map_mem_smul_top _ ha) (liftLa_spec _ a)
  · obtain ⟨h, hg⟩ := hκ.2
    have h3 := sub_liftLa_mem φ _ _ (hφ κ h) (ψ g) ((hred g ⟨_, h⟩).1 hg) γ
    exact h3 (hγ κ hκ)
end GlobalTheory.GeoActCompare
