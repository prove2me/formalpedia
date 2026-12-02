-- Prove2me | solution 1 for SheetDecomposition.locInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T17:35:03.103195+00:00
-- url     : https://prove2.me/submissions/f2e11d9f-72f4-4767-843e-31ffe540fb53

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
import Theorems.hex_5d.hex_21.Thm_SheetDecomposition_InLevel_congr
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_b1.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallInverse_isOpen_ballDom
import Theorems.hex_4b.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_HmCont_continuous_Hm
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_de.hex_dc.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_refl
import Theorems.hex_f3.hex_3a.Thm_GroundTheory_Automorphic_IsCongr_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_52.hex_04.Thm_SheetDecomposition_near_trivial
import Theorems.hex_15.hex_4a.Thm_SheetDecomposition_reForm_eqv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
namespace SheetDecomposition
theorem _root_.solution : LocInj := by
  intro E _ _ _ H l D Ψ _ j j' n g F Γ hF hΓ t₀ ht₀
  have hO : IsOpen (ballDom F.q) := BallInverse.isOpen_ballDom F.q
  let R : ↥(ballDom F.q) → RiemLat E g D.La := fun t => F.R t.1
  have hP : ∀ v, Continuous fun x => (R x).P v := fun v =>
    continuousOn_iff_continuous_restrict.1 (F.hol.2 v).continuousOn
  have hH : Continuous fun x => (R x).Hm :=
    HmCont.continuous_Hm E g D.La _ R F.form (fun x => F.form_eq _) hP
  have h := near_trivial R hP hH ⟨t₀, ht₀⟩ l.M l.three_le
  rw [nhds_prod_eq] at h
  obtain ⟨A, hA, hA'⟩ := (eventually_prod_self_iff (r := fun x y => ∀ γ : D.La ≃ₗ[𝓞 E] D.La,
    (∀ v, ∃ e, γ v = v + l.M • e) → (∀ u v, reForm (R y) (γ u) (γ v) = reForm (R x) u v) → γ = 1)).1 h
  refine ⟨Subtype.val '' interior A, hO.isOpenMap_subtype_val _ isOpen_interior,
    ⟨_, mem_interior_iff_mem_nhds.2 hA, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨γ, hγ, he⟩
    have hl := hΓ γ hγ
    have hf : ∀ u v, (F.R y.1).form (γ u) (γ v) = (F.R x.1).form u v := fun u v => by
      rw [F.form_eq, F.form_eq]
      rcases hF with e | e
      · rw [e]
        exact hl.1 u v
      · rw [e]
        exact congrArg Neg.neg (hl.1 u v)
    obtain rfl := hA' x (interior_subset hx) y (interior_subset hy) γ hl.congr (reForm_eqv hf he)
    exact (F.univ (F.R y.1) (F.form_eq _) (F.sig _ y.2)).unique ⟨x.2, he⟩ ⟨y.2, LinearEquiv.refl _ _, fun _ => rfl⟩
end SheetDecomposition
