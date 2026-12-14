-- Prove2me | solution 1 for GlobalTheory.T.homotopy_data_cohomology_base_change
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:27:26.834331+00:00
-- url     : https://prove2.me/submissions/0f0df14d-b50c-421a-af2a-ec719d6d3af8

import Mathlib
import Definitions.hex_1b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomotopyDataCohomologyBaseChange
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_a5.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomotopyDataCohomologyBaseChangeStatement
import Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_DeRham_IsLieImage_baseChange
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_FlagTan_IsDef_baseChange
import Theorems.hex_55.hex_08.Thm_GlobalTheory_FlagTan_IsJacOrd_baseChange
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_FlagTan_IsJacVal_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_FlagTan_IsKS_baseChange
import Theorems.hex_6a.hex_0f.Thm_GlobalTheory_FlagTan_IsShift_baseChange
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_FlagTan_IsTanFrame_baseChange
import Theorems.hex_28.hex_13.Thm_GlobalTheory_FlagTan_IsVert_baseChange
import Theorems.hex_83.hex_73.Thm_GlobalTheory_FlagTan_IsWedgeOrd_baseChange
import Theorems.hex_18.hex_95.Thm_GlobalTheory_FlagTan_IsWedgeVal_baseChange
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
set_option maxHeartbeats 1000000

theorem solution : ∀ (R A B C H S : Type) [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup H] [Module R A] [Module R B] [Module R C] [Module R H] [CommRing S] [Algebra R S] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (j : H →ₗ[R] B) (π : B →ₗ[R] H) (h : B →ₗ[R] A) (h' : C →ₗ[R] B), g ∘ₗ f = 0 → π ∘ₗ j = LinearMap.id → g ∘ₗ j = 0 → π ∘ₗ f = 0 → j ∘ₗ π + f ∘ₗ h + h' ∘ₗ g = LinearMap.id → Nonempty (Hc (f.baseChange S) (g.baseChange S) ≃ₗ[S] S ⊗[R] H) := by
  intro R A B C H S _ _ _ _ _ _ _ _ _ _ _ f g j π h h' hgf hπj hgj hπf hid
  have gen : ∀ {A' B' C' H' : Type} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
      [AddCommGroup H'] [Module S A'] [Module S B'] [Module S C'] [Module S H']
      (F : A' →ₗ[S] B') (G : B' →ₗ[S] C') (J : H' →ₗ[S] B') (P : B' →ₗ[S] H')
      (K : B' →ₗ[S] A') (K' : C' →ₗ[S] B'),
      G ∘ₗ F = 0 → P ∘ₗ J = LinearMap.id → G ∘ₗ J = 0 → P ∘ₗ F = 0 →
      J ∘ₗ P + F ∘ₗ K + K' ∘ₗ G = LinearMap.id → Nonempty (Hc F G ≃ₗ[S] H') := by
    intro A' B' C' H' _ _ _ _ _ _ _ _ F G J P K K' hGF hPJ hGJ hPF hI
    have hJ : ∀ y, J y ∈ LinearMap.ker G := fun y => by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hGJ, LinearMap.zero_apply]
    let φ : H' →ₗ[S] Hc F G :=
      ((LinearMap.range F).comap (LinearMap.ker G).subtype).mkQ ∘ₗ
        J.codRestrict (LinearMap.ker G) hJ
    let ψ : Hc F G →ₗ[S] H' :=
      ((LinearMap.range F).comap (LinearMap.ker G).subtype).liftQ
        (P ∘ₗ (LinearMap.ker G).subtype) (by
          rintro ⟨x, hx⟩ hxr
          rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hxr
          obtain ⟨a, ha⟩ := hxr
          have ha' : F a = x := ha
          change P x = 0
          rw [← ha', ← LinearMap.comp_apply, hPF, LinearMap.zero_apply])
    refine ⟨LinearEquiv.ofLinear ψ φ ?_ ?_⟩
    · ext y
      change P (J y) = y
      rw [← LinearMap.comp_apply, hPJ, LinearMap.id_apply]
    · apply Submodule.linearMap_qext
      ext ⟨x, hx⟩
      change Submodule.Quotient.mk (⟨J (P x), hJ (P x)⟩ : LinearMap.ker G) =
        Submodule.Quotient.mk (⟨x, hx⟩ : LinearMap.ker G)
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨-K x, ?_⟩
      have hx' : G x = 0 := hx
      have e := LinearMap.congr_fun hI x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx',
        map_zero, add_zero] at e
      have e' : J (P x) - x = -F (K x) := by
        calc J (P x) - x = J (P x) - (J (P x) + F (K x)) := by rw [e]
          _ = -F (K x) := by abel
      simp only [map_neg, Submodule.coe_subtype, AddSubgroupClass.coe_sub]
      rw [e']
  refine gen (f.baseChange S) (g.baseChange S) (j.baseChange S) (π.baseChange S)
    (h.baseChange S) (h'.baseChange S) ?_ ?_ ?_ ?_ ?_
  · rw [← LinearMap.baseChange_comp, hgf, LinearMap.baseChange_zero]
  · rw [← LinearMap.baseChange_comp, hπj, LinearMap.baseChange_id]
  · rw [← LinearMap.baseChange_comp, hgj, LinearMap.baseChange_zero]
  · rw [← LinearMap.baseChange_comp, hπf, LinearMap.baseChange_zero]
  · rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_add, ← LinearMap.baseChange_add, hid, LinearMap.baseChange_id]
