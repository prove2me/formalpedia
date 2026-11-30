-- Prove2me | solution 1 for GlobalTheory.ThetaValueCont.continuousAt_frame_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:19.065684+00:00
-- url     : https://prove2.me/submissions/d1a1130c-a1c4-4e89-9baf-cc20024c7a06

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_66.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalOfWeil
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRelativeExpOfParts
import Definitions.hex_42.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LatContMapContinuous
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_e5.hex_ae.Thm_GlobalTheory_CanTh_thetaChar_eq_theta
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_36.hex_55.Thm_GlobalTheory_LocalLift_hol_differentiableAt
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_72.hex_24.Thm_GlobalTheory_ThetaFamily_thetaChar_family
import Theorems.hex_2c.hex_4a.Thm_GlobalTheory_ThetaPoint_half_char_unique
import Theorems.hex_73.hex_05.Thm_GlobalTheory_ThetaValueCont_continuousAt_constant
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_eb.hex_ab.Thm_P2M_GlobalTheory_ThetaGroupFrame_valAt__unit_ne_zero_1f417e79e6fc
import Theorems.hex_02.hex_71.Thm_P2M_GlobalTheory_valAt__unit_ne_zero_54a31b83d959
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.ThetaValueCont
open GlobalTheory.LocLift GlobalTheory.TangentOrigin
namespace GlobalTheory.ThetaValueCont
theorem _root_.solution {X : Scheme.{0}} {G : Over X} [GrpObj G] {L : LB G.left} (hL : L.IsLB)
    (rig : LB.Gen (L.pull (eSec G))) (sec : L.Sec) {g m : ℕ} {C : Set (Fin m → ℂ)} (hCo : IsOpen C) {b₀ : Fin m → ℂ}
    (hC₀ : b₀ ∈ C) {pt : (Fin m → ℂ) → (Sp ℂ ⟶ X)} (hy : IsHolTo C pt)
    {e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left)} (e0 : e b₀ 0 = pt b₀ ≫ eSec G)
    (hol : IsHolTo (C ×ˢ Set.univ) (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => e bz.1 bz.2))
    {p q : Fin g → (Fin m → ℂ) → (Fin g → ℂ)} (hp : ∀ k, DifferentiableOn ℂ (p k) C)
    (hq : ∀ k, DifferentiableOn ℂ (q k) C) {h τ : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    {κ : (Fin m → ℂ) → (Fin g → ℝ) × (Fin g → ℝ)} {c : (Fin m → ℂ) → ℂ} (f₁ : (τ b₀).IsSymm)
    (f₂ : ∀ b ∈ C, ((τ b).map Complex.im).PosDef ∧
      ∀ i, h b *ᵥ p i b = Pi.single i 1 ∧ h b *ᵥ q i b = τ b *ᵥ Pi.single i 1)
    (f₃ : ∀ b ∈ C, (∀ i, (κ b).1 i = 0 ∨ (κ b).1 i = 1 / 2) ∧ ∀ i, (κ b).2 i = 0 ∨ (κ b).2 i = 1 / 2)
    (f₅ : ∀ b ∈ C, ∀ j z, ⊤ ≤ e b z ⁻¹ᵁ L.U j → ∃ ρ : (Fin g → ℂ) → ℂ, ρ z ≠ 0 ∧
      (z = 0 → ρ 0 = c b * valAt' (pt b) ((L.pull (eSec G)).U fun _ => j) (rig.s fun _ => j).val) ∧
      ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ ρ w ∧
        ρ w * thetaChar (τ b) (fun i => ((κ b).1 i : ℂ)) (fun i => ((κ b).2 i : ℂ)) (h b *ᵥ w) =
          valAt' (e b w) (L.U j) (sec.f j)) : ContinuousAt c b₀ := by
  have half : ∀ {a : Fin g → ℝ}, (∀ i, a i = 0 ∨ a i = 1 / 2) → ∀ i, (a i : ℂ) = 0 ∨ (a i : ℂ) = 1 / 2 :=
    fun ha i => (ha i).imp (fun h => by simp [h]) (fun h => by simp [h])
  have fin : (Set.pi Set.univ fun _ : Fin g => ({0, 1 / 2} : Set ℝ)).Finite := Set.Finite.pi fun _ => Set.toFinite _
  have hK : {k : (Fin g → ℝ) × (Fin g → ℝ) |
      (∀ i, k.1 i = 0 ∨ k.1 i = 1 / 2) ∧ ∀ i, k.2 i = 0 ∨ k.2 i = 1 / 2}.Finite :=
    (fin.prod fin).subset fun k hk => ⟨fun i _ => hk.1 i, fun i _ => hk.2 i⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : (Fin g → ℝ) × (Fin g → ℝ) → (Fin m → ℂ) × (Fin g → ℂ) → ℂ, ∀ k, θ k = fun bz =>
    thetaChar (τ bz.1) (fun i => (k.1 i : ℂ)) (fun i => (k.2 i : ℂ)) (h bz.1 *ᵥ bz.2) := ⟨_, fun _ => rfl⟩
  have th := fun (k : (Fin g → ℝ) × (Fin g → ℝ)) (h₁ : ∀ i, k.1 i = 0 ∨ k.1 i = 1 / 2)
    (h₂ : ∀ i, k.2 i = 0 ∨ k.2 i = 1 / 2) => ThetaFamily.thetaChar_family hp hq f₂ (half h₁) (half h₂)
  refine continuousAt_constant (B := C) hK (κ := κ) (θ := θ)
    (W := fun j => {bz ∈ C ×ˢ (Set.univ : Set (Fin g → ℂ)) | ⊤ ≤ e bz.1 bz.2 ⁻¹ᵁ L.U j})
    (f := fun j bz => valAt' (e bz.1 bz.2) (L.U j) (sec.f j))
    (r := fun j b => valAt' (pt b) ((L.pull (eSec G)).U fun _ => j) (rig.s fun _ => j).val)
    (fun j => (hol (L.U j) 0).1) (fun j w hw => hw.1.1) (fun j => (hol (L.U j) (sec.f j)).2)
    (fun k hk j => ?_) (fun k hk => ?_) f₃ (fun j b z hz => ?_) (hCo.mem_nhds hC₀) (fun z => ?_)
    (fun k hk ρ h1 h2 h3 => ?_) fun j hj => ?_
  · rw [hθ]
    exact (th k hk.1 hk.2).1.mono fun w hw => hw.1
  · rw [hθ]
    exact (th k hk.1 hk.2).2
  · rw [hθ]
    exact f₅ b hz.1.1 j z hz.2
  · obtain ⟨j, hj⟩ := exists_chart hL (e b₀ z (default : PrimeSpectrum ℂ))
    exact ⟨j, ⟨hC₀, trivial⟩, (top_le_preimage_iff_mem _ _).2 hj⟩
  · have hinv : h b₀ * Matrix.of (fun i k => p k b₀ i) = 1 := by
      ext i k
      have := congrFun ((f₂ b₀ hC₀).2 k).1 i
      rw [Matrix.one_apply, ← Pi.single_apply k (1 : ℂ) i, ← this]
      rfl
    generalize Matrix.of (fun i k => p k b₀ i) = N at hinv
    have dl : Differentiable ℂ (fun w : Fin g → ℂ => N *ᵥ w) :=
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)).differentiable
    obtain ⟨e₁, e₂⟩ := ThetaPoint.half_char_unique f₁ (f₂ b₀ hC₀).1 (f₃ b₀ hC₀).1 (f₃ b₀ hC₀).2 hk.1 hk.2
      (h1.comp dl) (fun z => h2 _) fun z => by
        have := h3 (N *ᵥ z)
        simp only [hθ, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, CanTh.thetaChar_eq_theta] at this
        exact this.symm
    exact Prod.ext e₁ e₂
  · have h0 : ⊤ ≤ pt b₀ ⁻¹ᵁ (L.pull (eSec G)).U fun _ => j := by
      have : ⊤ ≤ e b₀ 0 ⁻¹ᵁ L.U j := hj.2
      rw [e0] at this
      exact fun p hp => mem_pull.2 (this hp)
    exact ⟨(LocalLift.hol_differentiableAt hy hC₀ h0 _).continuousAt, valAt'_unit_ne_zero _ h0 _⟩
end GlobalTheory.ThetaValueCont
