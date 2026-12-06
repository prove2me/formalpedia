-- Prove2me | solution 1 for GlobalTheory.T.power_series_algebraic_closure_compatible
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:29:32.389642+00:00
-- url     : https://prove2.me/submissions/b62cf58a-3835-49de-b39f-a625ec2120b5

import Mathlib
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesAlgebraicClosureCompatible
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_94.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesAlgebraicClosureCompatibleStatement
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_b9.hex_f9.Thm_GlobalTheory_ConstThetaLevel_isThetaPt_fibre
import Theorems.hex_59.hex_4b.Thm_GlobalTheory_Ex_ExtModel_exists_extend
import Theorems.hex_5b.hex_ca.Thm_GlobalTheory_Ex_ExtModel_mem_of_pow_mem
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_2b.hex_64.Thm_GlobalTheory_Ex_Mdl_admissible_base_of_complete_dvr
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ca.hex_34.Thm_GlobalTheory_Ex_UnifModel_exists_mdl
import Theorems.hex_e4.hex_73.Thm_GlobalTheory_Ex_existsUnique_twRel
import Theorems.hex_89.hex_48.Thm_GlobalTheory_FullExtend_fnOf_map
import Theorems.hex_18.hex_e3.Thm_GlobalTheory_FullExtend_isCoordPt_fibre
import Theorems.hex_17.hex_ca.Thm_GlobalTheory_FullExtend_prim_pull
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_8b.hex_0f.Thm_GlobalTheory_FullPoint_eta_smul
import Theorems.hex_17.hex_36.Thm_GlobalTheory_FullPoint_exists_eq_nsmul
import Theorems.hex_90.hex_56.Thm_GlobalTheory_FullPoint_exists_isFibre
import Theorems.hex_12.hex_8b.Thm_GlobalTheory_FullPoint_exists_sab
import Theorems.hex_33.hex_5e.Thm_GlobalTheory_FullPoint_exists_tateIso_up
import Theorems.hex_91.hex_33.Thm_GlobalTheory_FullPoint_fullAt_iff
import Theorems.hex_aa.hex_d0.Thm_GlobalTheory_FullPoint_lbIso_of_rosatiAdj
import Theorems.hex_66.hex_05.Thm_GlobalTheory_FullPoint_spMap_inj
import Theorems.hex_dd.hex_57.Thm_GlobalTheory_LieExt_detCond_extend
import Theorems.hex_c8.hex_bd.Thm_GlobalTheory_LiePull_exists_pushEquiv
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_e1.hex_f8.Thm_GlobalTheory_ModelData_eq_zero_of_nsmul
import Theorems.hex_a0.hex_5a.Thm_GlobalTheory_ModelData_exists_twisted_pull
import Theorems.hex_e8.hex_b5.Thm_GlobalTheory_ModelData_exists_unitBall
import Theorems.hex_45.hex_61.Thm_GlobalTheory_ModelData_local_of_arcBase
import Theorems.hex_a9.hex_9b.Thm_GlobalTheory_ObjComp_objMap_cancel
import Theorems.hex_f2.hex_b8.Thm_GlobalTheory_ObjComp_objMap_comp
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_ObjMaps_id_comp_cancel
import Theorems.hex_f8.hex_2d.Thm_GlobalTheory_ReZeta_exists_exponent
import Theorems.hex_16.hex_d2.Thm_GlobalTheory_ReZeta_exists_sim
import Theorems.hex_6b.hex_f4.Thm_GlobalTheory_T_abelianPartValues_of_expansionLaws
import Theorems.hex_de.hex_e8.Thm_GlobalTheory_T_abelianPartValues_torsion_pairing_separation_integral
import Theorems.hex_8f.hex_dc.Thm_GlobalTheory_T_abelianPartsIsoLabels_of_thetaPoint_and_values
import Theorems.hex_2c.hex_5d.Thm_GlobalTheory_T_arcTorsionLabels_action_compat
import Theorems.hex_8f.hex_0a.Thm_GlobalTheory_T_arcTorsionValues_norms_integral_positive
import Theorems.hex_1a.hex_35.Thm_GlobalTheory_T_degenerationData_torsion_structure_algClosed
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_T_degenerationIso_comm_induced_label_maps
import Theorems.hex_25.hex_11.Thm_GlobalTheory_T_degenerationRecognition_of_abelianPartsIsoLabels
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_T_degenerationValues_int_of_admissibleBase
import Theorems.hex_30.hex_07.Thm_GlobalTheory_T_exists_completeDVR_over_powerSeries_uniformiser
import Theorems.hex_ba.hex_85.Thm_GlobalTheory_T_exists_descended_torsion_isometry_theta_coordinates
import Theorems.hex_31.hex_21.Thm_GlobalTheory_T_exists_full_torsion_isometry_of_tateIsoQ
import Theorems.hex_8f.hex_66.Thm_GlobalTheory_T_exists_torsionIsometry_twistByRoots_of_dataIso
import Theorems.hex_22.hex_eb.Thm_GlobalTheory_T_exists_torsion_isometry_uniformised_model
import Theorems.hex_49.hex_6c.Thm_GlobalTheory_T_families_values_correspond
import Theorems.hex_99.hex_75.Thm_GlobalTheory_T_lineBundleIso_values_constant_of_same_cube_theta
import Theorems.hex_2f.hex_6f.Thm_GlobalTheory_T_modelSeries_eq_unit_mul_thetaPoint
import Theorems.hex_6c.hex_ce.Thm_GlobalTheory_T_normalisedRosatiGenerator_values_move_along_iso
import Theorems.hex_82.hex_52.Thm_GlobalTheory_T_thetaCoordinates_exist_unique_separate_points
import Theorems.hex_98.hex_95.Thm_GlobalTheory_T_thetaPoints_coords_relabelled_twistedData_series
import Theorems.hex_c1.hex_71.Thm_GlobalTheory_T_theta_constants_eq_degeneration_series
import Theorems.hex_88.hex_1b.Thm_GlobalTheory_T_torsionCoordinates_eq_degenerationSeries
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_T_torsionIso_of_linear_uniformisation_triple
import Theorems.hex_19.hex_94.Thm_GlobalTheory_T_torsionIsometry_values_isTorsionLabelSystem
import Theorems.hex_70.hex_2e.Thm_GlobalTheory_T_torsionLabelSystem_twist_by_compatible_roots
import Theorems.hex_a9.hex_6b.Thm_GlobalTheory_T_torsionLabelSystems_proportional_series_match_torsion
import Theorems.hex_64.hex_1e.Thm_GlobalTheory_T_torsionLabelSystems_series_scalar_independent_of_level
import Theorems.hex_19.hex_38.Thm_GlobalTheory_T_torsionPairing_values_of_familiesValues
import Theorems.hex_21.hex_84.Thm_GlobalTheory_T_torsionQuotientAction_compat_of_rosatiValues
import Theorems.hex_b3.hex_0e.Thm_GlobalTheory_T_torusExtension_action_in_values
import Theorems.hex_cc.hex_34.Thm_GlobalTheory_T_torus_torsion_points_correspond_values
import Theorems.hex_e3.hex_ad.Thm_GlobalTheory_T_valuesIso_respects_endomorphism_of_torsion_compat
import Theorems.hex_17.hex_cb.Thm_GlobalTheory_ValuesExist_exists_integral_values
import Theorems.hex_be.hex_3f.Thm_GlobalTheory_detCond_iff_of_field_extension
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_exists_sabMap_of_isProper_of_lbIso
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_e2.hex_f2.Thm_GlobalTheory_moduli_rep_of_base
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437
import Theorems.hex_bc.hex_4e.Thm_P2M_GlobalTheory_T_exists_complete_isAlgClosed_cExt__48ca54f83025
import Theorems.hex_b2.hex_17.Thm_P2M_GlobalTheory_weilIs_grpPullback_of_comm__fc3df3d8c17a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_92.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_j_s
import Theorems.hex_75.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_polOActPull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
namespace GlobalTheory.Relabel
theorem actCompat_of_match (hL : Laws) (hL2 : Laws2) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {D : Datum H} {l : Geo.Tor.Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O']
    [IsDomain O'] [IsLocalRing O'] [IsNoetherianRing O'] {b : O →+* O'} (a : ArcIn D l β O' b)
    {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C] [Algebra (FractionRing O') C]
    (hO : CExt O' ⊥ C) (A : Lift a C) {u : Cˣ} {r : ℕ → Cˣ} {o : Full D C} (M : Mdl o) (hTI : M.P.TorsionIso)
    {f : O' →+* M.W} {u₀ : M.W}
    (hint : A.ν.IntN) (hr : Roots u r) {n : ℕ} (hn : n.Prime) (ho : Odd n) (h1 : ‖(n : C)‖ = 1)
    {N' : NumD C} (ν' : NumOf M.P.D.toPre C N') (J : NumD.Iso (A.N.twist A.be u) N')
    (hX : ∀ (x : 𝓞 E) y, ν'.eX (J.e (A.arc.act x y)) = x • ν'.eX (J.e y))
    (hlab : ∀ j x (p : (A.N.twist A.be u).QT (n ^ j)) (q' : N'.QT (n ^ j)) p' z,
      TwRel A.be u (r (n ^ j)) (A.q _ x) p → q'.1.1.toAdd = J.e p.1.1.toAdd → J.Rel p.1.2 q'.1.2 → ν'.QPt p' q' →
      z.left = (o.I.ev (n ^ j) x).left ≫ M.φ → M.P.ToA C (n ^ j) p' z)
    {DW : DegPre M.W} [Module (𝓞 E) DW.X] (oW : letI := H.starRing; DW.OAct (𝓞 E)) (φ : _) (he : _) (w : _) (e : _)
    (νW : NumOf DW C (A.N.twist A.be u)) (hm : GlobalTheory.LN.Match a f u₀ DW oW φ he w e)
    (hA : ∀ x, (νW.eA x).left ≫ φ = (A.ν.eA x).left) (hg : GeoIso νW ν' J.toIso) :
    letI := H.starRing
    ActCompat A.ν a.oa ν' M.P.oD A.be u r J := by
  letI := H.starRing
  have hG := hL.globalFns
  have hnC : (n : C) ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  obtain ⟨hp, hw, -, hact, -⟩ := hm
  have hT := GlobalTheory.T.abelianPartValues_torsion_pairing_separation_integral hL hL2 (GlobalTheory.T.abelianPartValues_of_expansionLaws hL) O' a.D₀ a.even a.bimult C hO A.N A.ν hint n hn ho h1
  have eW : ∀ x (y : A.N.A), actV (N := A.N.twist A.be u) νW oW.onB x y = actV A.ν a.oa.onB x y := fun x y => by
    refine νW.eA.injective (Over.OverMorphism.ext (hp.1.hom_ext ?_ (by rw [Over.w, Over.w])))
    refine Eq.trans ?_ (hA _).symm
    have a₁ : νW.eA (actV (N := A.N.twist A.be u) νW oW.onB x y) = _ := νW.eA.apply_symm_apply _
    have a₂ : A.ν.eA (actV A.ν a.oa.onB x y) = _ := A.ν.eA.apply_symm_apply _
    refine (congrArg (fun q => q.left ≫ φ) a₁).trans (Eq.trans ?_ (congrArg (fun q => q.left) a₂).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hact x)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hA y))))
  have hB : ∀ x (y : A.N.A), J.φ (actV (N := A.N) A.ν a.oa.onB x y) = actV ν' M.P.oD.onB x (J.φ y) := fun x y => by
    rw [← eW]
    refine GlobalTheory.T.valuesIso_respects_endomorphism_of_torsion_compat hL _ _ _ C _ _ νW ν' J.toIso hg _ oW.onB M.P.oD.onB n hn hnC x (fun j y hy => ?_) y
    refine (congrArg J.φ (eW x y)).trans ?_
    exact GlobalTheory.T.arcTorsionLabels_action_compat hL GlobalTheory.T.torus_torsion_points_correspond_values E H D O' C A.arc o M hTI N' ν' _ A.be u (r (n ^ j)) J (n ^ j) (pow_pos hn.pos j)
      (hr.pow (pow_pos hn.pos j)) (hlab j) x y hy
  refine GlobalTheory.T.torsionQuotientAction_compat_of_rosatiValues hG GlobalTheory.T.torus_torsion_points_correspond_values E H D O' M.W C A.arc M.P.D.toPre M.P.oD M.P.D.psi_even M.P.D.tau_bimult N' ν' _ A.be u r J hr
    (fun x y z => ?_) hX hB fun x => ?_
  · refine (A.be_eq _ _).trans (Eq.trans ?_ (A.be_eq _ _).symm)
    simp only [ArcF.act]
    erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact a.be_adj _ _ _
  obtain ⟨ρ, hρ⟩ := (GlobalTheory.T.torusExtension_action_in_values hG _ _ C _ A.ν (𝓞 E)).1 a.oa.onB x
  obtain ⟨ρW, hρW⟩ := (GlobalTheory.T.torusExtension_action_in_values hG _ _ C _ νW (𝓞 E)).1 oW.onB x
  obtain ⟨ρ', hρ'⟩ := (GlobalTheory.T.torusExtension_action_in_values hG _ _ C _ ν' (𝓞 E)).1 M.P.oD.onB x
  refine ⟨ρ, ρ', hρ, hρ', fun (y y' : A.N.A) => ?_⟩
  obtain ⟨w', κ, hw', hκ⟩ := GlobalTheory.T.lineBundleIso_values_constant_of_same_cube_theta hL _ _ f DW a.D₀ C A.N _ A.be u νW A.ν φ w hp hw hA n hT.div (fun t => by
    obtain ⟨s, h₁, h₂⟩ := hT.good t
    exact ⟨s, h₁, fun h => by rw [h, norm_zero] at h₂; exact zero_ne_one h₂⟩)
  have hTF : (TF (R := M.W) C).hom ≫ spMap f = (TF (R := O') C).hom := by
    have := congrArg (· ≫ a.D₀.P.A.hom) (hA 1)
    rwa [Category.assoc, hp.1.w, ← Category.assoc, Over.w, Over.w] at this
  have e₁ := GlobalTheory.T.normalisedRosatiGenerator_values_move_along_iso hL _ _ DW a.D₀ C _ A.N νW A.ν (𝓞 E) oW.onB a.oa.onB _ w' (MonoidHom.id A.N.A) (fun _ => κ) hw'
    (by rw [Category.assoc, hp.1.w, ← hTF, ← Category.assoc, ← Category.assoc, Over.w, Over.w])
    (fun y => by rw [← Category.assoc, ← Over.comp_left, lift_snd]; exact hA y) (fun y => (hκ y).symm) eW x ρW ρ hρW hρ y y'
  have e₂ : ρ y y' = ρW y y' := mul_right_cancel₀ (by simp) e₁
  obtain ⟨Φ, w₂, wv, g₁, g₂, g₃, g₄, g₅⟩ := hg
  have e₃ := GlobalTheory.T.normalisedRosatiGenerator_values_move_along_iso hL _ _ DW M.P.D.toPre C _ N' νW ν' (𝓞 E) oW.onB M.P.oD.onB _ w₂ J.φ.toMonoidHom wv g₂
    (by rw [Over.w, Over.w]) (fun y => by rw [← Over.comp_left, ← Category.assoc, g₃, lift_snd]; rfl) g₄
    (fun x y => (congrArg J.φ (eW x y)).trans (hB x y)) x ρW ρ' hρW hρ' y y'
  have h0 : wv 1 ≠ 0 := by
    have hU : ⊤ ≤ (lift (𝟙 (TF (R := M.W) C)) (νW.eA 1)).left ⁻¹ᵁ (LB.div _ _).U
        (fun _ => ν'.J (ν'.eA (J.φ 1)).left, fun _ => νW.J (νW.eA 1).left) := fun p _ => by
      refine (⟨Set.mem_iInter.2 fun _ => ?_, Set.mem_iInter.2 fun _ => ?_⟩ : _ ∈ (LB.div
        (M.P.D.toPre.P.L.pull (Φ.hom ≫ snd (TF (R := M.W) C) M.P.D.toPre.P.A).left)
        (DW.P.L.pull (snd (TF (R := M.W) C) DW.P.A).left)).U _)
      · have := ν'.good (ν'.eA (J.φ 1)).left (Set.mem_univ p)
        have e : (lift (𝟙 (TF (R := M.W) C)) (νW.eA 1)).left ≫ (Φ.hom ≫ snd _ _).left = (ν'.eA (J.φ 1)).left := by
          rw [← Over.comp_left, ← Category.assoc, g₃, lift_snd]
        exact (congrArg (fun t => t p ∈ M.P.D.toPre.P.L.U (ν'.J (ν'.eA (J.φ 1)).left)) e).mpr this
      · have := νW.good (νW.eA 1).left (Set.mem_univ p)
        have e : (lift (𝟙 (TF (R := M.W) C)) (νW.eA 1)).left ≫ (snd (TF (R := M.W) C) DW.P.A).left = (νW.eA 1).left := by
          rw [← Over.comp_left, lift_snd]
        exact (congrArg (fun t => t p ∈ DW.P.L.U (νW.J (νW.eA 1).left)) e).mpr this
    rw [g₄, valF, dif_pos hU]
    exact (((Units.isUnit _).map _).map _).ne_zero
  have key : ∀ (s t : A.N.A) (p q : C), p * (wv s * wv y' * wv (y * t)) = q * (wv (s * y') * wv y * wv t) →
      p * (J.h s * J.h y' * J.h (y * t) : Cˣ) = q * (J.h (s * y') * J.h y * J.h t : Cˣ) := fun s t p q h => by
    refine mul_right_cancel₀ (pow_ne_zero 3 h0) ?_
    have b₁ := g₅ s
    have b₂ := g₅ y'
    have b₃ := g₅ (y * t)
    have b₄ := g₅ (s * y')
    have b₅ := g₅ y
    have b₆ := g₅ t
    have alg : ∀ p q a₁ a₂ a₃ c₁ c₂ c₃ a₁' a₂' a₃' c₁' c₂' c₃' t : C, a₁ * t = a₁' → a₂ * t = a₂' → a₃ * t = a₃' →
        c₁ * t = c₁' → c₂ * t = c₂' → c₃ * t = c₃' → p * (a₁' * a₂' * a₃') = q * (c₁' * c₂' * c₃') →
        p * (a₁ * a₂ * a₃) * t ^ 3 = q * (c₁ * c₂ * c₃) * t ^ 3 := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl h
      linear_combination h
    exact alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b₁ b₂ b₃ b₄ b₅ b₆ h
  have e₄ := key _ _ _ _ e₃
  rw [← e₂] at e₄
  erw [eW (star x) y, eW x y'] at e₄
  exact e₄
end GlobalTheory.Relabel
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.Ex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
attribute [local instance] Mdl.ring Mdl.dom Mdl.loc Mdl.alg
end GlobalTheory.Ex
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.FullPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem exists_obj (laws : Laws) (l : Geo.Tor.Level H) {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (o : Full D K)
    (b : Base l K) (hρ : b.ρ = o.ρ) (hζ : b.ζ = o.I.ζ l.A) :
    ∃ ob : Obj D l b (𝟙 (Sp K)), ∀ {B : Type} [CommRing B] {b' : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
      (ob' : Obj D l b' s) (y : Sp K ⟶ S), Nonempty (ObjMap ob ob' y) ↔ IsFibre ob' y o := by
  letI := H.starRing
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  obtain ⟨⟨L, rig, hL, hrig⟩, cub, rfl, sym⟩ := exists_sab laws o
  obtain ⟨f, hf, e, he, hfe⟩ : ∃ f ∈ l.Mb, ∃ e ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E), f + e = 1 :=
    Submodule.mem_sup.1 (by rw [l.coprime]; trivial)
  have h2 : ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
      o.I.ev l.M a = o.I.ev l.M (e • a) := fun a ha => by
    obtain ⟨c, hc⟩ := exists_eq_nsmul l l.prod hf ha
    have h1 : a = e • a + l.M • c := by rw [← hc, ← add_smul, add_comm, hfe, one_smul]
    conv_lhs => rw [h1]
    rw [o.I.add, (o.I.ker _ hM _).2 ⟨c, rfl⟩, _root_.mul_one]
  let t : SAB H (Sp K) :=
    { G := o.P.A, semi := isSemiAbelian_of_isAbelianScheme _ o.P.isAb, act := ofRingAct o.oa.toRingAct
      PP := ⟨o.P.L, rig, hL, hrig⟩, cub := cub, sym := sym
      adj := fun a => lbIso_of_rosatiAdj o.P.isLB (o.oa.rosati a), prim := o.prim }
  refine ⟨{ t := t, proper := o.P.isAb.proper, ample := o.P.ample, ktriv := o.P.ktriv
            eta := fun a => o.I.ev l.M (e • a)
            eta_add := fun a c => by rw [smul_add]; exact o.I.add _ _ _
            eta_ker := fun a ha => (o.I.ker _ hM _).2
              (exists_eq_nsmul l (by rw [mul_comm]; exact l.prod) he ha)
            etaA := o.I.ev l.A
            etaA_add := o.I.add _
            etaA_ker := fun a => (o.I.ker _ l.A_pos _).2 ⟨a, rfl⟩
            geom := ?_ }, fun ob' y => ⟨?_, ?_⟩⟩
  · intro k _ _ x β hx
    obtain rfl : x = spMap β := (Category.comp_id x).symm.trans hx
    have := o.P.isAb.smooth
    refine ⟨by rw [hρ]; exact LieExt.detCond_extend D β o.P.A _ o.det, ?_⟩
    obtain ⟨I', hζ', hev⟩ := exists_tateIso_up laws o.P o.oa.act β (x := 𝟙 _) (x' := spMap β) (toUnit _)
      (ObjPull.toUnit_left' _) o.I
    refine ⟨I', by rw [hζ', hζ], fun a => (hev _ _).symm, fun a ha => Eq.trans ?_ (hev _ _).symm⟩
    rw [h2 a ha]
  · rintro ⟨m⟩
    obtain ⟨w, hw, -⟩ := m.lin
    refine ⟨m.cm.F, m.cart, ⟨w, hw⟩, m.act, m.etaA, fun v hv => ?_⟩
    rw [h2 v hv]
    exact m.eta v
  · rintro ⟨φ, h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨m, rfl⟩ := exists_sabMap_of_isProper_of_lbIso laws.globalFns E H _ _ ob'.t t y φ ob'.proper h₁ h₂ h₃
    refine ⟨⟨m, fun v => ?_, h₄⟩⟩
    rw [← eta_smul ob' (e := e) (by rw [← hfe, add_sub_cancel_right]; exact hf) v]
    exact h₅ _ (Submodule.smul_mem_smul he trivial)
end GlobalTheory.FullPoint
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.FullPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem existsUnique_point (laws : Laws) {l : Geo.Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O]
    {β : O →+* c.F} (Y : Model Xo c β) {K : Type} [Field K] [IsAlgClosed K] (bF : c.F →+* K) (o : Full D K)
    (hρ : ∀ r : c.F, (r : ℂ) = H.rt0 → o.ρ = bF r) (hζ : ∀ z : c.F, (z : ℂ) = zeta l.A → (o.I.ζ l.A : K) = bF z) :
    ∃! y : Sp K ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap bF ∧ IsFibre Y.oF y o := by
  have : CharZero K := (RingHom.charZero_iff bF.injective).1 inferInstance
  let b : Base l K :=
    { unit := fun n hn => IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn.ne'), ρ := o.ρ, ρ_sq := o.ρ_sq, ζ := o.I.ζ l.A
      ζ_prim := (o.I.ζ_prim _ l.A_pos).map_of_injective (f := Units.coeHom K) Units.val_injective }
  obtain ⟨ob, hob⟩ := exists_obj laws l o b rfl rfl
  let i : KA l →+* c.F := (IntermediateField.inclusion c.le).toRingHom
  obtain ⟨f, ⟨hf, ⟨m⟩⟩, hu⟩ := moduli_rep_of_base ObjMaps.id_comp_cancel E H D l Xo K b (bF.comp i) (Sp K) (𝟙 _) ob
    inferInstance (hρ _ rfl).symm (hζ _ rfl).symm
  rw [Category.id_comp, spMap_comp] at hf
  let y : Sp K ⟶ Xo.XF c := pullback.lift f (spMap bF) hf
  have hy : y ≫ pullback.fst _ _ = f := pullback.lift_fst _ _ _
  refine ⟨y, ⟨pullback.lift_snd _ _ _, (hob _ _).1 ?_⟩, fun y' ⟨h₁, h₂⟩ => ?_⟩
  · rw [← hy] at m
    obtain ⟨m', -⟩ := ObjComp.objMap_cancel Y.m0 m
    exact ⟨m'⟩
  · obtain ⟨m'⟩ := (hob _ _).2 h₂
    obtain ⟨m'', -⟩ := ObjComp.objMap_comp Y.m0 m'
    refine pullback.hom_ext ((hu _ ⟨?_, ⟨m''⟩⟩).trans hy.symm) (h₁.trans (pullback.lift_snd _ _ _).symm)
    rw [Category.id_comp, spMap_comp, Category.assoc, pullback.condition, ← Category.assoc, h₁]
end GlobalTheory.FullPoint
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
theorem GlobalTheory.FullPoint.fullAt_existsUnique_exists_ext : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K : Type) [Field K] [IsAlgClosed K] (bF : c.F →+* K), (∀ o : Full D K, (∀ r : c.F, (r : ℂ) = H.rt0 → o.ρ = bF r) → (∀ z : c.F, (z : ℂ) = zeta l.A → (o.I.ζ l.A : K) = bF z) → ∃! y : Sp K ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap bF ∧ FullAt Y y o) ∧ (∀ y : Sp K ⟶ Xo.XF c, ∃ o, FullAt Y y o) ∧ ∀ (K' : Type) [Field K'] (f : K →+* K') y o o', FullAt Y y o → FullExt f o o' → FullAt Y (spMap f ≫ y) o' := by
  intro hv _ _ _ _ _ _ E _ _ _ H D l Xo c W₀ Y K _ _ bF
  refine ⟨fun o hρ hζ => ?_, fun y => ?_, fun K' _ f y o o' h h' => ?_⟩
  · obtain ⟨y, ⟨h₁, h₂⟩, hu⟩ := FullPoint.existsUnique_point hv.1.1 Y bF o hρ hζ
    refine ⟨y, ⟨h₁, (FullPoint.fullAt_iff Y y o).2 ⟨h₂, fun f hf => ?_⟩⟩,
      fun y' h => hu y' ⟨h.1, ((FullPoint.fullAt_iff Y y' o).1 h.2).1⟩⟩
    rw [pullback.condition, ← Category.assoc, h₁, ← spMap_comp] at hf
    obtain rfl := FullPoint.spMap_inj hf
    exact ⟨hρ _ rfl, hζ _ rfl⟩
  · obtain ⟨o, h⟩ := FullPoint.exists_isFibre Y.oF y
    exact ⟨o, (FullPoint.fullAt_iff Y y o).2 h⟩
  · obtain ⟨hρ, hζ, ψ, g₁, g₂, g₃, g₄⟩ := h'
    obtain ⟨h₁, h₂⟩ := (FullPoint.fullAt_iff Y y o).1 h
    refine (FullPoint.fullAt_iff Y _ o').2 ⟨FullPoint.IsFibre.ext f h₁ ψ g₁ g₂ g₃ g₄, fun g hg => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : KA l →+* K, y ≫ pullback.fst _ _ ≫ Xo.s = spMap j :=
      ⟨(Spec.preimage (y ≫ pullback.fst _ _ ≫ Xo.s)).hom, (Spec.map_preimage _).symm⟩
    rw [Category.assoc, hj, ← spMap_comp] at hg
    obtain rfl := FullPoint.spMap_inj hg
    rw [hρ, hζ _ l.A_pos, (h₂ j hj).1, (h₂ j hj).2]
    exact ⟨rfl, rfl⟩
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.fullTorsionObject_existsUnique_moduliPoint : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K : Type) [Field K] [IsAlgClosed K] (bF : c.F →+* K), (∀ o : Full D K, (∀ r : c.F, (r : ℂ) = H.rt0 → o.ρ = bF r) → (∀ z : c.F, (z : ℂ) = zeta l.A → (o.I.ζ l.A : K) = bF z) → ∃! y : Sp K ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap bF ∧ FullAt Y y o) ∧ (∀ y : Sp K ⟶ Xo.XF c, ∃ o, FullAt Y y o) ∧ ∀ (K' : Type) [Field K'] (f : K →+* K') y o o', FullAt Y y o → FullExt f o o' → FullAt Y (spMap f ≫ y) o' := by
  first | exact @GlobalTheory.FullPoint.fullAt_existsUnique_exists_ext | exact GlobalTheory.FullPoint.fullAt_existsUnique_exists_ext | (intros; apply GlobalTheory.FullPoint.fullAt_existsUnique_exists_ext <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
namespace GlobalTheory.Ex.ExtModel
theorem exists_mdl_ext : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] (A : Lift a K) (o : Full D K), o.ρ = A.ρ → ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] [Algebra (FractionRing W) C], CDV W → CExt W (IsLocalRing.maximalIdeal W) C → ∀ (K₁ : Type) [Field K₁] [Algebra (FractionRing W) K₁] [Algebra.IsAlgebraic (FractionRing W) K₁] (gam : K₁ →+* C) (e : K →+* K₁) (φ : O' →+* W), (∀ x, gam (algebraMap (FractionRing W) K₁ x) = algebraMap (FractionRing W) C x) → (∀ x, e (algebraMap (FractionRing O') K (algebraMap O' _ x)) = algebraMap (FractionRing W) K₁ (algebraMap W _ (φ x))) → ∀ o' : Full D C, FullExt (gam.comp e) o o' → ∃ (M : Mdl o') (f : W →+* M.W), ∀ x, algebraMap (FractionRing M.W) C (algebraMap _ _ (f x)) = algebraMap (FractionRing W) C (algebraMap _ _ x) := by
  intro h1 h2 h3 h4 h5 h6 h7 E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a _ K _ _ _ A o hρ C _ _ _ _ _ W _ _ _ _ hW hC K₁ _ _ _
    gam e φ hg he o' hext
  have : CharZero K := o.charZero
  have := c.fin
  obtain ⟨bF, hbF⟩ := exists_extend (c.V W₀)
    (((algebraMap (FractionRing O') K).comp (algebraMap O' (FractionRing O'))).comp b)
  obtain ⟨ν, h₀, hν₁, hν₂⟩ := GlobalTheory.ReZeta.exists_exponent o.I.ζ A.I.ζ o.I.ζ_prim o.I.ζ_pow A.I.ζ_prim A.I.ζ_pow
  obtain ⟨g, rfl⟩ := GlobalTheory.ReZeta.exists_sim D ν hν₁ hν₂
  let o₁ : Full D K := withI o (GlobalTheory.LevelTwist.twist o.I g fun n m hn hm => ⟨hν₂ n m hn hm, hν₁ n hn⟩)
  let o₁' : Full D C := withI o' (GlobalTheory.LevelTwist.twist o'.I g fun n m hn hm => ⟨hν₂ n m hn hm, hν₁ n hn⟩)
  have hext₁ : FullExt (gam.comp e) o₁ o₁' := by
    obtain ⟨p₁, p₂, ψ, p₃, p₄, p₅, p₆⟩ := hext
    refine ⟨p₁, fun n hn => ?_, ψ, p₃, p₄, p₅, fun n v hn => p₆ n (g.f n v) hn⟩
    change ((o'.I.ζ n ^ g.ν n : Cˣ) : C) = gam.comp e ((o.I.ζ n ^ g.ν n : Kˣ) : K)
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, p₂ n hn]
  obtain ⟨q₁, -, q₃⟩ := GlobalTheory.T.fullTorsionObject_existsUnique_moduliPoint h1 h2 h3 h4 h5 h6 h7 E H D l Xo c W₀ Y K bF
  obtain ⟨y, ⟨hy, hyo⟩, -⟩ := q₁ o₁ (fun r hr => by
      have hm : r ∈ c.V W₀ := mem_of_pow_mem _ two_pos (by
        have : r ^ 2 = -(H.d : c.F) := Subtype.ext (by simpa [hr] using H.sqrt_neg_disc_sq)
        rw [this]; exact neg_mem (natCast_mem _ _))
      exact hρ.trans ((A.ρ_eq ⟨r, hm⟩ hr).trans (hbF ⟨r, hm⟩).symm))
    (fun z hz => by
      have hm : z ∈ c.V W₀ := mem_of_pow_mem _ l.A_pos (by
        have : z ^ l.A = 1 := Subtype.ext (by
          simpa [hz, zeta] using (Complex.isPrimitiveRoot_exp l.A l.A_pos.ne').pow_eq_one)
        rw [this]; exact one_mem _)
      exact (congrArg Units.val (h₀ l.A l.A_pos)).trans ((A.ζ_eq ⟨z, hm⟩ hz).trans (hbF ⟨z, hm⟩).symm))
  have hF := q₃ C (gam.comp e) y o₁ o₁' hyo hext₁
  rw [spMap_comp', Category.assoc] at hF
  have hs : (spMap e ≫ y) ≫ Y.j ≫ Y.s = spMap (algebraMap (FractionRing W) K₁) ≫ jK W ≫ spMap (φ.comp b) := by
    rw [Model.j_s, Category.assoc, ← Category.assoc y, hy, ← spMap_comp', ← spMap_comp']
    change _ = spMap _ ≫ spMap (algebraMap W (FractionRing W)) ≫ _
    rw [← spMap_comp', ← spMap_comp']
    refine congrArg spMap (RingHom.ext fun x => ?_)
    exact (congrArg e (hbF x)).trans (he (b x))
  obtain ⟨M, f, -, -, -, hf, -⟩ := GlobalTheory.Ex.UnifModel.exists_mdl h1 h2 h3 h4 h5 h6 h7 E H D l Xo c W₀ Y C W hW hC K₁ gam hg
    (spMap e ≫ y) (φ.comp b) hs o₁' hF
  exact ⟨{ W := M.W, cdv := M.cdv, ext := M.ext, t := M.t, P := M.P, φ := M.φ, cart := M.cart, lb := M.lb, act := M.act },
    f, hf⟩
end GlobalTheory.Ex.ExtModel
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_uniformisedModel_valued_extension : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] (A : Lift a K) (o : Full D K), o.ρ = A.ρ → ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] [Algebra (FractionRing W) C], CDV W → CExt W (IsLocalRing.maximalIdeal W) C → ∀ (K₁ : Type) [Field K₁] [Algebra (FractionRing W) K₁] [Algebra.IsAlgebraic (FractionRing W) K₁] (gam : K₁ →+* C) (e : K →+* K₁) (φ : O' →+* W), (∀ x, gam (algebraMap (FractionRing W) K₁ x) = algebraMap (FractionRing W) C x) → (∀ x, e (algebraMap (FractionRing O') K (algebraMap O' _ x)) = algebraMap (FractionRing W) K₁ (algebraMap W _ (φ x))) → ∀ o' : Full D C, FullExt (gam.comp e) o o' → ∃ (M : Mdl o') (f : W →+* M.W), ∀ x, algebraMap (FractionRing M.W) C (algebraMap _ _ (f x)) = algebraMap (FractionRing W) C (algebraMap _ _ x) := by
  first | exact @GlobalTheory.Ex.ExtModel.exists_mdl_ext | exact GlobalTheory.Ex.ExtModel.exists_mdl_ext | (intros; apply GlobalTheory.Ex.ExtModel.exists_mdl_ext <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.FullExtend
open ThetaPtMove
theorem exists_pointMap (hL : Laws) {K K' : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field K'] [IsAlgClosed K']
    {f : K →+* K'} {P : PolAV (Sp K)} {P' : PolAV (Sp K')} {φ : P'.A.left ⟶ P.A.left} (h : IsPolFibre f P P' φ) :
    ∃ r : (baseOver (Sp K) ⟶ P.A) →* (baseOver (Sp K') ⟶ P'.A), (∀ x, (r x).left ≫ φ = spMap f ≫ x.left) ∧
      Function.Injective r ∧ (∀ n : ℕ, 0 < n → ∀ y, y ^ n = 1 → ∃ x, x ^ n = 1 ∧ r x = y) ∧
      ∀ (n : ℤ) x y (c : Kˣ), WeilIs P.A P.L n x y (unitOn c) →
        WeilIs P'.A P'.L n (r x) (r y) (unitOn (Units.map f.toMonoidHom c)) := by
  have := P'.isAb.comm
  obtain ⟨e, he⟩ := LiePull.exists_pushEquiv h.2.1 (baseOver (Sp K')) _ rfl
  let U : Over.mk ((baseOver (Sp K')).hom ≫ spMap f) ⟶ baseOver (Sp K) :=
    Over.homMk (spMap f) ((Category.comp_id _).trans (Category.id_comp _).symm)
  let r : (baseOver (Sp K) ⟶ P.A) →* (baseOver (Sp K') ⟶ P'.A) := e.symm.toMonoidHom.comp (preHom U)
  have hr : ∀ x, (r x).left ≫ φ = spMap f ≫ x.left := fun x =>
    (he _).symm.trans (congrArg (fun q => q.left) (e.apply_symm_apply (U ≫ x)))
  have inj : Function.Injective r := by
    letI := f.toAlgebra
    haveI : Flat (spMap f) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact (inferInstance : Module.Flat K K')
    haveI : Surjective (spMap f) := ⟨fun p => ⟨(⊥ : PrimeSpectrum K'), Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
    haveI : Epi (spMap f) := Flat.epi_of_flat_of_surjective (spMap f)
    exact fun x y E => Over.OverMorphism.ext ((cancel_epi (spMap f)).1
      ((hr x).symm.trans ((congrArg (fun q => q.left ≫ φ) E).trans (hr y))))
  refine ⟨r, hr, inj, fun n hn y hy => ?_, fun n x y c H => ?_⟩
  · have hk : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hk' : (n : K') ≠ 0 := by rw [← map_natCast f]; exact (map_ne_zero f).2 hk
    have c₁ := (hL.mulN _ P n hn).2.2.2.2 K (𝟙 _) hk
    have c₂ := (hL.mulN _ P' n hn).2.2.2.2 K' (𝟙 _) hk'
    let F : {x : baseOver (Sp K) ⟶ P.A // x ^ n = 1} → {x : baseOver (Sp K') ⟶ P'.A // x ^ n = 1} :=
      fun x => ⟨r x.1, by rw [← map_pow, x.2, map_one]⟩
    have hF : Function.Injective F := fun a b E => Subtype.ext (inj (congrArg Subtype.val E))
    haveI : Finite {x : baseOver (Sp K') ⟶ P'.A // x ^ n = 1} :=
      Nat.finite_of_card_ne_zero (c₂.trans_ne (by positivity))
    obtain ⟨x, hx⟩ := (hF.bijective_of_nat_card_le (c₂.trans (by rw [h.1]; exact c₁.symm)).le).2 ⟨y, hy⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  · have hu : Units.map U.left.appTop.hom.toMonoidHom (unitOn c) = unitOn (Units.map f.toMonoidHom c) :=
      Units.ext (congrArg (fun q => q.hom (c : K)) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))).symm
    refine (weilIs_grpPullback_of_comm' _ _ _ _ _ _ _ _ P.isLB P'.isLB h.2.1 h.2.2.symm _ _ _ _ (U ≫ x) (U ≫ y) _
      (hr x).symm (hr y).symm).2 ?_
    exact hu ▸ CommPairing.weilIs_pull hL.globalFns P.isAb P.isLB U H
end GlobalTheory.FullExtend
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.FullExtend
open ThetaPtMove
theorem exists_fullExt (hL : Laws) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
    {K K' : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field K'] [IsAlgClosed K'] (f : K →+* K') (o : Full D K) :
    letI := H.starRing
    ∃ o' : Full D K', (o'.ρ = f o.ρ ∧ (∀ n, 0 < n → (o'.I.ζ n : K') = f (o.I.ζ n)) ∧
      ∃ φ : o'.P.A.left ⟶ o.P.A.left, IsGrpPullback o'.P.A o.P.A (spMap f) φ ∧ LBIso o'.P.L (o.P.L.pull φ) ∧
        (∀ x, (o'.oa.act x).left ≫ φ = φ ≫ (o.oa.act x).left) ∧
        ∀ n v, 0 < n → (o'.I.ev n v).left ≫ φ = spMap f ≫ (o.I.ev n v).left) ∧
      (∀ m v, o.Theta m v → o'.Theta m fun x => f (v x)) ∧
      ∀ m j z v, o.Coord m (o.I.ev j z) v → o'.Coord m (o'.I.ev j z) fun x => f (v x) := by
  letI := H.starRing
  obtain ⟨P', φ, hφ, hg, hm, hw⟩ := hL.polBaseChange _ _ (spMap f) o.P
  have hp : IsGrpPullback P'.A o.P.A (spMap f) φ := ⟨hφ, fun T x y x₀ y₀ hx hy => by
    obtain rfl : x₀ = toBase hφ.w x := Over.OverMorphism.ext hx
    obtain rfl : y₀ = toBase hφ.w y := Over.OverMorphism.ext hy
    exact congrArg (fun q => q.left) (hm T x y).symm⟩
  have h : IsPolFibre f o.P P' φ := ⟨hg, hp, hw⟩
  obtain ⟨oa, hoa⟩ := polOActPull _ _ _ o.P P' φ hp hw (𝓞 E) o.oa
  obtain ⟨r, hr, inj, onto, weil⟩ := exists_pointMap hL h
  have uinj : Function.Injective (Units.map f.toMonoidHom) := Units.map_injective f.injective
  have hact : ∀ c x, r (x ≫ o.oa.act c) = r x ≫ oa.act c := fun c x => Over.OverMorphism.ext (hφ.hom_ext (by
    rw [hr, Over.comp_left, Over.comp_left, Category.assoc, hoa, ← Category.assoc, ← Category.assoc, hr])
    (by rw [Over.w, Over.w]))
  have tors : ∀ m a, r (o.I.ev (m ^ 2) a) ^ (m ^ 2) = 1 := fun m a => by
    rcases Nat.eq_zero_or_pos (m ^ 2) with e | e
    · rw [e, pow_zero]
    · rw [← map_pow, (o.I.onto _ e _).2 ⟨a, rfl⟩, map_one]
  have det : DetCond D (ofRingAct oa.toRingAct) (𝟙 (Sp K')) (f o.ρ) := fun τ => by
    have q := (detCond_iff_of_field_extension E H D _ _ K K' f (𝟙 _) _ _ o.P.isAb.smooth).2 o.det τ
    have e := fun n => LiePull.lieMult_pull (𝓞 E) _ _ _ _ _ φ (ofRingAct o.oa.toRingAct) (ofRingAct oa.toRingAct) hp hoa
      K' (𝟙 _) τ n
    rw [e, e, Category.id_comp]
    rwa [Category.comp_id] at q
  refine ⟨{ P := P', oa := oa, prim := prim_pull hp o.P.isLB P'.isLB hw (hoa _) o.prim, ρ := f o.ρ
            ρ_sq := by rw [← map_pow, o.ρ_sq, map_neg, map_natCast]
            det := det
            closed := ‹_›
            I := { ζ := fun n => Units.map f.toMonoidHom (o.I.ζ n)
                   ζ_prim := fun n hn => (o.I.ζ_prim n hn).map_of_injective uinj
                   ζ_pow := fun n m hn hm => by rw [← map_pow, o.I.ζ_pow n m hn hm]
                   ev := fun n v => r (o.I.ev n v)
                   add := fun n a b => by rw [o.I.add, map_mul]
                   lin := fun n c a => by rw [o.I.lin, hact]
                   ker := fun n hn a => by rw [← o.I.ker n hn a, map_eq_one_iff r inj]
                   onto := fun n hn z => ⟨fun hz => ?_, ?_⟩
                   tower := fun n m hn hm a => by rw [← map_pow, o.I.tower n m hn hm]
                   isom := fun n hn a b => by rw [← map_zpow]; exact weil _ _ _ _ (o.I.isom n hn a b) } },
    ⟨rfl, fun _ _ => rfl, φ, hp, h.2.2.symm, hoa, fun n v _ => hr _⟩, fun m v Q => ?_, fun m j z v Q => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := onto n hn z hz
    obtain ⟨a, rfl⟩ := (o.I.onto n hn y).1 hy
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, (o.I.onto n hn _).2 ⟨a, rfl⟩, map_one]
  · have q := ConstThetaLevel.isThetaPt_fibre hL.secBaseChange h (fun a => (hr _).symm) (tors m) Q
    simp only [← fnOf_map] at q
    exact q
  · have q := isCoordPt_fibre hL.secBaseChange h (fun a => (hr _).symm) (tors m) (hr (o.I.ev j z)).symm Q
    simp only [← fnOf_map] at q
    exact q
end GlobalTheory.FullExtend
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.FullExtend
theorem main : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun D => ∀ (K K' : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field K'] [IsAlgClosed K'] (f : K →+* K') (o : Full D K), ∃ o' : Full D K', FullExt f o o' ∧ (∀ m v, o.Theta m v → o'.Theta m fun x => f (v x)) ∧ ∀ m j z v, 0 < j → o.Coord m (o.I.ev j z) v → o'.Coord m (o'.I.ev j z) fun x => f (v x) := by
  intro hV _ _ _ _ _ _ E _ _ _ H D K K' _ _ _ _ _ f o
  obtain ⟨o', h₁, h₂, h₃⟩ := exists_fullExt hV.1.1 D f o
  exact ⟨o', h₁, h₂, fun m j z v _ => h₃ m j z v⟩
end GlobalTheory.FullExtend
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.fullTorsionPolarizedCMObject_extends_algClosed : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun D => ∀ (K K' : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field K'] [IsAlgClosed K'] (f : K →+* K') (o : Full D K), ∃ o' : Full D K', FullExt f o o' ∧ (∀ m v, o.Theta m v → o'.Theta m fun x => f (v x)) ∧ ∀ m j z v, 0 < j → o.Coord m (o.I.ev j z) v → o'.Coord m (o'.I.ev j z) fun x => f (v x) := by
  first | exact @GlobalTheory.FullExtend.main | exact GlobalTheory.FullExtend.main | (intros; apply GlobalTheory.FullExtend.main <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ModelData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
theorem data_of_model : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] [Algebra (FractionRing O') C] (A : Lift a C) (u : Cˣ) (r : ℕ → Cˣ) (o : Full D C) (M : Mdl o) (f : O' →+* M.W) (u₀ : M.W), A.ν.IntN → Roots u r → ‖(u : C)‖ < 1 → (u : C) = algebraMap (FractionRing M.W) C (algebraMap _ _ u₀) → (∀ x, algebraMap (FractionRing M.W) C (algebraMap _ _ (f x)) = algebraMap (FractionRing O') C (algebraMap _ _ x)) → ∀ n : ℕ, n.Prime → Odd n → ‖(n : C)‖ = 1 → (∀ j, o.I.ζ (n ^ j) = A.I.ζ (n ^ j) ∧ ∀ p : D.La → (A.N.twist A.be u).QT ((n ^ j) ^ 2), (∀ x, TwRel A.be u (r ((n ^ j) ^ 2)) (A.q _ x) (p x)) → o.Theta (n ^ j) fun x => (A.N.twist A.be u).tx (n ^ j) (p x)) → ∃ (N' : NumD C) (ν' : NumOf M.P.D.toPre C N') (J : NumD.Iso (A.N.twist A.be u) N'), (∀ (x : 𝓞 E) y, ν'.eX (J.e (A.arc.act x y)) = x • ν'.eX (J.e y)) ∧ (∀ j x (p : (A.N.twist A.be u).QT (n ^ j)) (q' : N'.QT (n ^ j)) p' z, TwRel A.be u (r (n ^ j)) (A.q _ x) p → q'.1.1.toAdd = J.e p.1.1.toAdd → J.Rel p.1.2 q'.1.2 → ν'.QPt p' q' → z.left = (o.I.ev (n ^ j) x).left ≫ M.φ → M.P.ToA C (n ^ j) p' z) ∧ ∃ (DW : DegPre M.W) (_ : Module (𝓞 E) DW.X) (oW : letI := H.starRing; DW.OAct (𝓞 E)) (φ : _) (he : _) (w : _) (e : _) (νW : NumOf DW C (A.N.twist A.be u)), GlobalTheory.LN.Match a f u₀ DW oW φ he w e ∧ (∀ y, νW.eX y = e (A.ν.eX y)) ∧ (∀ x, (νW.eA x).left ≫ φ = (A.ν.eA x).left) ∧ GeoIso νW ν' J.toIso := by
  intro hV _ _ _ hT _ _ E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a hO C _ _ _ _ _ _ A u r o M f u₀ hI hr hu1 hu hf n hn ho hn1 hθ
  letI := H.starRing
  have hL : Laws := hV.1.1
  have hL2 : Laws2 := hV.1.2.1
  obtain ⟨_, _⟩ := local_of_arcBase hO
  have hGt := GlobalTheory.T.torus_torsion_points_correspond_values
  have hFam := GlobalTheory.T.families_values_correspond hL hL2
  have hWp := GlobalTheory.T.torsionPairing_values_of_familiesValues hGt hFam
  have hUth := GlobalTheory.T.abelianPartValues_of_expansionLaws hL
  have hUrec := GlobalTheory.T.degenerationRecognition_of_abelianPartsIsoLabels (GlobalTheory.T.abelianPartsIsoLabels_of_thetaPoint_and_values hL hT hUth)
  have hDvr := M.cdv.1
  have hAdm : AdmBase M.W (IsLocalRing.maximalIdeal M.W) := ⟨inferInstance, inferInstance, inferInstance, M.cdv.2.1⟩
  have hn0 : (n : C) ≠ 0 := Nat.cast_ne_zero.2 hn.ne_zero
  have hp : ∀ j, 0 < n ^ j := fun j => pow_pos hn.pos j
  have xO : CExt O' ⊥ C := ⟨fun x => hf x ▸ M.ext.1 _, fun x hx => by
    rw [Ideal.mem_bot.1 hx, map_zero, map_zero, norm_zero]; exact one_pos⟩
  have xW : CExt M.W ⊥ C := ⟨M.ext.1, fun x hx => by
    rw [Ideal.mem_bot.1 hx, map_zero, map_zero, norm_zero]; exact one_pos⟩
  obtain ⟨DW, mW, oW, φ, he, w, e, νW, hM, hX, hA, hE, hB, hg⟩ := exists_twisted_pull hL a A u f u₀ hu hf
  obtain ⟨S, hS⟩ := exists_unitBall C
  obtain ⟨N', ν', hI'⟩ := ValuesExist.exists_integral_values hL M.W M.P.D.toPre M.P.D.psi_even M.P.D.tau_bimult C S
    fun x => (hS _).2 (M.ext.1 x)
  have hI'' : ν'.IntN := ⟨S, hS, hI'⟩
  obtain ⟨Q', hQ'⟩ := GlobalTheory.T.degenerationValues_int_of_admissibleBase M.W _ hAdm M.P.D C M.ext N' ν' hI''
  obtain ⟨Q, hQ, -⟩ := (GlobalTheory.T.arcTorsionValues_norms_integral_positive E H D l Xo c W₀ Y O' b ϖ a hO C xO A hI).2.2 u hu1
  have tN : A.N.toNumB.Tors n a.D₀.P.g := GlobalTheory.T.abelianPartValues_torsion_pairing_separation_integral hL hL2 hUth O' a.D₀ a.even a.bimult C xO A.N A.ν hI n hn ho hn1
  have tW : (A.N.twist A.be u).toNumB.Tors n DW.P.g := hg ▸ tN
  have tN' := GlobalTheory.T.abelianPartValues_torsion_pairing_separation_integral hL hL2 hUth M.W M.P.D.toPre M.P.D.psi_even M.P.D.tau_bimult C xW N' ν' hI'' n hn ho hn1

  obtain ⟨lA, linA⟩ := GlobalTheory.T.torsionIsometry_values_isTorsionLabelSystem hGt hWp E H D O' a.D₀ a.oa a.even a.bimult C A.I A.N A.ν A.q A.hq
  have ex : ∀ (k : ℕ) (x : D.La), ∃ p : (A.N.twist A.be u).QT k, 0 < k → TwRel A.be u (r k) (A.q k x) p := fun k x => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, fun h => absurd h (lt_irrefl 0)⟩
    · obtain ⟨p, h, -⟩ := existsUnique_twRel A.be u (r k) (hr.pow hk) (A.q k x)
      exact ⟨p, fun _ => h⟩
  choose lab hlab using ex
  have lT := GlobalTheory.T.torsionLabelSystem_twist_by_compatible_roots C A.N D.La D.EF A.I.ζ A.q _ A.be u r hr lA lab fun k hk x => hlab k x hk

  obtain ⟨I', hζ, hTo⟩ := GlobalTheory.T.exists_torsion_isometry_uniformised_model hV.1 hGt E H D C o M N' ν'
  have G' := hGt M.W M.P.D.toPre M.P.D.psi_even M.P.D.tau_bimult C N' ν'
  choose lab' hlab' using fun (k : ℕ) (x : D.La) => ((G'.2.2.2.2 k).1 (I'.ev k x)).exists
  obtain ⟨lM, linM⟩ := GlobalTheory.T.torsionIsometry_values_isTorsionLabelSystem hGt hWp E H D M.W M.P.D.toPre M.P.oD M.P.D.psi_even M.P.D.tau_bimult C I' N' ν' lab' hlab'
  have refl' : ∀ k x, QkPt.Equiv _ C (I'.ev k x) (I'.ev k x) := fun k x =>
    ((G'.2.2.2.2 k).2.2 _ _ _ _ (hlab' k x) (hlab' k x)).2 ((N'.qEq_equivalence k).refl _)
  have th := fun j => GlobalTheory.T.modelSeries_eq_unit_mul_thetaPoint hL (GlobalTheory.T.theta_constants_eq_degeneration_series hV hGt hFam) E H D C o M N' ν' (n ^ j) ho.pow (I'.ev _) (lab' _) _
    (fun x z hz => hTo _ (pow_pos (hp j) 2) x _ z (refl' _ x) hz) (hlab' _)
    ((hθ j).2 (lab _) fun x => hlab _ x (pow_pos (hp j) 2))
  have h3 : 3 ≤ n ^ 1 := by
    have := hn.two_le
    obtain ⟨t, rfl⟩ := ho
    rw [pow_one]; omega
  obtain ⟨c₀, hc₀, hc⟩ := GlobalTheory.T.torsionLabelSystems_series_scalar_independent_of_level C _ N' D.La D.EF A.I.ζ I'.ζ lab lab' n ho lT lM (fun j => (th j).1)
    (Function.ne_iff.1 ((th 1).2 h3))
  obtain ⟨mt, hmt⟩ := GlobalTheory.T.torsionLabelSystems_proportional_series_match_torsion C _ N' D.La D.EF A.I.ζ I'.ζ lab lab' n hn ho (eq_zero_of_nsmul D) lT lM A.I.ζ_pow I'.ζ_pow
    (fun j => by rw [hζ]; exact (hθ j).1) c₀ hc₀ hc
  obtain ⟨J, hJ, hGeo⟩ := hUrec M.W DW M.P.D.toPre hE hB M.P.D.psi_even M.P.D.tau_bimult C _ N' νW ν' Q Q' n hn ho hn1
    hQ hQ' tW tN' mt
  have hJ' := fun j p p' h₁ h₂ => (hmt j p p').1 (hJ j p p' h₁ h₂)
  refine ⟨N', ν', J, fun x y => ?_, fun j x p q' p' z h₁ h₂ h₃ h₄ h₅ => ?_,
    DW, mW, oW, φ, he, w, e, νW, hM, hX, hA, hGeo⟩
  · have key := GlobalTheory.T.degenerationIso_comm_induced_label_maps C _ N' D.La D.EF A.I.ζ I'.ζ lab lab' n hn.one_lt lT lM J hJ'
      (fun j => (GlobalTheory.T.degenerationData_torsion_structure_algClosed C _ n _ hn0 tW j).2.2.1)
      (A.ν.eX.symm.toAddMonoidHom.comp ((DistribMulAction.toAddMonoidHom _ x).comp A.ν.eX.toAddMonoidHom))
      (ν'.eX.symm.toAddMonoidHom.comp ((DistribMulAction.toAddMonoidHom _ x).comp ν'.eX.toAddMonoidHom)) (x • ·)
      (fun j v => by
        obtain ⟨z, hz⟩ := linA _ (hp j) x v
        refine ⟨A.ν.eX.symm z, ?_⟩
        rw [(hlab _ _ (hp j)).1, (hlab _ _ (hp j)).1]
        exact (A.ν.eX.symm_apply_apply _).symm.trans ((congrArg A.ν.eX.symm hz).trans
          ((map_add _ _ _).trans (congrArg _ (map_nsmul _ _ _)))))
      (fun j v => by
        obtain ⟨z, hz⟩ := linM _ (hp j) x v
        exact ⟨ν'.eX.symm z, (ν'.eX.symm_apply_apply _).symm.trans ((congrArg ν'.eX.symm hz).trans
          ((map_add _ _ _).trans (congrArg _ (map_nsmul _ _ _))))⟩) y
    exact (congrArg ν'.eX key).trans (ν'.eX.apply_symm_apply _)
  · obtain rfl : p = lab _ x :=
      (existsUnique_twRel A.be u (r (n ^ j)) (hr.pow (hp j)) (A.q _ x)).unique h₁ (hlab _ x (hp j))
    obtain ⟨x₁, a₁, a₂⟩ := hJ' j _ q' h₂ h₃
    have a₃ := (lM.2.1 _ (hp j) x₁ x).2 ((lT.2.1 _ (hp j) x₁ x).1 a₁)
    have E' := N'.qEq_equivalence (n ^ j)
    exact hTo _ (hp j) x p' z (((G'.2.2.2.2 _).2.2 _ _ _ _ (hlab' _ x) h₄).2 (E'.trans (E'.symm a₃) a₂)) h₅
end GlobalTheory.ModelData
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.lift_valuation_integral_norm : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] [Algebra (FractionRing O') C] (A : Lift a C) (u : Cˣ) (r : ℕ → Cˣ) (o : Full D C) (M : Mdl o) (f : O' →+* M.W) (u₀ : M.W), A.ν.IntN → Roots u r → ‖(u : C)‖ < 1 → (u : C) = algebraMap (FractionRing M.W) C (algebraMap _ _ u₀) → (∀ x, algebraMap (FractionRing M.W) C (algebraMap _ _ (f x)) = algebraMap (FractionRing O') C (algebraMap _ _ x)) → ∀ n : ℕ, n.Prime → Odd n → ‖(n : C)‖ = 1 → (∀ j, o.I.ζ (n ^ j) = A.I.ζ (n ^ j) ∧ ∀ p : D.La → (A.N.twist A.be u).QT ((n ^ j) ^ 2), (∀ x, TwRel A.be u (r ((n ^ j) ^ 2)) (A.q _ x) (p x)) → o.Theta (n ^ j) fun x => (A.N.twist A.be u).tx (n ^ j) (p x)) → ∃ (N' : NumD C) (ν' : NumOf M.P.D.toPre C N') (J : NumD.Iso (A.N.twist A.be u) N'), (∀ (x : 𝓞 E) y, ν'.eX (J.e (A.arc.act x y)) = x • ν'.eX (J.e y)) ∧ (∀ j x (p : (A.N.twist A.be u).QT (n ^ j)) (q' : N'.QT (n ^ j)) p' z, TwRel A.be u (r (n ^ j)) (A.q _ x) p → q'.1.1.toAdd = J.e p.1.1.toAdd → J.Rel p.1.2 q'.1.2 → ν'.QPt p' q' → z.left = (o.I.ev (n ^ j) x).left ≫ M.φ → M.P.ToA C (n ^ j) p' z) ∧ ∃ (DW : DegPre M.W) (_ : Module (𝓞 E) DW.X) (oW : letI := H.starRing; DW.OAct (𝓞 E)) (φ : _) (he : _) (w : _) (e : _) (νW : NumOf DW C (A.N.twist A.be u)), GlobalTheory.LN.Match a f u₀ DW oW φ he w e ∧ (∀ y, νW.eX y = e (A.ν.eX y)) ∧ (∀ x, (νW.eA x).left ≫ φ = (A.ν.eA x).left) ∧ GeoIso νW ν' J.toIso := by
  first | exact @GlobalTheory.ModelData.data_of_model | exact GlobalTheory.ModelData.data_of_model | (intros; apply GlobalTheory.ModelData.data_of_model <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
namespace GlobalTheory.Relabel
theorem exists_has : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] [Algebra (PowerSeries O') K] [FaithfulSMul (PowerSeries O') K] [Algebra.IsAlgebraic (PowerSeries O') K], (∀ x, algebraMap (FractionRing O') K (algebraMap O' _ x) = algebraMap (PowerSeries O') K (PowerSeries.C x)) → ∀ (S : Ser a K (algebraMap _ K)) (n : ℕ), n.Prime → Odd n → IsUnit (n : O') → ∀ o₀ : Full D K, o₀.ρ = S.A.ρ → (∀ j, o₀.I.ζ (n ^ j) = S.A.I.ζ (n ^ j) ∧ o₀.Theta (n ^ j) (S.v (n ^ j))) → ∃ o, S.Has o := by
  intro hV h6 hU hH hT hE hA E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a hb K _ _ _ _ _ _ hK S n hn ho hu o₀ hρ h₀
  letI := H.starRing
  have hL := hV.1.1
  have hL2 := hV.1.2.1
  have hGt := GlobalTheory.T.torus_torsion_points_correspond_values
  have hFam := GlobalTheory.T.families_values_correspond hL hL2
  haveI := o₀.charZero
  obtain ⟨W, _, _, _, φ, K₁, _, _, _, e, hW, hX, he⟩ := GlobalTheory.T.exists_completeDVR_over_powerSeries_uniformiser O' K
  haveI := hW.1
  obtain ⟨C, _, _, _, _, _, g₁, hg₁, hC⟩ := GlobalTheory.T.exists_complete_isAlgClosed_cExt' W K₁
  let gam : K →+* C := g₁.comp e
  haveI : CharZero C := (RingHom.charZero_iff gam.injective).1 inferInstance
  letI : Algebra (FractionRing O') C := (gam.comp (algebraMap (FractionRing O') K)).toAlgebra
  have hgam : ∀ x, gam (algebraMap (PowerSeries O') K x) = algebraMap (FractionRing W) C (algebraMap W _ (φ x)) :=
    fun x => (congrArg g₁ (he x)).trans (hg₁ _)
  have hOC : ∀ x, algebraMap (FractionRing O') C (algebraMap O' _ x) =
      algebraMap (FractionRing W) C (algebraMap W _ (φ (PowerSeries.C x))) := fun x =>
    (congrArg gam (hK x)).trans (hgam _)
  let u : Cˣ := Units.map gam.toMonoidHom (S.r 1)
  have huv : (u : C) = gam (algebraMap (PowerSeries O') K PowerSeries.X) := congrArg gam S.r_one
  have hu1 : ‖(u : C)‖ < 1 := by rw [huv, hgam]; exact hC.2 _ hX
  obtain ⟨A, r, hint, ⟨-, hAρ, hAζ, -⟩, hr', hser⟩ := S.val C gam u (fun x => congrArg gam (hK x))
    (fun x => by rw [hgam]; exact hC.1 _) huv hu1
  have hr : Roots u r := ⟨Units.ext (hr' 1), fun n m hn hm => Units.ext (by
    rw [Units.val_pow_eq_pow_val, hr', hr', ← map_pow, ← Units.val_pow_eq_pow_val, S.roots.2 n m hn hm])⟩
  obtain ⟨o, hext, hθ, -⟩ := GlobalTheory.T.fullTorsionPolarizedCMObject_extends_algClosed hV h6 hU hH hT hE hA E H D K C gam o₀
  obtain ⟨M, f, hf⟩ := GlobalTheory.T.exists_uniformisedModel_valued_extension hV h6 hU hH hT hE hA E H D l Xo c W₀ Y O' b ϖ a hb K S.A o₀ hρ C W hW hC K₁ g₁ e
    (φ.comp PowerSeries.C) hg₁ (fun x => (congrArg e (hK x)).trans (he _)) o hext
  have hO : CExt O' ⊥ C := ⟨fun x => by rw [hOC]; exact hC.1 _, fun x hx => by
    rw [Ideal.mem_bot.1 hx, map_zero, map_zero, norm_zero]; exact one_pos⟩
  have h1 : ‖(n : C)‖ = 1 := by
    obtain ⟨m, hm⟩ := hu.exists_right_inv
    have a₁ := hO.1 n
    have a₂ := hO.1 m
    have a₃ := congrArg (fun x => ‖algebraMap (FractionRing O') C (algebraMap O' _ x)‖) hm
    simp only [map_mul, map_natCast, map_one, norm_mul, norm_one] at a₁ a₃
    refine le_antisymm a₁ ?_
    calc (1 : ℝ) = _ := a₃.symm
      _ ≤ ‖(n : C)‖ * 1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨N', ν', J, hJX, hlab, DW, _, oW, ψ, he', w, e', νW, hm, -, hA', hgeo⟩ :=
    GlobalTheory.T.lift_valuation_integral_norm hV h6 hU hH hT hE hA E H D l Xo c W₀ Y O' b ϖ a hb C A u r o M (f.comp (φ.comp PowerSeries.C))
      (f (φ PowerSeries.X)) hint hr hu1 (by rw [hf, huv, hgam]) (fun x => (hf _).trans (hOC x).symm) n hn ho h1 fun j => by
      refine ⟨Units.ext ?_, fun p hp => ?_⟩
      · rw [hext.2.1 _ (pow_pos hn.pos j), (h₀ j).1]
        exact hAζ _ (pow_pos hn.pos j)
      · obtain ⟨s, hs⟩ := (hser _ ho.pow p hp).1
        have hc := GlobalTheory.T.thetaCoordinates_exist_unique_separate_points hL C _ o.P (𝟙 _) (n ^ j) ho.pow (Nat.cast_ne_zero.2 (pow_pos hn.pos j).ne') _
          (o.I.ev ((n ^ j) ^ 2)) fun x => (o.I.onto _ (pow_pos (pow_pos hn.pos j) 2) _).2 ⟨x, rfl⟩
        refine (hc.2.2.1 _).2 ((hc.2.1 1 _ _ ((hc.2.2.1 _).1 (hθ _ _ (h₀ j).2))).2 ⟨s⁻¹, funext fun x => ?_⟩)
        rw [Pi.smul_apply, hs, smul_eq_mul, Units.inv_mul_cancel_left]
  have hloc : IsLocalRing O' ∧ IsNoetherianRing O' := by
    rcases hb with h | h
    · letI := h.1.toField
      exact ⟨inferInstance, inferInstance⟩
    · haveI := h.1
      exact ⟨inferInstance, inferInstance⟩
  haveI := hloc.1
  haveI := hloc.2
  have hTI : M.P.TorsionIso := haveI := M.admissible_base_of_complete_dvr.2
    GlobalTheory.T.torsionIso_of_linear_uniformisation_triple hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2 E H M.W _ M.admissible_base_of_complete_dvr.1 M.t M.P
  have hac := actCompat_of_match hL hL2 a hO A M hTI hint hr hn ho h1 ν' J hJX hlab oW ψ he' w e' νW hm hA' hgeo
  obtain ⟨I', hI'ζ, hI'⟩ := GlobalTheory.T.exists_torsionIsometry_twistByRoots_of_dataIso hGt (GlobalTheory.T.torsionPairing_values_of_familiesValues hGt hFam) E H D O' M.W C A.arc M.P.D.toPre M.P.oD M.P.D.psi_even
    M.P.D.tau_bimult N' ν' _ A.be u r J hr hac
  obtain ⟨I, hIζ, hI⟩ := GlobalTheory.T.exists_full_torsion_isometry_of_tateIsoQ hV.1 E H D C o M I'
  have hco := GlobalTheory.T.thetaPoints_coords_relabelled_twistedData_series hV.1 hGt (GlobalTheory.T.theta_constants_eq_degeneration_series hV hGt hFam) (GlobalTheory.T.torsionCoordinates_eq_degenerationSeries hV hGt hFam) E H D C o M I A.N N' ν' _ A.be u r J A.q
    fun j hj x => by
      obtain ⟨q', a₁, a₂⟩ := hI' j hj x
      obtain ⟨z, a₃, a₄⟩ := hI j hj x
      exact ⟨q', _, z, a₁, a₂, a₃, a₄⟩
  obtain ⟨I₀, hζ, hd⟩ := GlobalTheory.T.exists_descended_torsion_isometry_theta_coordinates hL E H D K C gam o₀ o hext I S.A.I.ζ fun n hn => by
    rw [hIζ, hI'ζ]; exact (hAζ n hn).symm
  refine ⟨withI o₀ I₀, hρ, hζ, fun m hm => ?_⟩
  choose p hp using fun x => (existsUnique_twRel A.be u (r (m ^ 2)) (hr.pow (pow_pos hm.pos 2)) (A.q _ x)).exists
  obtain ⟨⟨s, hs⟩, hw⟩ := hser m hm p hp
  refine ⟨(hd m hm).1 _ _ s hs (hco m hm p hp).1, fun j hj z => ?_⟩
  obtain ⟨q, hq⟩ := (existsUnique_twRel A.be u (r j) (hr.pow hj) (A.q j z)).exists
  obtain ⟨s', hs'⟩ := hw j hj z q hq
  exact (hd m hm).2 j hj z _ _ s' hs' ((hco m hm p hp).2 j hj z q hq)
end GlobalTheory.Relabel
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] [Algebra (PowerSeries O') K] [FaithfulSMul (PowerSeries O') K] [Algebra.IsAlgebraic (PowerSeries O') K], (∀ x, algebraMap (FractionRing O') K (algebraMap O' _ x) = algebraMap (PowerSeries O') K (PowerSeries.C x)) → ∀ (S : Ser a K (algebraMap _ K)) (n : ℕ), n.Prime → Odd n → IsUnit (n : O') → ∀ o₀ : Full D K, o₀.ρ = S.A.ρ → (∀ j, o₀.I.ζ (n ^ j) = S.A.I.ζ (n ^ j) ∧ o₀.Theta (n ^ j) (S.v (n ^ j))) → ∃ o, S.Has o := by
  first | exact @GlobalTheory.Relabel.exists_has | exact GlobalTheory.Relabel.exists_has | (intros; apply GlobalTheory.Relabel.exists_has <;> assumption)
