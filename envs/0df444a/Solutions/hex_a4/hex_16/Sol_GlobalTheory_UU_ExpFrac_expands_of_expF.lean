-- Prove2me | solution 1 for GlobalTheory.UU.ExpFrac.expands_of_expF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:03:53.783518+00:00
-- url     : https://prove2.me/submissions/aabf8d78-a3df-4607-b32d-fcc02dfe26e9

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_0a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SameB
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalSecComb
import Definitions.hex_cc.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MatchingSectionsExist
import Definitions.hex_cf.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLiftUnitTensor
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ChartExpansionOfValueExpansion
import Theorems.hex_f3.hex_3a.Thm_GlobalTheory_UU_ExpFrac_gs_inv
import Theorems.hex_42.hex_0e.Thm_GlobalTheory_UU_ExpFrac_gs_scal
import Theorems.hex_e1.hex_fe.Thm_GlobalTheory_UU_ExpFrac_sc_map
import Theorems.hex_4a.hex_35.Thm_GlobalTheory_UU_ExpFrac_jFK_self
import Theorems.hex_de.hex_9d.Thm_GlobalTheory_UU_ExpFrac_clear_sum
import Theorems.hex_80.hex_41.Thm_GlobalTheory_BoxFamScalar_gs_scal
import Theorems.hex_50.hex_12.Thm_GlobalTheory_BoxFamScalar_secScal_of_pointwise
import Theorems.hex_a4.hex_8c.Thm_GlobalTheory_UU_ExpLin_expT_linear
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_da.hex_eb.Thm_GlobalTheory_UU_exists_lift_unit_tensor
import Theorems.hex_ee.hex_25.Thm_GlobalTheory_UU_expandsAt_of_expT
import Theorems.hex_a3.hex_77.Thm_GlobalTheory_UnitSec_same_exists
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ExpFrac
namespace GlobalTheory.UU.ExpFrac
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : PreU I D.toPre A G) (U' : UnifPre I D A G), Match U U' → ∀ (k : ℕ) (σ : U'.SecK k) (σ₀) (t) (s : Fam D.toPre (FractionRing R) k), HEq σ σ₀ → U.SameK (k := k) σ₀ t → U.ExpF (FractionRing R) k t s.s → U'.Expands k σ s := by
  intro R _ _ I D A G _ _ U U' hM k σ σ₀ t s hσ hK hE
  obtain ⟨n, c, σs, fs, hT, hA, hB⟩ := hE
  obtain ⟨⟨r, hr⟩, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) c
  choose a ha using ha
  obtain ⟨σ', f', hT', hσ', hf'⟩ := ExpLin.expT_linear R I D.toPre A G U (𝟙_ _) k n
    (fun i => (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (a i)) σs fs hT
  obtain ⟨-, e₁, -, e₂⟩ := UnitSec.same_exists R D.toPre G U.P.L.L U.P.L.isLB k
  obtain ⟨τ, hτ⟩ := e₁ σ'
  obtain ⟨f, hf⟩ := e₂ f'
  have hAt := fun τ' => expandsAt_of_expT R I D A G U U' hM k τ' τ σ' f f'
  have hG : GeneratorPullback.SecScal U.P.L.L (fun _ : Fin 1 => pullback.fst G.hom (jK R)) (fun _ => (k : ℤ)) σ₀
      (fun _ : Fin 1 => 𝟙 G.left) (fun _ => (k : ℤ)) τ (pullback.fst G.hom (jK R))
      (scal (pullback.snd G.hom (jK R) ≫ jK R) r) := by
    refine BoxFamScalar.secScal_of_pointwise U.P.L.isLB fun y J hJ => ?_
    obtain ⟨rG, hG₁, hG₂⟩ := exists_lift_unit_tensor G (𝟙 _ ≫ pullback.fst G.hom (jK R))
    choose JA hJA using fun ψ : pullback G.hom (jK R) ⟶ A.A.left => exists_chart A.isLB (ψ y)
    have w : pullback.snd G.hom (jK R) ≫ (TFK (R := R) (FractionRing R)).hom = U.gen.hom.left ≫ A.A.hom :=
      ((congrArg (pullback.snd G.hom (jK R) ≫ ·) (jFK_self R)).trans (Category.comp_id _)).trans
        (Over.w U.gen.hom).symm
    obtain ⟨rA, hA₁, hA₂⟩ : ∃ rA : pullback G.hom (jK R) ⟶ (TFK (R := R) (FractionRing R) ⊗ A.A).left,
        rA ≫ (fst _ A.A).left = pullback.snd G.hom (jK R) ∧ rA ≫ (snd _ A.A).left = 𝟙 _ ≫ U.gen.hom.left :=
      ⟨pullback.lift _ _ w, pullback.lift_fst _ _ w, (pullback.lift_snd _ _ w).trans (Category.id_comp _).symm⟩
    have e₃ := (hK _ rA (𝟙 _) hA₂ y JA J hJA hJ).symm.trans (hA _ rA (𝟙 _) rG hA₂ hG₁ y JA J hJA hJ)
    have e₄ : rG ≫ (fst _ G).left = pullback.snd G.hom (jK R) ≫ jK R :=
      hG₂.trans ((congrArg (· ≫ G.hom) (Category.id_comp _)).trans pullback.condition)
    refine ((congrArg (fun q => sval τ q y J) hG₁).symm.trans (hτ _ rG y J hJ).symm).trans
      ((hσ' _ rG y J hJ).trans ?_)
    refine Eq.trans ?_ (congrArg (_ * ·) e₃).symm
    refine Eq.trans ?_ ((clear_sum (sc (pullback.snd G.hom (jK R)) y) r a c ha (fun i => sval (σs i) rG y J)).trans ?_)
    · refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
      exact (gs_inv _ y _).trans ((congrArg (fun q => sc q y (a i)) e₄).trans (sc_map _ _ y _))
    · refine congrArg₂ (· * ·) ?_ (Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_)
      · rw [gs_scal, Category.id_comp, sc_map]
      · exact ((gs_scal _ _ y _).trans (congrArg (fun q => sc q y (c i)) hA₁)).symm
  have hF : ∀ α : D.toPre.X,
      GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) α) (DegPre.famε k) (s.s α)
        (D.toPre.famφB α) (DegPre.famε k) (f α) (DegPre.prB D.toPre (FractionRing R)).left
        (scal (DegPre.BF D.toPre (FractionRing R)).hom r) := by
    intro α
    refine BoxFamScalar.secScal_of_pointwise D.toPre.P.isLB fun y J hJ => ?_
    obtain ⟨rB, hB₁, hB₂⟩ := exists_lift_unit_tensor D.toPre.P.A (𝟙 _ ≫ (DegPre.prB D.toPre (FractionRing R)).left)
    have e₃ := hB α _ (𝟙 _) rB hB₁ y J hJ
    have e₅ : (DegPre.BF D.toPre (FractionRing R)).hom =
        (fst (TF (R := R) (FractionRing R)) D.toPre.P.A).left ≫ jK R :=
      (Over.w (fst (TF (R := R) (FractionRing R)) D.toPre.P.A)).symm.trans (congrArg
        ((fst (TF (R := R) (FractionRing R)) D.toPre.P.A).left ≫ ·)
        ((congrArg (· ≫ jK R) (jFK_self R)).trans (Category.id_comp _)))
    have e₄ : rB ≫ (fst _ D.toPre.P.A).left = (fst (TF (R := R) (FractionRing R)) D.toPre.P.A).left ≫ jK R :=
      hB₂.trans ((congrArg (· ≫ D.toPre.P.A.hom) (Category.id_comp _)).trans
        ((Over.w (DegPre.prB D.toPre (FractionRing R))).trans e₅))
    refine ((congrArg (fun q => sval (f α) q y J) hB₁).symm.trans (hf α _ rB y J hJ).symm).trans
      ((hf' α _ rB y J hJ).trans ?_)
    refine Eq.trans ?_ (congrArg (_ * ·) e₃).symm
    refine Eq.trans ?_ ((clear_sum (sc (fst (TF (R := R) (FractionRing R)) D.toPre.P.A).left y) r a c ha
      (fun i => sval (fs i α) rB y J)).trans ?_)
    · refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
      exact (gs_inv _ y _).trans ((congrArg (fun q => sc q y (a i)) e₄).trans (sc_map _ _ y _))
    · refine congrArg₂ (· * ·) ?_ (Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_)
      · exact ((gs_scal _ _ y _).trans ((congrArg (fun q => sc q y r) ((Category.id_comp _).trans e₅)).trans
          (sc_map _ _ y _))).symm
      · exact ((gs_scal _ _ y _).trans (congrArg (fun q => sc q y (c i)) (Category.id_comp _))).symm
  obtain ⟨semi, gen, gen_hom, P, wA, wA_gen, gt, gt_q, gt_t, w, w_gen, w_vals, w_compat⟩ := U
  cases P
  have hL := hM.LG
  dsimp only at hL
  subst hL
  obtain rfl := eq_of_heq hσ
  exact ⟨r, nonZeroDivisors.ne_zero hr, τ, f, hG, hF, hAt τ HEq.rfl hτ hf hT'⟩
end GlobalTheory.UU.ExpFrac
