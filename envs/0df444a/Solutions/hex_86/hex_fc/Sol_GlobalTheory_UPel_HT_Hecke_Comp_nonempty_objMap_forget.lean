-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Hecke.Comp.nonempty_objMap_forget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:26.07774+00:00
-- url     : https://prove2.me/submissions/eb649af1-9e72-4f19-80ba-f6f3c9b006f6

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_91.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentHomQuotientGaloisGroupScheme
import Definitions.hex_aa.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackProdInjectiveBirigidifiedGaloisIsogenyStatement
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSubFiniteFree
import Definitions.hex_c7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreMulKTorsorHarrisTaylorStatement
import Definitions.hex_dc.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedPullbackMulPairIsoTensorPowSqStatement
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorInverseHeckeTranslatesForgetLevel
import Theorems.hex_e1.hex_b5.Thm_GlobalTheory_UPel_HT_Hecke_Comp_eta_nsmul
import Theorems.hex_ee.hex_73.Thm_GlobalTheory_UPel_HT_Hecke_Comp_isUnit_natCast
import Theorems.hex_8f.hex_46.Thm_GlobalTheory_UPel_HT_Hecke_Comp_isGaloisCover_pow
import Theorems.hex_81.hex_ea.Thm_P2M_GlobalTheory_UPel_HT_Hecke_Comp_cls_lbPow__7d6143b0c48e
import Theorems.hex_50.hex_fd.Thm_GlobalTheory_UPel_HT_Hecke_Comp_grpSchemeSquareProductMap_comp
import Theorems.hex_0e.hex_f0.Thm_GlobalTheory_UPel_HT_Hecke_Comp_grpSchemeSquareProductMap_fst
import Theorems.hex_f8.hex_b2.Thm_GlobalTheory_UPel_HT_Hecke_Comp_grpSchemeSquareProductMap_snd
import Theorems.hex_22.hex_24.Thm_GlobalTheory_UPel_HT_Hecke_Comp_lift_one_id_grpSchemeSquareProductMap
import Theorems.hex_08.hex_ff.Thm_GlobalTheory_UPel_HT_Hecke_Comp_lift_id_one_grpSchemeSquareProductMap
import Theorems.hex_af.hex_e8.Thm_GlobalTheory_AbelianQuotient_exists_desc
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_85.hex_e5.Thm_GlobalTheory_FlatQuotient_exists_desc
import Theorems.hex_05.hex_12.Thm_GlobalTheory_GaloisCartDesc_epi_of_isGaloisCover
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_f6.hex_4e.Thm_GlobalTheory_HomDescent_exists_desc
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_48.hex_46.Thm_GlobalTheory_T_geometric_fibre_mulK_torsor_harrisTaylor
import Theorems.hex_2d.hex_86.Thm_GlobalTheory_T_lbIso_lbPow_sq_pull_sq2_of_isGen_of_relAmple
import Theorems.hex_9f.hex_42.Thm_GlobalTheory_T_pullback_prod_injective_birigidified_galois_isogeny
import Theorems.hex_6a.hex_bb.Thm_GlobalTheory_UPel_HT_Hecke_IsHecke_eta
import Theorems.hex_9d.hex_14.Thm_GlobalTheory_UPel_HT_Hecke_comp_eq_one_of_transl
import Theorems.hex_72.hex_d1.Thm_GlobalTheory_UPel_HT_Hecke_mem_heckeSub
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_e8.hex_d2.Thm_GlobalTheory_UU_TQ_exists_desc
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_14.hex_cf.Thm_GlobalTheory_abelianScheme_id_pow_finite_etale_surjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.Comp
namespace GlobalTheory.UPel.HT.Hecke.Comp
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (g g' : D.La →ₗ[D.O] D.La) (c c' k N : ℕ), k.Coprime p → 3 ≤ N → N.Coprime p → (∀ x, g (g' x) = k • x) → (∀ x, g' (g x) = k • x) → c * c' = k ^ 2 → ∀ (hc : (N * k * k).Coprime p) (S : Scheme.{0}) (s : S ⟶ Sp R) (o : Obj b (N * k * k) s) (o₁ : Obj b (N * k) s) (o₂ : Obj b N s) (ψ₁ : o.A ⟶ o₁.A) (ψ₂ : o₁.A ⟶ o₂.A), IsHecke g' c' k (N * k) o o₁ ψ₁ → IsHecke g c k N o₁ o₂ ψ₂ → Nonempty (ObjMap (o.forget N ⟨k * k, by ring⟩ hc) o₂ (𝟙 S)) := by
  intro p _ D R _ b g g' c c' k N hkp hN3 hNp hgg' hg'g hcc' hc S s o o₁ o₂ ψ₁ ψ₂ h₁ h₂
  obtain ⟨hm₁, ha₁, he₁, hG₁, ⟨hP₁⟩, -⟩ := h₁
  obtain ⟨hm₂, ha₂, he₂, hG₂, ⟨hP₂⟩, -⟩ := h₂
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl; exact (Fact.out : p.Prime).one_lt.ne' ((Nat.coprime_zero_left p).1 hkp))
  have hN : 0 < N := by omega
  have hfibAll : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (k N : ℕ), 0 < k → 0 < N → k.Coprime p → N.Coprime p → ∀ (S : Scheme.{0}) (s : S ⟶ Sp R) (o : Obj b (N * k * k) s) (K : Type) [Field K] [IsAlgClosed K] (y y' : Sp K ⟶ o.A.left), y ≫ ((𝟙 o.A) ^ k).left = y' ≫ ((𝟙 o.A) ^ k).left → ∃! a : GlobalTheory.UPel.HT.Hecke.heckeSub o LinearMap.id (N * k), y ≫ (GlobalTheory.UPel.HT.Hecke.transl a.1).left = y' := GlobalTheory.T.geometric_fibre_mulK_torsor_harrisTaylor
  have hbil : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → ∀ P : LB (G2 A).left, P.IsLB → (∃ t : (P.pull (lift (1 : A ⟶ A) (𝟙 A)).left).Gen, t.IsGen) → (∃ t : (P.pull (lift (𝟙 A) (1 : A ⟶ A)).left).Gen, t.IsGen) → Out.RelAmple A (P.pull (lift (𝟙 A) (𝟙 A)).left) → ∀ n : ℕ, LBIso (GlobalTheory.UPel.HT.Hecke.lbPow P (n ^ 2)) (P.pull (GlobalTheory.UPel.HT.Hecke.sq2 ((𝟙 A) ^ n))) := GlobalTheory.T.lbIso_lbPow_sq_pull_sq2_of_isGen_of_relAmple
  have hGal := isGaloisCover_pow k N hk hN hkp hNp s o (hfibAll p D R b k N hk hN hkp hNp S s o)
  obtain ⟨hKm, -, -, -⟩ := GlobalTheory.abelianScheme_id_pow_finite_etale_surjective S o.A k o.ab (isUnit_natCast b s k hkp)
  have hχ : ∀ h ∈ heckeSub o LinearMap.id (N * k), h ≫ (ψ₁ ≫ ψ₂) = 1 := by
    rintro _ ⟨x, rfl⟩
    show o.eta ((N * k) • x) ≫ (ψ₁ ≫ ψ₂) = 1
    have e : o.eta ((N * k) • x) ≫ ψ₁ = o₁.eta (N • g x) := by
      rw [he₁, map_nsmul, hg'g, smul_smul]
    rw [← Category.assoc, e]
    exact comp_eq_one_of_transl ψ₂ _ (hG₂.inv ⟨_, mem_heckeSub o₁ g N x⟩)
  obtain ⟨φ, hφm, hφ⟩ := GlobalTheory.HomDescent.exists_desc S o.A o.A o₂.A _ ((𝟙 o.A) ^ k) hKm hGal (ψ₁ ≫ ψ₂)
    inferInstance hχ
  obtain ⟨f₁, hf₁m, hf₁⟩ := GlobalTheory.HomDescent.exists_desc S o.A o₁.A o.A _ ψ₁ hm₁ hG₁ ((𝟙 o.A) ^ k) hKm (by
    rintro _ ⟨x, rfl⟩
    rw [comp_pow, Category.comp_id, ← eta_nsmul, smul_smul, mul_comm k, o.eta_ker])
  obtain ⟨θ, hθm, hθ⟩ := GlobalTheory.HomDescent.exists_desc S o₁.A o₂.A o.A _ ψ₂ hm₂ hG₂ f₁ hf₁m (by
    rintro _ ⟨y, rfl⟩
    rw [he₁, Category.assoc, hf₁, comp_pow, Category.comp_id, ← eta_nsmul, map_nsmul, hg'g, smul_smul, smul_smul,
      mul_comm k N, o.eta_ker])
  have hKe : Epi ((𝟙 o.A) ^ k).left := GlobalTheory.GaloisCartDesc.epi_of_isGaloisCover hGal
  have hKeO : Epi ((𝟙 o.A) ^ k) := (Over.forget S).epi_of_epi_map hKe
  have hχe : Epi (ψ₁ ≫ ψ₂).left := by
    have := GlobalTheory.GaloisCartDesc.epi_of_isGaloisCover hG₁
    have := GlobalTheory.GaloisCartDesc.epi_of_isGaloisCover hG₂
    rw [Over.comp_left]; infer_instance
  have hχeO : Epi (ψ₁ ≫ ψ₂) := (Over.forget S).epi_of_epi_map hχe
  have e1 : φ ≫ θ = 𝟙 o.A := by
    rw [← cancel_epi ((𝟙 o.A) ^ k), ← Category.assoc, hφ, Category.assoc, hθ, hf₁, Category.comp_id]
  have e2 : θ ≫ φ = 𝟙 o₂.A := by
    rw [← cancel_epi (ψ₁ ≫ ψ₂), Category.comp_id, Category.assoc, reassoc_of% hθ, ← Category.assoc, hf₁, hφ]
  let e : o.A ≅ o₂.A := ⟨φ, θ, e1, e2⟩
  haveI : IsMonHom e.hom := hφm
  have hχa : ∀ c0, o.act.act c0 ≫ ψ₁ ≫ ψ₂ = (ψ₁ ≫ ψ₂) ≫ o₂.act.act c0 := fun c0 => by
    rw [reassoc_of% (ha₁ c0), ha₂ c0, Category.assoc]
  have hpol : LBIso o.P (o₂.P.pull (sq2 φ)) := by
    have hQ₂ : (o₂.P.pull (sq2 φ)).IsLB := pull_isLB o₂.isLB _
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hcc'; have := pow_pos hk 2; omega)
    have hc'0 : 0 < c' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hcc'; have := pow_pos hk 2; omega)
    have hcc : k ^ 2 / c * (k ^ 2 / c') = k ^ 2 := by
      rw [Nat.div_eq_of_eq_mul_left hc0 (by rw [← hcc', mul_comm]), Nat.div_eq_of_eq_mul_left hc'0 hcc'.symm,
        mul_comm]
      exact hcc'
    have hL : ∀ m, (GlobalTheory.UPel.HT.Hecke.lbPow o.P m).IsLB := fun m => LB.isLB_linComb o.isLB _ _
    have hL₁ : ∀ m, (GlobalTheory.UPel.HT.Hecke.lbPow o₁.P m).IsLB := fun m => LB.isLB_linComb o₁.isLB _ _
    have E₁ := (GlobalTheory.CechPic.cls_eq_iff (hL _) (pull_isLB o₁.isLB _)).2 hP₁
    have E₂ := (GlobalTheory.CechPic.cls_eq_iff (hL₁ _) (pull_isLB o₂.isLB _)).2 hP₂
    have E₀ := (GlobalTheory.CechPic.cls_eq_iff (hL _) (pull_isLB o.isLB _)).2
      (hbil S o.A o.ab o.P o.isLB o.rig₁ o.rig₂ o.ample k)
    rw [cls_lbPow' o.isLB, GlobalTheory.CechPic.cls_pull o₁.isLB] at E₁
    rw [cls_lbPow' o₁.isLB, GlobalTheory.CechPic.cls_pull o₂.isLB] at E₂
    rw [cls_lbPow' o.isLB, GlobalTheory.CechPic.cls_pull o.isLB] at E₀
    have c2₁ : GlobalTheory.CechPic.pull (lift (1 : o₂.A ⟶ o₂.A) (𝟙 _)).left (GlobalTheory.CechPic.cls o₂.P o₂.isLB) = 0 := by
      rw [← GlobalTheory.CechPic.cls_pull o₂.isLB _ (pull_isLB o₂.isLB _)]
      exact (GlobalTheory.CechPic.cls_eq_zero_iff _).2 o₂.rig₁
    have c2₂ : GlobalTheory.CechPic.pull (lift (𝟙 _) (1 : o₂.A ⟶ o₂.A)).left (GlobalTheory.CechPic.cls o₂.P o₂.isLB) = 0 := by
      rw [← GlobalTheory.CechPic.cls_pull o₂.isLB _ (pull_isLB o₂.isLB _)]
      exact (GlobalTheory.CechPic.cls_eq_zero_iff _).2 o₂.rig₂
    refine GlobalTheory.T.pullback_prod_injective_birigidified_galois_isogeny S o.A o.A _ ((𝟙 o.A) ^ k) o.ab o.ab hKm hGal o.P _ o.isLB hQ₂ o.rig₁ o.rig₂ ?_ ?_ ?_
    · refine (GlobalTheory.CechPic.cls_eq_zero_iff (pull_isLB hQ₂ _)).1 ?_
      rw [GlobalTheory.CechPic.cls_pull hQ₂, GlobalTheory.CechPic.cls_pull o₂.isLB, ← GlobalTheory.CechPic.pull_comp, lift_one_id_grpSchemeSquareProductMap,
        GlobalTheory.CechPic.pull_comp, c2₁, map_zero]
    · refine (GlobalTheory.CechPic.cls_eq_zero_iff (pull_isLB hQ₂ _)).1 ?_
      rw [GlobalTheory.CechPic.cls_pull hQ₂, GlobalTheory.CechPic.cls_pull o₂.isLB, ← GlobalTheory.CechPic.pull_comp, lift_id_one_grpSchemeSquareProductMap,
        GlobalTheory.CechPic.pull_comp, c2₂, map_zero]
    · refine (GlobalTheory.CechPic.cls_eq_iff (pull_isLB o.isLB _) (pull_isLB hQ₂ _)).1 ?_
      rw [GlobalTheory.CechPic.cls_pull o.isLB, GlobalTheory.CechPic.cls_pull hQ₂, GlobalTheory.CechPic.cls_pull o₂.isLB,
        ← GlobalTheory.CechPic.pull_comp, ← grpSchemeSquareProductMap_comp, hφ, grpSchemeSquareProductMap_comp, GlobalTheory.CechPic.pull_comp, ← E₂, map_nsmul, ← E₁,
        smul_smul, hcc, E₀]
  refine ⟨⟨φ.left, sq2 φ, isGrpPullback_of_iso e, ⟨grpSchemeSquareProductMap_fst φ, grpSchemeSquareProductMap_snd φ⟩, ?_, hpol, ?_⟩⟩
  · intro c0
    show (o.act.act c0).left ≫ φ.left = φ.left ≫ (o₂.act.act c0).left
    rw [← Over.comp_left, ← Over.comp_left]
    congr 1
    haveI := o.act.hom c0
    have hKcomm : ((𝟙 o.A) ^ k) ≫ o.act.act c0 = o.act.act c0 ≫ ((𝟙 o.A) ^ k) := by
      rw [pow_comp, comp_pow, Category.id_comp, Category.comp_id]
    rw [← cancel_epi ((𝟙 o.A) ^ k), ← Category.assoc, hKcomm, Category.assoc, hφ, hχa, ← hφ,
      Category.assoc]
  · intro y
    show (o.eta (((N * k * k) / N) • y)).left ≫ φ.left = 𝟙 S ≫ (o₂.eta y).left
    have hd : N * k * k / N = k * k := by rw [_root_.mul_assoc, Nat.mul_div_cancel_left _ hN]
    rw [hd, Category.id_comp, ← Over.comp_left]
    congr 1
    rw [he₂, he₁, hg'g, Category.assoc, ← hφ, ← Category.assoc, comp_pow, Category.comp_id, ← eta_nsmul, smul_smul]
end GlobalTheory.UPel.HT.Hecke.Comp
