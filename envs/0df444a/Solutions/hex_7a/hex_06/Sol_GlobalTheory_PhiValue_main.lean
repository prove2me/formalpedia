-- Prove2me | solution 1 for GlobalTheory.PhiValue.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:16:45.251346+00:00
-- url     : https://prove2.me/submissions/c185479b-e4c9-46b3-a634-e7a03b64201d

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Theorems.hex_c0.hex_d1.Thm_GlobalTheory_PhiValue_shift_explicit
import Theorems.hex_20.hex_bd.Thm_GlobalTheory_PhiValue_shift_zero
import Theorems.hex_f2.hex_8c.Thm_GlobalTheory_PhiValue_exists_ratio_unit
import Theorems.hex_d3.hex_12.Thm_GlobalTheory_PhiValue_valueAtZero_of_sectionValue
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_af.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_famB
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_02.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_wt_coe_of_ne
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PhiValue
open ReciprocityTheory.ChartRestriction.G.DVR.TWM ReciprocityTheory.ChartRestriction.G.DVR.TWO ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation ReciprocityTheory.ChartRestriction.G.DVR.QForm ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation
namespace GlobalTheory.PhiValue
theorem _root_.solution : Laws → TwistBCSpanStatement → TWM.VRatioGtStatement → UUStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V) (hϖ : Irreducible ϖ) (D : DegData V (maximalIdeal V)) (Q : D.toPre.X → ℤ), QForm.IsQ D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)) (hv : ValOver ϖ F v) (k : ℕ), 1 ≤ k → ∀ (p : QkPt D.toPre F k) (w : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))), w.IsGen → ∀ ζ : F, ζ ≠ 0 → FinOrd D F k p w ζ → ∀ s t h : Fam D.toPre F k, PhiRel D.toPre F k p w s t → Fam.IsSmul D.toPre F ζ t h → ∀ (α : D.toPre.X) (m : TWM.TO hϖ hv ⟶ D.toPre.P.A), TWM.ιS hϖ hv ≫ m = p.g.b → ∀ r : ℚ, (∃ G₀ : LB.Gen (LB.LinComb D.toPre.P.L (fun i => (m).left ≫ DegPre.famφB D.toPre (α) i) (DegPre.famε (k))), G₀.IsGen ∧ ∃ x : F, v x = ((r : ℚ) : WithTop ℚ) ∧ ∀ (z : (TF (R := V) F).left) (J), Good D.toPre.P.L z J → sval (s.s α) (lift (𝟙 (TF (R := V) F)) (TWM.ιS hϖ hv ≫ m)).left z J = gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom x) * (val G₀ (TWM.ιS hϖ hv).left z J).val) → ∃ x : F, Val0 D F k (α + p.y) (h.s (α + p.y)) x ∧ v x = ((r + ((Q (α + p.y) : ℚ) - Q α) / k : ℚ) : WithTop ℚ) := by
  intro hLaws hTW hVR hUU V _ _ _ ϖ hϖ D Q hQ F _ _ _ v hv k hk p w hw ζ hζ hfin s t' s' hst hts α m hm r
    ⟨G₁, hG₁, x, hx, hsx⟩
  have hG := hLaws.globalFns
  have hL := D.toPre.P.isLB
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  obtain ⟨W₀, hW₀⟩ := exists_gen_of_local D.toPre.P.L hL (lineφO hϖ hv m) (DegPre.lineε k)
  obtain ⟨G₀, hG₀⟩ := exists_gen_of_local D.toPre.P.L hL (gtφO hϖ hv m α) DegPre.gtε
  have hl : ∀ i, DegPre.lineφ D.toPre F p.g.b i = (ιS hϖ hv).left ≫ lineφO hϖ hv m i := by
    intro i; fin_cases i
    · show (DegPre.zeroF D.toPre F).left = (ιS hϖ hv).left ≫ (1 : TO hϖ hv ⟶ D.toPre.P.A).left
      rw [← Over.comp_left, MonObj.comp_one]; rfl
    · show p.g.b.left = (ιS hϖ hv).left ≫ m.left
      rw [← Over.comp_left, hm]
  have hg : ∀ i, DegPre.gtφ D.toPre F p.g.b α i = (ιS hϖ hv).left ≫ gtφO hϖ hv m α i := by
    intro i; fin_cases i
    · show (padd D.toPre.P.A (DegPre.cF D.toPre F α) p.g.b).left = (ιS hϖ hv).left ≫ (cP D.toPre _ α * m).left
      rw [← Over.comp_left, MonObj.comp_mul, comp_cP, hm]; rfl
    · show (DegPre.cF D.toPre F α).left = (ιS hϖ hv).left ≫ (cP D.toPre _ α).left
      rw [← Over.comp_left, comp_cP]; rfl
    · show p.g.b.left = (ιS hϖ hv).left ≫ m.left
      rw [← Over.comp_left, hm]
    · show (DegPre.zeroF D.toPre F).left = (ιS hϖ hv).left ≫ (1 : TO hϖ hv ⟶ D.toPre.P.A).left
      rw [← Over.comp_left, MonObj.comp_one]; rfl
  obtain ⟨lam, hlam0, hlam⟩ := exists_ratio hL w hw (LB.pullGen D.toPre.P.L _ _ W₀ (ιS hϖ hv).left)
    (DVR.pullGen_isGen _ _ _ _ hW₀ _) (fun U _ h => Finset.prod_congr rfl fun i _ => by rw [hl])
  obtain ⟨t, ht0, ht⟩ := exists_ratio hL (p.g.s α) (p.g.isGen α)
    (LB.pullGen D.toPre.P.L _ _ G₀ (ιS hϖ hv).left) (DVR.pullGen_isGen _ _ _ _ hG₀ _)
    (fun U _ h => Finset.prod_congr rfl fun i _ => by rw [hg])
  have ht' : ∀ (Z : Scheme.{0}) (r : Z ⟶ (TF (R := V) F).left) (z : Z) (J), Good D.toPre.P.L z J →
      (val (p.g.s α) r z J).val = gs r z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom t) *
        (val G₀ (r ≫ (ιS hϖ hv).left) z J).val := fun Z r z J hJ => by
    rw [ht Z r z J hJ, val_pull hJ]
  have hlam' : ∀ (Z : Scheme.{0}) (r : Z ⟶ (TF (R := V) F).left) (z : Z) (J), Good D.toPre.P.L z J →
      (val w r z J).val = gs r z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom lam) *
        (val W₀ (r ≫ (ιS hϖ hv).left) z J).val := fun Z r z J hJ => by
    rw [hlam Z r z J hJ, val_pull hJ]
  obtain ⟨q, hq, hkq⟩ := hVR V ϖ hϖ D Q hQ F v hv k hk p m hm α G₀ hG₀ t ht'
  obtain ⟨qz, hqz⟩ := wt_coe_of_ne (v := v) hζ
  obtain ⟨ql, hql⟩ := wt_coe_of_ne (v := v) hlam0
  have hc0 : qz + ql - (Q p.y : ℚ) / k = 0 :=
    shift_zero hLaws hUU V ϖ hϖ D Q hQ F v hv k hk p w hw ζ hfin _
      (shift_explicit hG hTW hVR V ϖ hϖ D Q hQ F v hv k hk p w hw ζ hζ m hm W₀ hW₀ lam hlam0 hlam' qz ql hqz hql)
  obtain ⟨c, hc, hcv⟩ := exists_ratio_unit hϖ hv hL
    (LB.mulGen D.toPre.P.L _ _ _ _ G₁ (LB.mulGen D.toPre.P.L _ _ _ _ G₀ W₀))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hG₁ (DVR.mulGen_isGen _ _ _ _ _ _ _ hG₀ hW₀))
    (GeneratorPullback.powGen D.toPre.P.L _ _ (LB.pullGen D.toPre.P.L (fun _ : PUnit => eSec D.toPre.P.A) (fun _ => 1) D.toPre.rig
      (toUnit (TO hϖ hv)).left) k)
    (DVR.powGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ D.toPre.rig_gen _) k)
    (fun U _ h => by
      have p₁ := prod_famB D.toPre m α k h
      have p₂ : cQ D.toPre (TO hϖ hv) α = cP D.toPre (TO hϖ hv) α := rfl
      rw [p₂, mul_comm m] at p₁
      have p₃ : ∏ i, h (gtφO hϖ hv m α i) ^ DegPre.gtε i =
          h (cP D.toPre _ α * m).left ^ (-1 : ℤ) * h (cP D.toPre _ α).left ^ (1 : ℤ) * h m.left ^ (1 : ℤ) *
            h (1 : TO hϖ hv ⟶ D.toPre.P.A).left ^ (-1 : ℤ) := Fin.prod_univ_four _
      have p₄ : ∏ i, h (lineφO hϖ hv m i) ^ DegPre.lineε k i =
          h (1 : TO hϖ hv ⟶ D.toPre.P.A).left ^ (k : ℤ) * h m.left ^ (-(k : ℤ)) := Fin.prod_univ_two _
      refine Eq.trans (prod_sum₂ (K := Fin 4) (K' := Fin 4 ⊕ Fin 2) (U := U) _ p₁
        (prod_sum₂ (K := Fin 4) (K' := Fin 2) (U := U) _ p₃ p₄)) ?_
      rw [Fintype.prod_unique]
      show _ = h (1 : TO hϖ hv ⟶ D.toPre.P.A).left ^ ((k : ℤ) * 1)
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
      module)
  refine ⟨ζ * x * t * lam * c, valueAtZero_of_sectionValue D F k _ _ _ fun z J hJ => ?_, ?_⟩
  · have C : IsCub (th D.toPre (T := TF (R := V) F) z J) := isCub_cubV D.toPre.cub hJ
    have z₁ : DegPre.zF D.toPre F ≫ fst _ _ = 𝟙 _ := lift_fst _ _
    have z₂ : DegPre.zF D.toPre F ≫ DegPre.prB D.toPre F = 1 := lift_snd _ _
    have z₃ : DegPre.zF D.toPre F ≫ DegPre.trPt D.toPre F p.g.b = lift (𝟙 (TF (R := V) F)) (ιS hϖ hv ≫ m) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tr_fst, z₁, lift_fst]
      · rw [lift_snd, Category.assoc, hm]
        refine (congrArg (DegPre.zF D.toPre F ≫ ·) (tr_pr D.toPre F p.g.b)).trans ?_
        rw [MonObj.comp_mul, z₂, _root_.one_mul, ← Category.assoc, z₁, Category.id_comp]
    have e₁ := (phiRel_iff hG p w hw s t').1 hst α _ rfl _ (DegPre.zF D.toPre F) z J hJ
    rw [uVal, z₂, z₁, C.N_one, C.face₂, inv_one, _root_.one_mul, _root_.one_mul, z₃, hsx z J hJ, val_mul hJ,
      Units.val_mul, ht' _ _ z J hJ, hlam' _ _ z J hJ, Over.id_left, Category.id_comp] at e₁
    have e₂ := sval_smul ζ t' (α + p.y) (DegPre.zF D.toPre F).left z hJ
    rw [← (ReciprocityTheory.ChartRestriction.G.DVR.isSmul_iff ζ t' s').1 hts, ← Over.comp_left, z₁, Over.id_left, e₁] at e₂
    have e₃ := hcv z J hJ
    have e₄ : val (GeneratorPullback.powGen D.toPre.P.L _ _ (LB.pullGen D.toPre.P.L (fun _ : PUnit => eSec D.toPre.P.A)
        (fun _ => 1) D.toPre.rig (toUnit (TO hϖ hv)).left) k) (ιS hϖ hv).left z J =
        val (Z := (TF (R := V) F).left) D.toPre.rigK (jFK (R := V) F) z J ^ k := by
      refine (map_pow _ _ _).trans (congrArg (· ^ k) ?_)
      refine (val_pull hJ _ _ _).trans (Eq.trans ?_ (val_pull hJ _ _ _).symm)
      have e : (ιS hϖ hv).left ≫ (toUnit (TO hϖ hv)).left = jFK (R := V) F ≫ (toUnit (TK V)).left := by
        rw [← Over.comp_left, toUnit_unique (ιS hϖ hv ≫ toUnit _) (toUnit _)]
        simp
      rw [e]
    rw [e₄, val_mul hJ, val_mul hJ, Units.val_mul, Units.val_mul] at e₃
    rw [e₂]
    simp only [map_mul, gs_mul _ z ⊤ trivial]
    rw [_root_.mul_assoc _ (gs _ z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c)), ← e₃]
    ring
  · rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hc, hx, hq, hqz, hql,
      add_zero, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add]
    congr 1
    have hq' : q = ((Q (p.y + α) : ℚ) - Q p.y - Q α) / k := by
      rw [eq_div_iff hk0]
      simp only [bOf] at hkq
      push_cast at hkq
      linarith
    have : qz = (Q p.y : ℚ) / k - ql := by linarith
    rw [this, hq', add_comm α p.y]
    ring
end GlobalTheory.PhiValue
