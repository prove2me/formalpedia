-- Prove2me | solution 1 for GlobalTheory.Poinc.Tors.ValPair.liesOver_of_qkToAkU
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:53:08.764083+00:00
-- url     : https://prove2.me/submissions/08da8004-cfe5-4aa5-95e4-22b9cdb108f1

import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_0c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumIOfFinite
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaTableAlgClosedCompleteSingleValued
import Definitions.hex_d5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueEqAdicSumAtImageOfZeroPair
import Theorems.hex_90.hex_65.Thm_GlobalTheory_LevelCompat_qkToAkU_level
import Theorems.hex_fa.hex_0a.Thm_GlobalTheory_Poinc_Tors_ValPair_exists_coef_ratio
import Theorems.hex_3f.hex_aa.Thm_GlobalTheory_Poinc_Tors_ValPair_exists_degree_constant
import Theorems.hex_de.hex_61.Thm_GlobalTheory_Poinc_Tors_ValPair_exists_sumF
import Theorems.hex_59.hex_aa.Thm_GlobalTheory_Poinc_Tors_ValPair_sumF_smul
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_Poinc_Tors_ValPair_value_at_level
import Theorems.hex_e0.hex_21.Thm_GlobalTheory_Poinc_Tors_sumF_origin
import Theorems.hex_90.hex_6a.Thm_GlobalTheory_TorsionAnyChar_expBijF_any
import Theorems.hex_1e.hex_0b.Thm_GlobalTheory_TorsionAnyChar_prodConv_any
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_d9.hex_78.Thm_GlobalTheory_UT_CoefBasic_coef_basic
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_53.hex_2f.Thm_GlobalTheory_UT_CoefBasic_exists_gen_pt
import Theorems.hex_39.hex_6e.Thm_GlobalTheory_UT_CoefBasic_exists_pt
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_UT_CoefBasic_pt_eq
import Theorems.hex_fc.hex_1b.Thm_GlobalTheory_UT_NonVan_exists_sec_ne_zero
import Theorems.hex_2a.hex_be.Thm_GlobalTheory_UT_TorsionValue_coef_scale
import Theorems.hex_91.hex_1b.Thm_GlobalTheory_UT_TorsionValue_exists_frm_pow
import Theorems.hex_dc.hex_ca.Thm_GlobalTheory_UT_TorsionValue_exists_frm_scale
import Theorems.hex_49.hex_e6.Thm_GlobalTheory_UT_TorsionValue_exists_secA_mul
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
end GlobalTheory.TorusExt
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Tors GlobalTheory.Poinc.Tors.ValPair
open GlobalTheory.UT.CoefBasic
attribute [local instance] TorusExt.gtGroup
theorem solution : ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (I : Ideal R), AdmBase R I → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (U : Unif I D A G) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (w₀ : W0 U.toUnifPre), w₀.IsGen → ∀ (k : ℕ), 1 ≤ k → ∀ (p : QkPt D.toPre F k) (x : TFK (R := R) F ⟶ A.A), p.y = 0 → QkToAkU U.toUnifPre F k p x → ∃ (w : Frm D.toPre F 1 p.g.b) (fr : FrAt x), w.IsGen ∧ fr.IsGen ∧ GlobalTheory.Poinc.Tors.LiesOver U.toUnifPre w₀ p.g w x fr := by
  intro R _ _ _ I hB D A G _ _ hG U F _ _ _ w₀ hw₀ n hn p x hp hx
  have hL := GlobalTheory.firstFiveLaws
  have hbij := (GlobalTheory.TorsionAnyChar.expBijF_any hL R _ hB D A G hG U).1 F
  obtain ⟨⟨ρ, hρ⟩, hnorm, -⟩ := sumF_origin hL R _ hB D A G hG U F
  obtain ⟨u₀, hN⟩ := hnorm ρ hρ
  obtain ⟨z₀⟩ := exists_pt (R := R) (F := F)
  obtain ⟨e, he⟩ : ∃ e : FrAt x, e.IsGen := exists_gen_pt A.isLB z₀ (fun y => pt_eq y z₀) _ _
  obtain ⟨ω, hω⟩ := (coef_basic R D.toPre F 1 p.g).1
  choose Ω hΩ hΩv using TorsionValue.exists_frm_pow ω hω
  have pf : ∀ (k : ℤ) z J, val (powFrame A.A A.L x e k) (𝟙 _) z J = val e (𝟙 _) z J ^ k := fun k z J => map_zpow _ _ _
  obtain ⟨l, hl, H⟩ := exists_degree_constant hB (fun k a c => ∃ (t : SecA A F k) (s : Fam D.toPre F k),
      U.ExpandsF F k w₀ t s ∧ ValAt t x e c ∧ a = coef s p.g (Ω k)) n hn
    (by
      rintro k _ c hk ⟨t, s, hs, -, rfl⟩
      obtain ⟨d, -, hd⟩ := exists_coef_ratio (F := F) U hw₀ hN.1 k
      obtain ⟨s', hs', e'⟩ := hd t s hs
      obtain ⟨r, hr⟩ := exists_sumF hB hG U hN hn p hp hk (Ω k) (hΩ k) t s' hs'
      rw [e' _ _ (hΩ k)]
      exact ⟨_, sumF_smul hB d hr⟩)
    (by
      rintro k k' _ _ c c' hk hk' ⟨t, s, hs, ht, rfl⟩ ⟨t', s', hs', ht', rfl⟩
      obtain ⟨t'', h''⟩ := TorsionValue.exists_secA_mul t t'
      obtain ⟨s'', hs'', -⟩ := (hbij (k + k') (by omega) w₀ hw₀).1 t''
      refine ⟨_, ⟨t'', s'', hs'', fun z J hJ => ?_, rfl⟩, fun α =>
        (GlobalTheory.TorsionAnyChar.prodConv_any hL R _ hB D A G hG U F w₀ hw₀ k k' _ hk hk' rfl t t' t'' s s' s'' hs hs' hs''
          (fun z J hJ => h'' _ _ z J hJ) p.g _ _ _ (hΩ k) (hΩ k') (hΩ _)
          (fun z J hJ => by rw [hΩv _ z J hJ, hΩv _ z J hJ, hΩv _ z J hJ, pow_add]) α)⟩
      have cm : @id ((TFK (R := R) F).left.presheaf.stalk z) (cst (R := R) F z (c * c')) =
          @id ((TFK (R := R) F).left.presheaf.stalk z) (cst (R := R) F z c) *
            @id ((TFK (R := R) F).left.presheaf.stalk z) (cst (R := R) F z c') :=
        (cst_eq (R := R) z _).trans ((map_mul _ _ _).trans
          (congrArg₂ (· * ·) (cst_eq (R := R) z _).symm (cst_eq (R := R) z _).symm))
      rw [h'' _ _ z J hJ, ht z J hJ, ht' z J hJ, pf, pf, pf, cm, Nat.cast_add, zpow_add, Units.val_mul]
      ring)
    (fun k hk => by
      obtain ⟨t, c, hc, ht⟩ := NonVan.exists_sec_ne_zero hL R A F k hk x e he
      obtain ⟨s, hs, -⟩ := (hbij k (by omega) w₀ hw₀).1 t
      exact ⟨_, c, ⟨t, s, hs, ht, rfl⟩, hc⟩)
    (fun m hm => by
      let q : QkPt D.toPre F (n * m) := TorusExt.qkMk D.tau_bimult (m • p.y) p.g (by
        rw [mul_nsmul, TorusExt.qk_nsmul D.tau_bimult p, map_nsmul])
      have hq : QkToAkU U.toUnifPre F (n * m) q x :=
        ((GlobalTheory.LevelCompat.qkToAkU_level hL R _ hB D A G hG U F n m _ hn hm rfl p q x).1 rfl rfl).1 hx
      obtain ⟨κ, hκ, Hκ⟩ := value_at_level hB hG U hN (Nat.mul_pos hn hm) q x hq e he (Ω _) (hΩ _)
      obtain ⟨d, hd0, hd⟩ := exists_coef_ratio (F := F) U hw₀ hN.1 (n * m)
      refine ⟨d * κ, mul_ne_zero hd0 hκ, ?_⟩
      rintro _ c ⟨t, s, hs, ht, rfl⟩
      obtain ⟨s', hs', e'⟩ := hd t s hs
      rw [e' _ _ (hΩ _), _root_.mul_assoc]
      exact sumF_smul hB d (Hκ t s' c hs' ht))
  obtain ⟨w₁, hw₁, hv₁⟩ := TorsionValue.exists_frm_scale ω hω (inv_ne_zero hl)
  refine ⟨w₁, e, hw₁, he, fun k hk w hwv hw t s c hs ht => ?_⟩
  have S := sumF_smul hB (l⁻¹ ^ k) (H k _ c hk ⟨t, s, hs, ht, rfl⟩)
  have sc := TorsionValue.coef_scale (w' := w) (hΩ k) (c := l⁻¹ ^ k) (fun z J hJ => by
    rw [hwv z J hJ, hΩv k z J hJ, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hv₁ z J hJ, mul_pow,
      cst_eq, cst_eq, map_pow]) s
  rw [← _root_.mul_assoc, ← mul_pow, inv_mul_cancel₀ hl, one_pow, _root_.one_mul] at S
  simpa only [← sc] using S
