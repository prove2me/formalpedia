-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.exists_iso_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:05:33.873133+00:00
-- url     : https://prove2.me/submissions/0b5c61b3-55a2-41a3-84b9-315cf9fddc16

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_6f.hex_31.Thm_GlobalTheory_RigidGeneric_exists_equiv
import Theorems.hex_ec.hex_94.Thm_GlobalTheory_RigidGeneric_fn_injective
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_RigidGeneric_exists_comb
import Theorems.hex_f8.hex_2a.Thm_GlobalTheory_RigidGeneric_pulls_of
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_RigidGeneric_exists_pulls
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_59.hex_5a.Thm_GlobalTheory_RigidGeneric_Pulls_zero_iff
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_2d.hex_fd.Thm_GlobalTheory_RigidGeneric_exists_scale
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a9.hex_dd.Thm_GlobalTheory_SectionRingIso_exists_mul
import Theorems.hex_7a.hex_6f.Thm_GlobalTheory_exists_iso_of_polAV_sectionRing
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.RigidGeneric
theorem _root_.solution (hL : Laws) {R : Type} [CommRing R] [IsDomain R] {X X' : Scheme.{0}} (p : X ⟶ Sp R)
    (p' : X' ⟶ Sp R) {L : LB X} {L' : LB X'} (l : L.IsLB) (l' : L'.IsLB) (A A' : PolAV (Sp (FractionRing R)))
    {ψ : A.A.left ⟶ X} {ψ' : A'.A.left ⟶ X'} (hψ : ψ ≫ p = A.A.hom ≫ spMap (algebraMap R _))
    (hψ' : ψ' ≫ p' = A'.A.hom ≫ spMap (algebraMap R _)) (inj : ∀ W, Function.Injective (ψ.app W).hom)
    (inj' : ∀ W, Function.Injective (ψ'.app W).hom) {v : LB.Iso A.L (L.pull ψ)} {v' : LB.Iso A'.L (L'.pull ψ')}
    (hv : PGen v) (hv' : PGen v')
    (lf : ∀ k, 1 ≤ k → ∀ a : H0 A.L k, ∃ c : R, c ≠ 0 ∧ ∃ (σ : H0 L k) (b : H0 A.L k), Pulls v σ b ∧
      fn b = consts A.L A.A.hom (algebraMap R _ c) * fn a)
    (lf' : ∀ k, 1 ≤ k → ∀ a : H0 A'.L k, ∃ c : R, c ≠ 0 ∧ ∃ (σ : H0 L' k) (b : H0 A'.L k), Pulls v' σ b ∧
      fn b = consts A'.L A'.A.hom (algebraMap R _ c) * fn a)
    (Ag : ∀ k, H0 L' k → H0 L k → Prop)
    (hc : ∀ k (c : R) s' s t' t d' d, Ag k s' s → Ag k t' t → fn d' = fn s' + consts L' p' c * fn t' →
      fn d = fn s + consts L p c * fn t → Ag k d' d)
    (hm : ∀ n m s' s t' t d' d, Ag n s' s → Ag m t' t → fn d' = fn s' * fn t' → fn d = fn s * fn t → Ag (n + m) d' d)
    (hz : ∀ k s' s, Ag k s' s → (fn s' = 0 ↔ fn s = 0))
    (he : ∀ k, 1 ≤ k → ∀ s : H0 L k, ∃ c : R, c ≠ 0 ∧ ∃ t' t, Ag k t' t ∧ fn t = consts L p c * fn s)
    (he' : ∀ k, 1 ≤ k → ∀ s' : H0 L' k, ∃ c : R, c ≠ 0 ∧ ∃ t' t, Ag k t' t ∧ fn t' = consts L' p' c * fn s') :
    ∃ (Φ : A'.A ≅ A.A) (w : LB.Iso A'.L (A.L.pull Φ.hom.left)), PGen w ∧ ∀ k, 1 ≤ k → ∀ σ' σ a' a, Ag k σ' σ →
      Pulls v' σ' a' → Pulls v σ a → Pulls w a a' := by
  let T : ∀ k : ℕ, H0 A'.L k → H0 A.L k → Prop := fun k a' a => ∃ σ' σ, Ag k σ' σ ∧ Pulls v' σ' a' ∧ Pulls v σ a
  have H := fun k (hk : 1 ≤ k) => exists_equiv (R := R) (consts A.L A.A.hom) (consts A'.L A'.A.hom)
    (fn : H0 A.L k → _) (fn : H0 A'.L k → _) fn_injective
    fn_injective (exists_comb _) (exists_comb _) (T k)
    (by
      rintro c a' a b' b ⟨s', s, h₁, h₂, h₃⟩ ⟨t', t, k₁, k₂, k₃⟩
      obtain ⟨u, e⟩ := exists_comb p s t c
      obtain ⟨u', e'⟩ := exists_comb p' s' t' c
      obtain ⟨d, f⟩ := exists_comb A.A.hom a b (algebraMap R _ c)
      obtain ⟨d', f'⟩ := exists_comb A'.A.hom a' b' (algebraMap R _ c)
      exact ⟨d', d, ⟨u', u, hc k c _ _ _ _ _ _ h₁ k₁ e' e, h₂.comb hψ' k₂ e' f', h₃.comb hψ k₃ e f⟩, f', f⟩)
    (by
      rintro a' a ⟨s', s, h₁, h₂, h₃⟩
      exact (h₂.zero_iff l' A'.isLB inj').trans ((hz k _ _ h₁).trans (h₃.zero_iff l A.isLB inj).symm))
    (fun a => by
      obtain ⟨c, hc, s, b, h₁, e₁⟩ := lf k hk a
      obtain ⟨d, hd, t', t, h₂, e₂⟩ := he k hk s
      obtain ⟨b', h₃⟩ := exists_pulls l' A'.isLB hv' t'
      obtain ⟨b₁, e₃⟩ := exists_scale A.A.hom b (algebraMap R _ d)
      exact ⟨d * c, mul_ne_zero hd hc, b', b₁, ⟨t', t, h₂, h₃, h₁.scale hψ e₂ e₃⟩, by
        rw [e₃, e₁, map_mul, map_mul, _root_.mul_assoc]⟩)
    (fun a => by
      obtain ⟨c, hc, s, b, h₁, e₁⟩ := lf' k hk a
      obtain ⟨d, hd, t', t, h₂, e₂⟩ := he' k hk s
      obtain ⟨b', h₃⟩ := exists_pulls l A.isLB hv t
      obtain ⟨b₁, e₃⟩ := exists_scale A'.A.hom b (algebraMap R _ d)
      exact ⟨d * c, mul_ne_zero hd hc, b₁, b', ⟨t', t, h₂, h₁.scale hψ' e₂ e₃, h₃⟩, by
        rw [e₃, e₁, map_mul, map_mul, _root_.mul_assoc]⟩)
  choose θ h₁ h₂ using H
  obtain ⟨Φ, w, hw, h⟩ := exists_iso_of_polAV_sectionRing hL _ A A' θ
    (fun n hn c a b d e => congrFun (h₂ n hn c a b d (funext e))) (fun n m hn hm' a' b' d' e => by
      obtain ⟨c₁, n₁, x', x, ⟨s', s, i₁, i₂, i₃⟩, e₁', e₁⟩ := (h₁ n hn a' _).1 rfl
      obtain ⟨c₂, n₂, y', y, ⟨t', t, k₁, k₂, k₃⟩, e₂', e₂⟩ := (h₁ m hm' b' _).1 rfl
      obtain ⟨u, f₁⟩ := exists_mul s t
      obtain ⟨u', f₂⟩ := exists_mul s' t'
      obtain ⟨q, f₃⟩ := exists_mul x y
      obtain ⟨q', f₄⟩ := exists_mul x' y'
      obtain ⟨d, f₅⟩ := exists_mul (θ n hn a') (θ m hm' b')
      have e' : fn d' = fn a' * fn b' := funext e
      have g₃ : fn q = fn x * fn y := funext f₃
      have g₄ : fn q' = fn x' * fn y' := funext f₄
      have g₅ : fn d = fn (θ n hn a') * fn (θ m hm' b') := funext f₅
      rw [(h₁ (n + m) _ d' d).2 ⟨c₁ * c₂, mul_ne_zero n₁ n₂, q', q, ⟨u', u,
        hm _ _ _ _ _ _ _ _ i₁ k₁ (funext f₂) (funext f₁), i₂.mul k₂ (funext f₂) g₄, i₃.mul k₃ (funext f₁) g₃⟩,
        by rw [g₄, e', e₁', e₂', map_mul, map_mul, _root_.mul_mul_mul_comm],
        by rw [g₃, g₅, e₁, e₂, map_mul, map_mul, _root_.mul_mul_mul_comm]⟩]
      exact f₅)
  refine ⟨Φ, w, (isGen_iff w).1 hw, fun k hk σ' σ a' a i₁ i₂ i₃ => ?_⟩
  obtain rfl := (h₁ k hk a' a).2 ⟨1, one_ne_zero, a', a, ⟨σ', σ, i₁, i₂, i₃⟩, by
    rw [map_one, map_one, _root_.one_mul], by rw [map_one, map_one, _root_.one_mul]⟩
  exact pulls_of (h k hk a')
end GlobalTheory.RigidGeneric
