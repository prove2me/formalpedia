-- Prove2me | solution 1 for GlobalTheory.ChTor.exists_weil_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:12:03.399484+00:00
-- url     : https://prove2.me/submissions/cd22df4f-0700-4212-8181-c698d723c092

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Statements_ChartPoints_ChartPt
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsWeilFunction
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_ChTor_unitOn_bijective
import Theorems.hex_8c.hex_25.Thm_P2M_GlobalTheory_ChTor_unitOn_mul__13d379126316
import Theorems.hex_78.hex_82.Thm_P2M_GlobalTheory_ChTor_unitOn_one__daa1430b05bb
import Theorems.hex_b4.hex_ee.Thm_GlobalTheory_CommPairing_weilIs_symm
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChTor
open GlobalTheory GlobalTheory.ChTor
namespace GlobalTheory.ChTor
theorem _root_.solution : ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (A : Out.PolAV (Sp C)), ∃ e : ℕ → Pts A.A → Pts A.A → Cˣ, ∀ k : ℕ, 1 ≤ k → (∀ z s : Pts A.A, z ^ k = 1 → s ^ k = 1 → ∀ w : Cˣ, Out.WeilIs A.A A.L (k : ℤ) z s (unitOn w) ↔ w = e k z s) ∧ (∀ z z' s : Pts A.A, z ^ k = 1 → z' ^ k = 1 → s ^ k = 1 → e k (z * z') s = e k z s * e k z' s ∧ e k s (z * z') = e k s z * e k s z') ∧ (∀ (l : ℕ) (z s : Pts A.A), 1 ≤ l → z ^ k = 1 → s ^ (k * l) = 1 → e (k * l) z s = e k z (s ^ l)) ∧ ∀ κ : Pts A.A → Cˣ, (∀ z z', z ^ k = 1 → z' ^ k = 1 → κ (z * z') = κ z * κ z') → ∃! s : Pts A.A, s ^ k = 1 ∧ ∀ z, z ^ k = 1 → e k z s = κ z := by
  intro C _ _ _ A
  classical
  have hW : Out.WeilSt := GlobalTheory.lawsFieldsSeparately.2.2.2.2.2.2.2.2.2.1
  have hP : Out.CharPairSt := GlobalTheory.lawsFieldsSeparately.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb := unitOn_bijective C
  have hex : ∀ (k : ℕ) (z s : Pts A.A), ∃ c : Cˣ, z ^ k = 1 → s ^ k = 1 →
      ∀ w : Cˣ, Out.WeilIs A.A A.L (k : ℤ) z s (unitOn w) ↔ w = c := by
    intro k z s
    by_cases h : z ^ k = 1 ∧ s ^ k = 1
    · obtain ⟨c, hc, hu⟩ := (hW _ A k _).1 z s h.1 h.2
      obtain ⟨c', rfl⟩ := hb.2 c
      exact ⟨c', fun _ _ w => ⟨fun hw => hb.1 (hu _ hw), fun hw => hw ▸ hc⟩⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hex
  have hself : ∀ (k : ℕ) (z s : Pts A.A), z ^ k = 1 → s ^ k = 1 →
      Out.WeilIs A.A A.L (k : ℤ) z s (unitOn (e k z s)) := fun k z s hz hs => (he k z s hz hs _).2 rfl
  have hmk : ∀ (k : ℕ) (z z' : Pts A.A), z ^ k = 1 → z' ^ k = 1 → (z * z') ^ k = 1 := fun k z z' hz hz' => by
    rw [mul_pow, hz, hz', _root_.one_mul]
  have hl : ∀ (k : ℕ) (z z' s : Pts A.A), z ^ k = 1 → z' ^ k = 1 → s ^ k = 1 →
      e k (z * z') s = e k z s * e k z' s := by
    intro k z z' s hz hz' hs
    refine ((he k _ s (hmk k z z' hz hz') hs _).1 ?_).symm
    rw [unitOn_mul']
    exact (hW _ A k _).2.1 _ _ _ _ _ (hself k z s hz hs) (hself k z' s hz' hs)
  have halt : ∀ (k : ℕ) (z : Pts A.A), z ^ k = 1 → e k z z = 1 := by
    intro k z hz
    refine ((he k z z hz hz _).1 ?_).symm
    rw [unitOn_one']
    exact (hW _ A k _).2.2.1 z hz
  have hskew : ∀ (k : ℕ) (z s : Pts A.A), z ^ k = 1 → s ^ k = 1 → e k z s = (e k s z)⁻¹ := by
    intro k z s hz hs
    refine ((he k z s hz hs _).1 ?_).symm
    have h := GlobalTheory.CommPairing.weilIs_symm A.isLB (hself k s z hs hz)
    rwa [show (unitOn (e k s z))⁻¹ = unitOn (e k s z)⁻¹ from (map_inv _ _).symm] at h
  have hr : ∀ (k : ℕ) (z z' s : Pts A.A), z ^ k = 1 → z' ^ k = 1 → s ^ k = 1 →
      e k s (z * z') = e k s z * e k s z' := by
    intro k z z' s hz hz' hs
    rw [hskew k s _ hs (hmk k z z' hz hz'), hl k z z' s hz hz' hs, hskew k s z hs hz, hskew k s z' hs hz',
      mul_inv]
  refine ⟨e, fun k hk => ⟨he k, fun z z' s hz hz' hs => ⟨hl k z z' s hz hz' hs, hr k z z' s hz hz' hs⟩, ?_, ?_⟩⟩
  · intro l z s hl1 hz hs
    have hz' : z ^ (k * l) = 1 := by rw [pow_mul, hz, one_pow]
    have hs' : (s ^ l) ^ k = 1 := by rw [← pow_mul, mul_comm, hs]
    have hu : IsUnit ((k * l : ℕ) : Γ((Over.mk (𝟙 (Sp C)) : Over (Sp C)).left, ⊤)) := by
      have h0 : IsUnit ((k * l : ℕ) : C) := by
        refine IsUnit.mk0 _ ?_
        exact_mod_cast (Nat.mul_pos hk hl1).ne'
      have := h0.map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom
      rwa [map_natCast] at this
    have h1 := ((hW _ A k _).2.2.2 l s z _ hu hs hz).2 (hself k _ z hs' hz)
    have h2 := (he (k * l) s z hs hz' _).1 (by exact_mod_cast h1)
    rw [hskew _ z s hz' hs, hskew _ z _ hz hs', h2]
  · intro κ hκ
    have hkC : (k : C) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    obtain ⟨b, ⟨hb1, hb2⟩, hbu⟩ := hP C A k hkC (fun x => unitOn (κ x.1)) (fun x y => by
      change unitOn (κ (x.1 * y.1)) = _
      rw [hκ _ _ x.2 y.2, unitOn_mul'])
    refine ⟨b, ⟨hb1, fun z hz => ((he k z b hz hb1 _).1 (hb2 ⟨z, hz⟩)).symm⟩, fun s hs => hbu s ⟨hs.1, fun x => ?_⟩⟩
    exact (he k x.1 s x.2 hs.1 _).2 (hs.2 x.1 x.2).symm
end GlobalTheory.ChTor
