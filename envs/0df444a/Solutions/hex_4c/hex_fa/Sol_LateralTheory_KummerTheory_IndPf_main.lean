-- Prove2me | solution 1 for LateralTheory.KummerTheory.IndPf.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:53.609176+00:00
-- url     : https://prove2.me/submissions/43c1b3de-fb1d-4877-a80e-5e58b74fc3be

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_55.hex_f3.Def_Development_EtaleCohomology_KummerTheory_ISupFinSuccEq
import Theorems.hex_55.hex_5a.Thm_LateralTheory_KummerTheory_IndPf_isMV_opens
import Theorems.hex_17.hex_c3.Thm_LateralTheory_KummerTheory_IndPf_inf_affine
import Theorems.hex_31.hex_01.Thm_LateralTheory_KummerTheory_IndPf_iSup_fin_succ_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.IndPf
open LateralTheory.KummerTheory.ContCut
namespace LateralTheory.KummerTheory.IndPf
theorem _root_.solution (R : CommRingCat.{0}) (P : ∀ X : Scheme.{0}, (X ⟶ Spec R) → Prop)
    (hA : ∀ (X : Scheme.{0}) [IsAffine X] (p : X ⟶ Spec R), P X p)
    (hM : ∀ {W U V X : Scheme.{0}} (a : W ⟶ U) (b : W ⟶ V) (f : U ⟶ X) (g : V ⟶ X) (p : X ⟶ Spec R), IsMV a b f g →
      P U (f ≫ p) → P V (g ≫ p) → P W (a ≫ f ≫ p) → P X p) :
    ∀ (n : ℕ) (Y : Scheme.{0}) (q : Y ⟶ Spec R) [IsSeparated q] (V : Fin n → Y.Opens),
      (∀ i, IsAffineOpen (V i)) → (⨆ i, V i) = ⊤ → P Y q := by
  intro n
  induction n with
  | zero =>
    intro Y q _ V _ hV
    have : IsEmpty Y := by
      refine ⟨fun x => ?_⟩
      have hx : x ∈ (⊤ : Y.Opens) := trivial
      rw [← hV] at hx
      obtain ⟨i, _⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact i.elim0
    have : IsAffine Y := inferInstance
    exact hA Y q
  | succ n ih =>
    intro Y q _ V hA' hV
    set U : Y.Opens := ⨆ i : Fin n, V i.castSucc with hUdef
    set V' : Y.Opens := V (Fin.last n)
    have hUV : U ⊔ V' = ⊤ := by rw [← hV, iSup_fin_succ_eq]
    refine hM _ _ U.ι V'.ι q (isMV_opens U V' hUV) ?_ ?_ ?_
    ·
      refine ih U (U.ι ≫ q) (fun i => U.ι ⁻¹ᵁ V i.castSucc) (fun i => ?_) ?_
      · exact (hA' _).preimage_of_isOpenImmersion U.ι
          (by rw [Scheme.Opens.opensRange_ι]; exact le_iSup (fun j : Fin n => V j.castSucc) i)
      · rw [← Scheme.Hom.preimage_iSup, Scheme.Opens.ι_preimage_self]
    · have : IsAffine V' := hA' (Fin.last n)
      exact hA _ _
    ·
      rw [← Category.assoc, Scheme.homOfLE_ι]
      refine ih _ ((U ⊓ V').ι ≫ q) (fun i => (U ⊓ V').ι ⁻¹ᵁ (V i.castSucc ⊓ V')) (fun i => ?_) ?_
      · exact (inf_affine q (hA' _) (hA' _)).preimage_of_isOpenImmersion _
          (by rw [Scheme.Opens.opensRange_ι]
              exact inf_le_inf_right _ (le_iSup (fun j : Fin n => V j.castSucc) i))
      · rw [← Scheme.Hom.preimage_iSup, ← iSup_inf_eq, Scheme.Opens.ι_preimage_self]
end LateralTheory.KummerTheory.IndPf
