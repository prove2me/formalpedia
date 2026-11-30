-- Prove2me | solution 1 for GlobalTheory.Relabel.twJ_mulEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:25:27.223407+00:00
-- url     : https://prove2.me/submissions/0de1fa4e-8294-4f9c-a8b0-5594fd2db1a1

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_c3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistIsoTorsionRepresentativeMulEquiv
import Theorems.hex_63.hex_ed.Thm_GlobalTheory_Relabel_TwIso_rel_iff_isoG
import Theorems.hex_41.hex_90.Thm_GlobalTheory_Relabel_TwIso_twJ_elim
import Theorems.hex_5c.hex_f8.Thm_GlobalTheory_Relabel_TwIso_tauHom_bijective
import Theorems.hex_03.hex_37.Thm_GlobalTheory_Relabel_TwIso_tauHom_qTriv
import Theorems.hex_6a.hex_c4.Thm_GlobalTheory_Relabel_TwIso_wp_twQ
import Theorems.hex_f5.hex_b3.Thm_GlobalTheory_Ex_NumD_Hom_rel_img
import Theorems.hex_f2.hex_2f.Thm_GlobalTheory_Ex_NumD_Hom_wp_eq
import Theorems.hex_57.hex_bb.Thm_GlobalTheory_Ex_NumD_qEq_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
noncomputable section
open GlobalTheory.Relabel.TwIso
namespace GlobalTheory.Relabel
theorem _root_.solution : ∀ (O : Type) [CommRing O] (N N' : NumD O) (k : ℕ) (β : N.Form k) (u : Oˣ) (J : NumD.Iso (N.twist β u) N'), (∀ (r : Oˣ) (j : ℕ), r ^ j = u → ∃ τ : N.QT j ≃* N'.QT j, (∀ q q', τ q = q' ↔ TwJ β u r J q q') ∧ (∀ q₁ q₂, N.QEq q₁ q₂ ↔ N'.QEq (τ q₁) (τ q₂)) ∧ ∀ q₁ q₂, N'.wp (τ q₁) (τ q₂) = N.wp q₁ q₂) ∧ ∀ (r₁ r₂ : Oˣ) (n n' m : ℕ) (q₁ : N.QT n) (q₂ : N.QT n') (q₁' : N'.QT n) (q₂' : N'.QT n'), r₂ ^ m = r₁ → q₁.1.1 = q₂.1.1 → q₁.1.2 = q₂.1.2 ^ m → TwJ β u r₁ J q₁ q₁' → TwJ β u r₂ J q₂ q₂' → q₁'.1.1 = q₂'.1.1 ∧ q₁'.1.2 = q₂'.1.2 ^ m := by
  intro O _ N N' k β u J
  refine ⟨fun r j h => ?_, fun r₁ r₂ n n' m q₁ q₂ q₁' q₂' hr e1 e2 t1 t2 => ?_⟩
  · refine ⟨MulEquiv.ofBijective (tauHom J h) (tauHom_bijective J h), fun q q' => ?_,
      fun q₁ q₂ => ?_, fun q₁ q₂ => ?_⟩
    · show tauHom J h q = q' ↔ _
      constructor
      · rintro rfl
        exact ⟨twQ (β := β) h q, ⟨rfl, rfl, fun _ => rfl⟩, rfl, (rel_iff_isoG J _ _).2 rfl⟩
      · intro ht
        obtain ⟨e, he⟩ := twJ_elim J ht
        refine Subtype.ext (Prod.ext ?_ he.symm)
        exact (congrArg Multiplicative.ofAdd e).symm
    · rw [NumD.qEq_iff, NumD.qEq_iff]
      show (∃ z, q₂ = q₁ * N.qTriv j z) ↔ ∃ z, tauHom J h q₂ = tauHom J h q₁ * N'.qTriv j z
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨J.e z, (map_mul _ _ _).trans (congrArg _ (tauHom_qTriv J h z))⟩
      · rintro ⟨z, hz⟩
        refine ⟨J.e.symm z, (tauHom_bijective J h).1 ?_⟩
        exact hz.trans ((congrArg (tauHom J h q₁ * ·) ((tauHom_qTriv J h (J.e.symm z)).trans
          (congrArg (N'.qTriv j) (J.e.apply_symm_apply z))).symm).trans (map_mul (tauHom J h) q₁ _).symm)
    · have hrel : ∀ q : N.QT j, (NumD.Hom.ofIso J).Rel (twQ (β := β) h q).1.2 (tauHom J h q).1.2 :=
        fun q => (NumD.Hom.ofIso J).rel_img _
      have hw := NumD.Hom.wp_eq (NumD.Hom.ofIso J) (twQ (β := β) h q₁) (twQ (β := β) h q₂)
        (tauHom J h q₁) (tauHom J h q₂) rfl (hrel q₁) rfl (hrel q₂)
      rw [wp_twQ] at hw
      show N'.wp (tauHom J h q₁) (tauHom J h q₂) = _
      rw [hw]
      exact Units.ext rfl
  · obtain ⟨a1, b1⟩ := twJ_elim J t1
    obtain ⟨a2, b2⟩ := twJ_elim J t2
    refine ⟨?_, ?_⟩
    · exact Multiplicative.toAdd.injective
        (a1.trans ((congrArg (fun x => J.e (Multiplicative.toAdd x)) e1).trans a2.symm))
    · rw [b1, b2]
      calc isoG J (twP β u r₁ q₁.1.1.toAdd q₁.1.2) = isoG J (twP β u r₂ q₂.1.1.toAdd q₂.1.2 ^ m) := by
            rw [twistMap_pow, hr, e1, e2]
        _ = _ := map_pow _ _ _
end GlobalTheory.Relabel
