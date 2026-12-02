-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.arcHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:42.95242+00:00
-- url     : https://prove2.me/submissions/865c321c-c596-406c-bd4b-454de328a554

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_88.hex_25.Thm_P2M_Formalism_ExponentWindows_E_Prim_pshape__a8bef7f7c5e1
import Theorems.hex_f9.hex_16.Thm_Formalism_ExponentWindows_E_Prim_constant_model_setting
import Theorems.hex_d6.hex_a0.Thm_Formalism_ExponentWindows_E_lemma_C_full_holds
import Theorems.hex_55.hex_b9.Thm_Formalism_ExponentWindows_E_word_constants_holds
import Theorems.hex_d7.hex_b8.Thm_Formalism_ExponentWindows_lemma_C_valuation_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  {V₁ V₂ : Type} [AddCommGroup V₁] [Module (PowerSeries O) V₁] [AddCommGroup V₂]
  [Module (PowerSeries O) V₂] {L₁ : Lat B n V₁} {L₂ : Lat B n V₂}
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ} (hB : PrimBase B ϖ e)
    {h : LatHom L₁ L₂} {c : ZMod n} {ell ellmax : ℕ} (hell : ell ≤ ellmax) {H : ℕ → ℕ}
    {g sig rr kap : ℕ}
    (hA : PrimArc h c ell H g sig rr (parA sig rr g ellmax) kap ϖ) :
    ArcHyp h c ell (Formalism.ExponentWindows.abelian₂ B.p H ell) g sig rr (parA sig rr g ellmax) kap ϖ := by
  obtain ⟨r₁, r₂, S₁, S₂, m, b, kind, U₁, U₂, PP, PP', hP⟩ := hA
  have hℓ : 2 ≤ B.ℓ := by have := hB.three_le; omega
  have hsh : B.PShape ell := pshape' hϖ hB ell
  have hMS : LevelModelSetting ϖ B.ℓ ell B.p H b kind U₁ U₂ :=
    ⟨hℓ, constant_model_setting hB.one_le_e hB.assoc hB.e3 hℓ hsh, hP.sat₁, hP.sat₂, hP.b_le_H⟩
  refine ⟨r₁, r₂, S₁, S₂, m, H, b, kind, U₁, U₂, PP, PP', rfl, hP.p4c₁, hP.p4c₂, hP.equiv₁,
    hP.equiv₂, hP.k2iii, hP.rd₁, hP.rd₂, hP.k3a2, hP.k3a4, hP.dcFix, hP.partner₁, hP.partner₂,
    hP.p3₁, hP.p3₂, hP.p4a₁, hP.p4a₂, hP.p4b₁, hP.p4b₂, hP.bridge₁, hP.bridge₂, hP.mapFl, hP.p4d,
    hP.ppval, hMS, hP.lLift, ?_⟩
  rcases hP.word with hW | hW | hW | hW | hW
  · exact Or.inl hW
  · exact Or.inr (Or.inl hW)
  · exact Or.inr (Or.inr (Or.inl hW))
  · obtain ⟨s₀, s₁, h0, h1, h2, h3, h4⟩ := hW
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s₀, s₁, h0, h1, h2, h3, h4,
      (word_constants_holds O ϖ hϖ B.ℓ ell B.p b hℓ hMS.2.1 s₀ s₁ h0 h1).1⟩)))
  · obtain ⟨s₀, s₁, h0, h1, h2, h3, h4, h5, h6⟩ := hW
    have hb : 1 ≤ b s₀ := by
      have := hP.g_lt_b s₀ (by omega) (by rw [h3]; decide)
      omega
    have hle : 2 * sig + rr + 2 * g * ell ≤ parA sig rr g ellmax := by
      have := Nat.mul_le_mul_left (2 * g) hell
      unfold parA
      omega
    have hC : CLift B.ℓ (parA sig rr g ellmax) (U₁ s₁) (U₂ s₁) m.prL :=
      lemma_C_full_holds lemma_C_valuation_real O ϖ hϖ B e hB.one_le_e hB.assoc n V₁ V₂ L₁ L₂ h c ell _
        r₁ r₂ S₁ S₂ m H b kind U₁ U₂ g sig rr _ rfl hsh hMS hP.rd₁ hP.rd₂ hP.partner₁ hP.partner₂
        hP.p3₁ hP.p3₂ hP.p4a₁ hP.p4a₂ hP.bridge₁ hP.bridge₂ hP.flReg hP.mapFl hP.p4d s₀ s₁ h0 h1
        h2 h3 h4 (hP.cMap s₁ h1 h2) hle h6 h5
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s₀, s₁, h0, h1, h2, h3, h4, hC,
      (word_constants_holds O ϖ hϖ B.ℓ ell B.p b hℓ hMS.2.1 s₀ s₁ h0 h1).2 hb⟩)))
end Formalism.ExponentWindows.E.Prim
