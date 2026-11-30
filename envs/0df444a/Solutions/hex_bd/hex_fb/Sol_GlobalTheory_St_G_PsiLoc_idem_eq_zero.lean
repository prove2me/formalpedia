-- Prove2me | solution 1 for GlobalTheory.St.G.PsiLoc.idem_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:03:37.400907+00:00
-- url     : https://prove2.me/submissions/1600e5f1-a09b-44de-9051-a0bbb0e223cf

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_7a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrime
import Theorems.hex_59.hex_77.Thm_GlobalTheory_St_G_PsiLoc_ie_mem
import Theorems.hex_ca.hex_5f.Thm_GlobalTheory_St_G_PsiLoc_exists_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ec.hex_b7.Thm_Formalism_UG_P_afsplit_prV_IE
import Theorems.hex_88.hex_f4.Thm_GlobalTheory_St_G_IntAd_integral_adeles_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.PsiLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.St.G.PsiLoc
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∈ v.asIdeal)
    {e : E ⊗[F] v.adicCompletion F} (he : e ∈ intV E v) (hee : e * e = e)
    (hd : ∃ t ∈ OAd F E, Formalism.UG.P.afsplitIE v e = (p : E ⊗[F] Ad F) * t) : e = 0 := by
  obtain ⟨t, ht, hte⟩ := hd
  have hprops := GlobalTheory.St.G.IntAd.integral_adeles_properties F E
  have hs : Formalism.UG.prV (E := E) v t ∈ intV E v := (hprops.1 t).1 ht v
  have hes : e = (p : E ⊗[F] v.adicCompletion F) * Formalism.UG.prV (E := E) v t := by
    have h1 := congrArg (Formalism.UG.prV (E := E) v) hte
    rwa [Formalism.UG.P.afsplit_prV_IE, map_mul, map_natCast] at h1
  have hidem : IsIdempotentElem e := hee
  have hpow : ∀ k : ℕ, e = (p : E ⊗[F] v.adicCompletion F) ^ (k + 1) *
      (Formalism.UG.prV (E := E) v t) ^ (k + 1) := fun k => by
    rw [← mul_pow, ← hes, hidem.pow_succ_eq]
  have hzero : Formalism.UG.P.afsplitIE v e = 0 := by
    refine hprops.2.2.1 _ fun m hm => ?_
    obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
    obtain ⟨u, hu, hmu⟩ := exists_inv (E := E) v ((Nat.Prime.coprime_iff_not_dvd hp).2 hm') hv
    set s := Formalism.UG.prV (E := E) v t
    have hw : u * (p : E ⊗[F] v.adicCompletion F) * s ^ (k + 1) ∈ intV E v :=
      mul_mem (mul_mem hu (natCast_mem _ p)) (pow_mem hs _)
    have he' : e = ((p ^ k * m' : ℕ) : E ⊗[F] v.adicCompletion F) *
        (u * (p : E ⊗[F] v.adicCompletion F) * s ^ (k + 1)) := by
      calc e = ((m' : E ⊗[F] v.adicCompletion F) * u) * e := by rw [hmu, one_mul]
        _ = ((m' : E ⊗[F] v.adicCompletion F) * u) *
            ((p : E ⊗[F] v.adicCompletion F) ^ (k + 1) * s ^ (k + 1)) := by rw [← hpow k]
        _ = _ := by push_cast; ring
    refine ⟨Formalism.UG.P.afsplitIE v (u * (p : E ⊗[F] v.adicCompletion F) * s ^ (k + 1)),
      ie_mem v hw, ?_⟩
    conv_lhs => rw [he']
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have h2 := Formalism.UG.P.afsplit_prV_IE (E := E) v e
  rw [hzero, map_zero] at h2
  exact h2.symm
end GlobalTheory.St.G.PsiLoc
