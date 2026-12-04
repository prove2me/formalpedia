-- Prove2me | solution 1 for Formalism.L2.Col.stabRat_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:59.290756+00:00
-- url     : https://prove2.me/submissions/0b46b218-0189-48d6-9b97-0a5eb9ae08f9

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_2c.hex_b6.Thm_Formalism_L2_Col_rlc_rel_of_orbit
import Theorems.hex_db.hex_28.Thm_Formalism_L2_Col_rlc_ratHom_stabRat
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (d : DecoSet E n ST SG) (y : UAd hc n)
    (hy : decoOf ST SG (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d) (γ : URat hc n) :
    γ ∈ (stabRat hc n ST SG H d).range ↔
      Formalism.UG.bc (Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (γ : GL (Fin n) E) ∈
        (levU hc n ST SG H).map (MulAut.conj (y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))).toMonoidHom := by
  constructor
  · rintro ⟨a, rfl⟩
    have ha : decoOf ST SG (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        a.1 • decoOf ST SG (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
      rw [hy]; exact a.2.symm
    obtain ⟨γ', k, h1, -, e⟩ := rlc_rel_of_orbit hc n ST SG H a.1 ha
    have hγ : γ' = stabRat hc n ST SG H d a :=
      (ratHom_bijective hc n).1 (h1.trans (rlc_ratHom_stabRat hc n ST SG H d a).symm)
    refine ⟨k.1, k.2, ?_⟩
    rw [← hγ]
    show (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * k.1 * (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ = _
    have e' : Formalism.UG.bc (iA F E) (γ' : GL (Fin n) E) = (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * k.1 *
        (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ := by
      exact eq_mul_inv_of_mul_eq (eq_mul_inv_iff_mul_eq.1 e).symm
    exact e'.symm
  · rintro ⟨k, hk, e⟩
    have e' : (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * k * (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ =
        Formalism.UG.bc (iA F E) (γ : GL (Fin n) E) := e
    have h1 := rlc_decoOf_sm hc n ST SG H γ ⟨k, hk⟩ y
    have h2 : Formalism.UG.bc (iA F E) (γ : GL (Fin n) E) * (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * k⁻¹ =
        (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
      rw [← e']; group
    have h3 : ((ratHom hc n γ, levRed hc n ST SG H ⟨k, hk⟩) : UF E n × H) • d = d := by
      have h1' : decoOf ST SG (Formalism.UG.bc (iA F E) (γ : GL (Fin n) E) * (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * k⁻¹) =
        ((ratHom hc n γ, levRed hc n ST SG H ⟨k, hk⟩) : UF E n × H) •
          decoOf ST SG (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := h1
      rw [h2, hy] at h1'
      exact h1'.symm
    refine ⟨⟨_, h3⟩, ?_⟩
    exact (ratHom_bijective hc n).1 (rlc_ratHom_stabRat hc n ST SG H d ⟨_, h3⟩)
end Formalism.L2.Col
