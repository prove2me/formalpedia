-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:21:43.291209+00:00
-- url     : https://prove2.me/submissions/9c0b0e5e-b199-45f6-84b5-e7531f05144b

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (S : StepLevel F E σ J T f bad) (x0 : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (hs : RndStabTriv S x0)
    {a b : GL (Fin n) E} (ha : a ∈ UJ (σ : E →+* E) J) (hb : b ∈ UJ (σ : E →+* E) J) {k l : S.U}
    (h : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) a * x0.1 * k.1 =
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) b * x0.1 * l.1) : a = b ∧ k = l := by
  have hδ : b⁻¹ * a ∈ UJ (σ : E →+* E) J := (UJ (σ : E →+* E) J).mul_mem ((UJ (σ : E →+* E) J).inv_mem hb) ha
  have e : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (b⁻¹ * a) * x0.1 = x0.1 * (l * k⁻¹ : S.U).1 := by
    have h' : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) a * x0.1 =
        bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) b * x0.1 * l.1 * k.1⁻¹ := by
      rw [← h]; group
    rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, h']; group
  have h1 := hs _ hδ _ e
  have hab : a = b := (inv_mul_eq_one.1 h1).symm
  subst hab
  exact ⟨rfl, Subtype.ext (mul_left_cancel h)⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
