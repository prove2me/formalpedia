-- Prove2me | solution 1 for GlobalTheory.PointEquivariance.embedding_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:26:51.873138+00:00
-- url     : https://prove2.me/submissions/3f4b5141-fb68-4e24-ae7f-62ab123ff101

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointEquivariance
variable (I : AutInst) (x x' : I.GA)
  (Φ : Submodule (𝓞 I.E) (Fin I.n → I.E) ≃o Submodule (𝓞 I.E) (Fin I.n → I.E))
namespace GlobalTheory.PointEquivariance
theorem _root_.solution (w : InfinitePlace I.E) :
    w.embedding = I.φ (w.comap (algebraMap I.F I.E)) ∨
      w.embedding = (starRingEnd ℂ).comp (I.φ (w.comap (algebraMap I.F I.E))) := by
  have hcm := I.cm
  have hconj : ∀ (ψ : I.E →+* ℂ) (e : I.E), ψ (star e) = starRingEnd ℂ (ψ e) := hcm.cmUnram.2.1
  have hF : ∀ c : I.F, w.embedding (algebraMap I.F I.E c) =
      I.φ (w.comap (algebraMap I.F I.E)) (algebraMap I.F I.E c) := by
    intro c
    rw [I.φ_over]
    have hmk : w.comap (algebraMap I.F I.E) = InfinitePlace.mk (w.embedding.comp (algebraMap I.F I.E)) := by
      conv_lhs => rw [← InfinitePlace.mk_embedding w]
      exact InfinitePlace.comap_mk _ _
    have hre : ComplexEmbedding.IsReal (w.embedding.comp (algebraMap I.F I.E)) := by
      have := hcm.totReal
      rw [← InfinitePlace.isReal_mk_iff, ← hmk]
      exact IsTotallyReal.isReal _
    rw [hmk]
    rcases InfinitePlace.embedding_mk_eq (w.embedding.comp (algebraMap I.F I.E)) with h | h
    · rw [h]
      rfl
    · rw [h, ComplexEmbedding.isReal_iff.1 hre]
      rfl
  generalize I.φ (w.comap (algebraMap I.F I.E)) = ψ at hF ⊢
  have hpt : ∀ e : I.E, ψ e = w.embedding e ∨ ψ e = starRingEnd ℂ (w.embedding e) := by
    intro e
    obtain ⟨s, hs⟩ := (hcm.fixed (e + star e)).1 (by rw [star_add, star_star, add_comm])
    obtain ⟨p, hp⟩ := (hcm.fixed (e * star e)).1 (by rw [star_mul, star_star, mul_comm])
    have ht : ψ e + ψ (star e) = w.embedding e + w.embedding (star e) := by
      rw [← map_add, ← map_add, ← hs]
      exact (hF s).symm
    have hn : ψ e * ψ (star e) = w.embedding e * w.embedding (star e) := by
      rw [← map_mul, ← map_mul, ← hp]
      exact (hF p).symm
    have h0 : (ψ e - w.embedding e) * (ψ e - w.embedding (star e)) = 0 := by
      linear_combination (ψ e) * ht - hn
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · rw [← hconj]
      exact Or.inr (sub_eq_zero.1 h)
  by_cases h1 : ψ = w.embedding
  · exact Or.inl h1.symm
  · right
    by_cases h2 : ψ = (starRingEnd ℂ).comp w.embedding
    · ext e
      rw [RingHom.comp_apply, h2, RingHom.comp_apply, Complex.conj_conj]
    · exfalso
      obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 h1
      obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 h2
      rw [RingHom.comp_apply] at hb
      have ha' := (hpt a).resolve_left ha
      have hb' := (hpt b).resolve_right hb
      rcases hpt (a + b) with h | h
      · rw [map_add, map_add, hb'] at h
        exact ha (add_right_cancel h)
      · rw [map_add, map_add, map_add, ha'] at h
        exact hb (add_left_cancel h)
end GlobalTheory.PointEquivariance
