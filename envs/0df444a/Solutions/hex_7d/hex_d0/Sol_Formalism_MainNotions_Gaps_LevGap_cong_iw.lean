-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.cong_iw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:08:10.010531+00:00
-- url     : https://prove2.me/submissions/de5cde55-b17d-4005-a6e5-b1908498f03b

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_02.hex_2c.Thm_Formalism_MainNotions_Gaps_LevGap_natCast_mem_max
import Theorems.hex_4f.hex_10.Thm_Formalism_MainNotions_Gaps_LevGap_map_one_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
open Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable {k : ℕ} (P : Par F E k) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {a : E} (s : SplitAt P.σ v a) {p : ℕ} (hp : (p : 𝓞 F) ∈ v.asIdeal)
    (g : GL (Fin k) (E ⊗[F] v.adicCompletion F)) (hU : g ∈ UPts P.σ P.J (v.adicCompletion F))
    (hg : CongAt v p g) (hg' : CongAt v p g⁻¹) : g ∈ P.iwPre v s.φ := by
  refine ⟨hU, ?_⟩
  set ψ : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F :=
    (RingHom.fst _ _).comp s.φ.toRingHom with hψ
  have hint : ∀ x ∈ intV E v, ψ x ∈ v.adicCompletionIntegers F := fun x hx => ((s.int x).1 hx).1
  let ι : v.adicCompletionIntegers F →+* v.adicCompletion F := algebraMap _ _
  have key : ∀ g : GL (Fin k) (E ⊗[F] v.adicCompletion F), CongAt v p g →
      ∃ A : Matrix (Fin k) (Fin k) (v.adicCompletionIntegers F),
        RingHom.mapMatrix ι A = ((bc ψ g : GL (Fin k) (v.adicCompletion F)) :
          Matrix (Fin k) (Fin k) (v.adicCompletion F)) ∧
        ∀ i j, Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) (A i j) =
          (1 : Matrix (Fin k) (Fin k) _) i j := by
    intro g hg
    choose t ht he using hg
    refine ⟨fun i j => (1 : Matrix (Fin k) (Fin k) (v.adicCompletionIntegers F)) i j +
      ((p : ℕ) : v.adicCompletionIntegers F) * ⟨ψ (t i j), hint _ (ht i j)⟩, ?_, fun i j => ?_⟩
    · refine Matrix.ext fun i j => ?_
      have h1 : (g : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) i j =
          (1 : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) i j +
            (p : E ⊗[F] v.adicCompletion F) * t i j := by rw [← he i j]; ring
      show ι ((1 : Matrix (Fin k) (Fin k) (v.adicCompletionIntegers F)) i j +
        ((p : ℕ) : v.adicCompletionIntegers F) * ⟨ψ (t i j), hint _ (ht i j)⟩) =
        ψ ((g : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) i j)
      rw [h1, map_add, map_add, map_mul, map_mul, map_one_apply, map_one_apply, map_natCast,
        map_natCast]
      rfl
    · rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (natCast_mem_max v hp), zero_mul,
        add_zero, map_one_apply]
  obtain ⟨A, hA, hA1⟩ := key g hg
  obtain ⟨B, hB, _⟩ := key g⁻¹ hg'
  have inj : Function.Injective (RingHom.mapMatrix (m := Fin k) ι) := by
    intro X Y h
    exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  rw [map_inv] at hB
  have hAB : A * B = 1 := inj (by rw [map_mul, map_one, hA, hB, Units.mul_inv])
  have hBA : B * A = 1 := inj (by rw [map_mul, map_one, hA, hB, Units.inv_mul])
  refine Subgroup.mem_map.2 ⟨⟨A, B, hAB, hBA⟩, ?_, Units.ext hA⟩
  have h1 : redGL (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F))
      (⟨A, B, hAB, hBA⟩ : GL (Fin k) (v.adicCompletionIntegers F)) = 1 :=
    Units.ext (Matrix.ext fun i j => hA1 i j)
  rw [Subgroup.mem_comap, h1]
  exact one_mem _
end Formalism.MainNotions.Gaps.LevGap
