-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_ideal_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:15:11.386373+00:00
-- url     : https://prove2.me/submissions/86843c28-0aa2-4bab-b580-88d9ee4e9c0b

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_59.hex_b7.Thm_GroundTheory_Global_exists_subset_idealFiniteAdeles
import Theorems.hex_fe.hex_1f.Thm_GroundTheory_Global_isCompact_idealFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Q : Set (Matrix (Fin n) (Fin n) 𝔸ᶠ[K])} (hQ : IsCompact Q)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ X : Matrix (Fin n) (Fin n) 𝔸ᶠ[K],
        (∀ i j, X i j ∈ idealFiniteAdeles I) → ∀ i j, (a * X * b) i j ∈ idealFiniteAdeles J := by
  set B : Set (Matrix (Fin n) (Fin n) 𝔸ᶠ[K]) :=
    Set.pi univ fun _ => Set.pi univ fun _ => (idealFiniteAdeles I : Set 𝔸ᶠ[K]) with hB
  have hBc : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_idealFiniteAdeles I
  set S : Set 𝔸ᶠ[K] := ⋃ p : Fin n × Fin n,
    (fun q : (Matrix (Fin n) (Fin n) 𝔸ᶠ[K] × Matrix (Fin n) (Fin n) 𝔸ᶠ[K]) ×
        Matrix (Fin n) (Fin n) 𝔸ᶠ[K] => (q.1.1 * q.2 * q.1.2) p.1 p.2) '' ((Q ×ˢ Q) ×ˢ B)
    with hS
  have hSc : IsCompact S := by
    refine isCompact_iUnion fun p => ((hQ.prod hQ).prod hBc).image ?_
    have hm : Continuous fun q : (Matrix (Fin n) (Fin n) 𝔸ᶠ[K] ×
        Matrix (Fin n) (Fin n) 𝔸ᶠ[K]) × Matrix (Fin n) (Fin n) 𝔸ᶠ[K] => q.1.1 * q.2 * q.1.2 :=
      ((continuous_fst.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
        (continuous_snd.comp continuous_fst)
    exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hm)
  obtain ⟨J, hJ⟩ := exists_subset_idealFiniteAdeles hSc
  refine ⟨J, fun a ha b hb X hX i j => hJ (mem_iUnion.2 ⟨(i, j), ((a, b), X), ⟨⟨ha, hb⟩,
    fun i _ => fun j _ => hX i j⟩, rfl⟩)⟩
end GroundTheory.Automorphic.GJGlobal
