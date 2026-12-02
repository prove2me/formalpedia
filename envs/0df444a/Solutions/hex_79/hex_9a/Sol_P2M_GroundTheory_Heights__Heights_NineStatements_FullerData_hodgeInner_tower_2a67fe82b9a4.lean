-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeInner_tower_2a67fe82b9a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:38.01876+00:00
-- url     : https://prove2.me/submissions/af274d99-5071-4756-a009-4bccccf988e3

import Mathlib
import Definitions.hex_bf.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Covolume
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Theorems.hex_f0.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_towerZBasis_apply_51d1a749996f
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_f9.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeInner_of_iso_379d4f1a740f
import Theorems.hex_52.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_lieComp_smul_22bc3846bfd2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights.LowerBoundFree
  Module Matrix
open scoped Matrix ComplexConjugate Kronecker
open GroundTheory.Heights₂.Heights.NineStatements.FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
namespace GroundTheory.Heights₂.Heights.NineStatements.FullerData
theorem _root_.solution {z : (Σ k, ι k) → ℂ} (hz : z ∈ D.Xo) {I : Submodule (𝓞 Em) (Fin D.N → Em)}
    (hI : D.herm.IsIso I) {ρ : ℕ} {v : Fin ρ → Fin D.N → Em} (hv : ∀ a, v a ∈ I)
    (hli : LinearIndependent (𝓞 Em) v) (p q : Fin ρ × (Em →+* ℂ)) :
    ((D.hodgeInner z (towerZBasis hli p : Fin D.N → Em) (towerZBasis hli q : Fin D.N → Em) : ℝ) : ℂ) =
      ∑ σ : Em →+* ℂ, star (σ ((RingOfIntegers.basis Em (equivReindex Em p.2) : 𝓞 Em) : Em)) *
        D.gramLieAll z v σ p.1 q.1 * σ ((RingOfIntegers.basis Em (equivReindex Em q.2) : 𝓞 Em) : Em) := by
  have hJI : Submodule.span (𝓞 Em) (Set.range v) ≤ I :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hv a)
  rw [D.hodgeInner_of_iso hz hI (hJI (towerZBasis hli p).2) (hJI (towerZBasis hli q).2)]
  simp only [towerZBasis_apply, HermDatum.lieComp_smul]
  set ωp := ((RingOfIntegers.basis Em (equivReindex Em p.2) : 𝓞 Em) : Em)
  set ωq := ((RingOfIntegers.basis Em (equivReindex Em q.2) : 𝓞 Em) : Em)
  set G := fun τ => D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v
  have hw : ∀ τ, ∑ c, conj (D.herm.emb τ ωp *
        D.herm.lieComp (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ (v p.1) c) *
      (D.herm.emb τ ωq * D.herm.lieComp (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ (v q.1) c) =
      conj (D.herm.emb τ ωp) * D.herm.emb τ ωq * G τ p.1 q.1 := by
    intro τ
    simp only [G, HermDatum.gramLie, Matrix.of_apply, Finset.mul_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [hw]
  rw [← D.herm.embEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [gramLieAll, Equiv.symm_apply_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, HermDatum.embEquiv_inl,
    HermDatum.embEquiv_inr, RingHom.comp_apply, Matrix.map_apply, Complex.star_def, Complex.conj_conj]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [show ∀ w : ℂ, (2 : ℂ) * (w.re : ℂ) = w + conj w from fun w => by rw [Complex.add_conj]; push_cast; ring]
  simp only [map_mul, Complex.conj_conj, G]
  ring
end GroundTheory.Heights₂.Heights.NineStatements.FullerData
