-- Prove2me | solution 1 for GlobalTheory.StabClassCount.exists_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:11:04.452261+00:00
-- url     : https://prove2.me/submissions/20ce01c1-2c9d-4bba-9224-389d7d86e38b

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLatticeStatement
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroupsStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
import Theorems.hex_9f.hex_b6.Thm_GlobalTheory_StabClassCount_count
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_mem_stabLoc
import Theorems.hex_a4.hex_3d.Thm_GlobalTheory_T_bounded_count_finite_index_subgroups
import Theorems.hex_5e.hex_c2.Thm_GlobalTheory_T_strong_approximation_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.StabClassCount
namespace GlobalTheory.StabClassCount
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] :
    ∃ c : ℕ, ∀ m : ℕ, 0 < m → ∃ T : Finset (GAd σ J), T.card ≤ m ^ c ∧ ∀ g : GAd σ J,
      (∀ v, ∀ y ∈ latLoc F L v, m • ((matHom (Fv F v) σ J (proj σ J v g)).1 *ᵥ y) ∈ latLoc F L v ∧
        m • ((matHom (Fv F v) σ J (proj σ J v g)⁻¹).1 *ᵥ y) ∈ latLoc F L v) →
      ∃ x ∈ T, ∀ v, (proj σ J v x)⁻¹ * proj σ J v g ∈ stabLoc σ J L v := by
  haveI : Module.Finite (𝓞 E) L := Module.Finite.iff_fg.2 (Submodule.IsLattice.fg (A := E))
  haveI : Module.Finite ℤ L := Module.Finite.trans (𝓞 E) L
  obtain ⟨c, hc⟩ := GlobalTheory.T.bounded_count_finite_index_subgroups L
  refine ⟨2 * c, fun m hm => ?_⟩
  obtain ⟨T, hT, hT'⟩ := hc (m ^ 2) (pow_pos hm 2)
  let φ : ∀ v : HeightOneSpectrum (𝓞 F), L →+ (Fin n → Fv F v ⊗[F] E) := fun v =>
    { toFun := fun x i => (1 : Fv F v) ⊗ₜ[F] x.1 i
      map_zero' := funext fun i => TensorProduct.tmul_zero _ _
      map_add' := fun x y => funext fun i => TensorProduct.tmul_add _ _ _ }
  let ρ : ∀ v : HeightOneSpectrum (𝓞 F), GAd σ J →* AddMonoid.End (Fin n → Fv F v ⊗[F] E) := fun v =>
    (colAct n _).comp ((matHom (Fv F v) σ J).comp (proj σ J v))
  obtain ⟨T', h1, h2⟩ := count (Λ := fun v => (latLoc F L v).toAddSubgroup) (φ := φ) (ρ := ρ) (m := m)
    (fun v x => tmul_mem_latLoc (one_mem _) x.2)
    (fun v x hx => by
      rw [← Nat.cast_smul_eq_nsmul F] at hx
      exact (smul_eq_zero.1 hx).resolve_left (Nat.cast_ne_zero.2 hm.ne'))
    (fun v y hy => by
      obtain ⟨x, hx, h⟩ := GlobalTheory.T.strong_approximation_lattice F E n L (m ^ 2) (pow_pos hm 2) v y hy
      exact ⟨⟨x, hx⟩, h⟩) T hT'
  refine ⟨T', h1.trans (by rwa [pow_mul]), fun g hg => ?_⟩
  obtain ⟨x, hx, h3⟩ := h2 g fun v y hy => ⟨(hg v y hy).1, by
    have := (hg v y hy).2
    rwa [← map_inv] at this⟩
  refine ⟨x, hx, fun v => mem_stabLoc.2 fun y => ?_⟩
  rw [← map_inv, ← map_mul]
  exact h3 v y
end GlobalTheory.StabClassCount
