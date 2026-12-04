-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_adjoin_eq_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:33.046484+00:00
-- url     : https://prove2.me/submissions/59f1b70e-373c-4ddd-a79d-2be50650416e

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_c9.hex_a9.Thm_GroundTheory_ProfCoh_map_monicOfCoeffs
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_4f.hex_ab.Thm_GroundTheory_LocalField_coeff_sum_fin_C_mul_X_pow
import Theorems.hex_e8.hex_78.Thm_GroundTheory_LocalField_eq_monicOfCoeffs
import Theorems.hex_99.hex_90.Thm_GroundTheory_LocalField_exists_adjoin_eq_of_norm_coeff_sub_lt
import Theorems.hex_90.hex_27.Thm_GroundTheory_LocalField_monicOfCoeffs_sub_monicOfCoeffs
import Theorems.hex_a4.hex_ec.Thm_GroundTheory_LocalField_monic_monicOfCoeffs
import Theorems.hex_55.hex_0d.Thm_GroundTheory_LocalField_natDegree_monicOfCoeffs
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
variable {L : Type*} [NormedField L]
namespace GroundTheory.ProfCoh
theorem _root_.solution {k L : Type*} [Field k] [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] [Algebra k L] (hk : DenseRange (algebraMap k L)) {f : L[X]}
    (hfm : f.Monic) (hirr : Irreducible f) (hsep : f.Separable) (hfc : ∀ i, ‖f.coeff i‖ ≤ 1)
    (hpos : 0 < f.natDegree) (Ω : Type*) [Field Ω] [Algebra L Ω] [Algebra k Ω]
    [IsScalarTower k L Ω] [IsAlgClosed Ω] :
    ∃ g₀ : k[X], g₀.Monic ∧ ∃ β : Ω, aeval β g₀ = 0 ∧ ∃ α' : Ω, aeval α' f = 0 ∧
      IntermediateField.adjoin L {α'} = IntermediateField.adjoin L {β} := by
  obtain ⟨ε, hε, hK⟩ := GroundTheory.LocalField.exists_adjoin_eq_of_norm_coeff_sub_lt f hfm hirr hsep Ω
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n := ⟨_, rfl⟩
  rw [hn] at hpos
  have happrox : ∀ i : Fin n, ∃ x : k,
      ‖algebraMap k L x - f.coeff i‖ < min ε 1 := fun i ↦ by
    obtain ⟨x, hx⟩ := hk.exists_dist_lt (f.coeff i) (lt_min hε one_pos)
    exact ⟨x, by rwa [dist_comm, dist_eq_norm] at hx⟩
  choose x hx using happrox
  have hg₀m : (GroundTheory.LocalField.monicOfCoeffs x).Monic := GroundTheory.LocalField.monic_monicOfCoeffs x
  have hdeg : (GroundTheory.LocalField.monicOfCoeffs x).degree ≠ 0 := by
    rw [degree_eq_natDegree hg₀m.ne_zero, GroundTheory.LocalField.natDegree_monicOfCoeffs]
    exact_mod_cast hpos.ne'
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω _ hdeg
  have hgc := map_monicOfCoeffs (algebraMap k L) x
  have hfc' : f = GroundTheory.LocalField.monicOfCoeffs (fun i : Fin n ↦ f.coeff i) :=
    GroundTheory.LocalField.eq_monicOfCoeffs hfm hn
  refine ⟨_, hg₀m, β, hβ, hK ((GroundTheory.LocalField.monicOfCoeffs x).map (algebraMap k L))
    (hg₀m.map _) ?_ ?_ ?_ β (by rw [aeval_map_algebraMap]; exact hβ)⟩
  · rw [hg₀m.natDegree_map, GroundTheory.LocalField.natDegree_monicOfCoeffs, hn]
  · intro i
    rw [hgc, GroundTheory.LocalField.monicOfCoeffs, coeff_add, coeff_X_pow,
      GroundTheory.LocalField.coeff_sum_fin_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · omega
    · rw [add_zero, norm_one]
    · rw [zero_add]
      have := IsUltrametricDist.norm_add_le_max (algebraMap k L (x ⟨i, h2⟩) - f.coeff i) (f.coeff i)
      rw [sub_add_cancel] at this
      exact this.trans (max_le ((hx _).le.trans (min_le_right _ _)) (hfc i))
    · rw [add_zero, norm_zero]
      exact zero_le_one
  · intro i
    rw [← coeff_sub, hgc]
    conv_lhs => rw [hfc']
    rw [GroundTheory.LocalField.monicOfCoeffs_sub_monicOfCoeffs, GroundTheory.LocalField.coeff_sum_fin_C_mul_X_pow]
    split_ifs with h
    · exact (hx _).trans_le (min_le_left _ _)
    · rw [norm_zero]
      exact hε
end GroundTheory.ProfCoh
