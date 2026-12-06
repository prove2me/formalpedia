-- Prove2me | solution 1 for Formalism.L2.DIV.nb_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:40:53.960218+00:00
-- url     : https://prove2.me/submissions/0f05e5b2-7cfa-44f7-802c-7b53dca598c4

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_ff.hex_19.Thm_Formalism_L2_DIV_nb_VV_eq_bid
import Theorems.hex_1d.hex_8b.Thm_Formalism_L2_DIV_nb_global
import Theorems.hex_d4.hex_b7.Thm_Formalism_L2_DIV_nb_le_VV
import Theorems.hex_0b.hex_6a.Thm_Formalism_L2_DIV_nb_nabStd_eq
import Theorems.hex_11.hex_c4.Thm_Formalism_L2_DIV_nb_nabStd_fg
import Theorems.hex_3a.hex_dc.Thm_Formalism_L2_DIV_nb_osmul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem solution {lam : ι → DomWeight n} {T : Submodule (𝓞 K) (Pol K ι n)} (hc : NbComm lam T)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    Submodule.IsLattice K ((transLat lam T M).comap ((VV K lam).subtype.restrictScalars (𝓞 K))) := by
  obtain ⟨e, he, h1, h2⟩ := nb_global hc M hM
  have he' : algebraMap (𝓞 K) K e ≠ 0 := by
    rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  constructor
  · let φ : VV K lam →ₗ[𝓞 K] Pol K ι n := e • ((VV K lam).subtype.restrictScalars (𝓞 K))
    have hφ : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      have h3 : e • (x : Pol K ι n) = e • (y : Pol K ι n) := hxy
      rw [nb_osmul, nb_osmul] at h3
      exact smul_right_injective _ he' h3
    refine Submodule.fg_of_fg_map_injective φ hφ (Submodule.FG.of_le (nb_nabStd_fg lam) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact h1 _ hx
  · apply Submodule.map_injective_of_injective (f := (VV K lam).subtype) (VV K lam).injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    · refine le_trans (le_of_eq (nb_VV_eq_bid lam)) ?_
      rw [Submodule.span_le]
      intro P hP
      have hP1 : P ∈ nabStd K lam := by
        rw [nb_nabStd_eq]
        exact Submodule.subset_span hP
      have hP2 := h2 P hP1
      have hP3 : e • P ∈ VV K lam := nb_le_VV hc M hM _ hP2
      have hP4 : e • P ∈ Submodule.span K ((VV K lam).subtype ''
          ((transLat lam T M).comap ((VV K lam).subtype.restrictScalars (𝓞 K)) : Set (VV K lam))) :=
        Submodule.subset_span ⟨⟨e • P, hP3⟩, hP2, rfl⟩
      have := Submodule.smul_mem _ (algebraMap (𝓞 K) K e)⁻¹ hP4
      rwa [nb_osmul, smul_smul, inv_mul_cancel₀ he', one_smul] at this
