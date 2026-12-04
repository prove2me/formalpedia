-- Prove2me | solution 1 for GlobalTheory.Orb.eventually_conj_mem_stabLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:19.551627+00:00
-- url     : https://prove2.me/submissions/cbdda6fe-d607-4d83-bf3a-d8c61962812c

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_46.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqFixedUnitHenselian
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Theorems.hex_7b.hex_fc.Thm_GlobalTheory_Orb_eventually_conj_of_charpoly_eq
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e9.hex_c3.Thm_GlobalTheory_AdelicU_eventually_proj_mem_stabLoc
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic
import Theorems.hex_c6.hex_11.Thm_GlobalTheory_ClassParam_krylov_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_45.hex_48.Thm_GlobalTheory_Orb_charpoly_conj_GL
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic krylov_map)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.Orb
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (L : Submodule (𝓞 E) (Fin n → E))
    [Submodule.IsLattice E L] {γ : GRat σ J} (hγ : IsRegSS γ.1.1) :
    ∀ᶠ v in cofinite, {x | x⁻¹ * proj σ J v (ratEmb σ J γ) * x ∈ stabLoc σ J L v} =
      (cent (proj σ J v (ratEmb σ J γ)) : Set (GLoc σ J v)) * (stabLoc σ J L v : Set (GLoc σ J v)) := by
  filter_upwards [eventually_conj_of_charpoly_eq h hJ L hγ, eventually_proj_mem_stabLoc σ J L (ratEmb σ J γ)]
    with v hv hg
  have e : (matHom _ σ J (proj σ J v (ratEmb σ J γ))).1.charpoly = γ.1.1.charpoly.map (inclR (Fv F v)) := by
    rw [proj_ratEmb]; exact charpoly_map _ _
  generalize proj σ J v (ratEmb σ J γ) = g at hg e
  refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨k, hk, hkx⟩ := hv g hg _ hx e (by rw [map_mul, map_mul, map_inv, charpoly_conj_GL, e])
    refine ⟨x * k⁻¹, mem_cent.2 ?_, k, hk, inv_mul_cancel_right x k⟩
    calc x * k⁻¹ * g = x * (k⁻¹ * g * k) * k⁻¹ := by group
      _ = _ := by rw [hkx]; group
  · rintro ⟨t, ht, k, hk, rfl⟩
    have : (t * k)⁻¹ * g * (t * k) = k⁻¹ * (t⁻¹ * (g * t)) * k := by group
    change (t * k)⁻¹ * g * (t * k) ∈ stabLoc σ J L v
    rw [this, ← mem_cent.1 ht, inv_mul_cancel_left]
    exact mul_mem (mul_mem (inv_mem hk) hg) hk
end GlobalTheory.Orb
