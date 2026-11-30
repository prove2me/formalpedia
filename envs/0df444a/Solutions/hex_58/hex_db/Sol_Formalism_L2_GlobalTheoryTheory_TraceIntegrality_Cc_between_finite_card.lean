-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.between_finite_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:44:22.237786+00:00
-- url     : https://prove2.me/submissions/8c561f9c-c8ed-4dab-bc54-4c20a305a730

import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_52.hex_93.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HadamardUnitDiagonalDetLeOne
import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Theorems.hex_40.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_psi_mulVec
import Theorems.hex_f8.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_psi_injective
import Theorems.hex_1c.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_det_map_ne
import Theorems.hex_9f.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_card_quot
import Theorems.hex_3e.hex_4a.Thm_Formalism_HN_PlaceDecomposition_psi_injective
import Theorems.hex_98.hex_a2.Thm_Formalism_HermitianLattices_LatticeEstimates_moduli_intermediate_bound
import Theorems.hex_50.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_genMod_fg
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
theorem _root_.solution {n : ℕ} (Gm : Matrix (Fin n) (Fin n) (𝓞 E))
    (hdet : (Gm.map ((↑) : 𝓞 E → E)).det ≠ 0) :
    (Between (Gm.map ((↑) : 𝓞 E → E))).Finite ∧
    (Between (Gm.map ((↑) : 𝓞 E → E))).ncard ≤ (Algebra.norm ℤ Gm.det).natAbs ^ n := by
  classical
  set G := Gm.map ((↑) : 𝓞 E → E) with hG
  set Rg := LinearMap.range (Matrix.mulVecLin Gm) with hRg
  have hcard := card_quot Gm (det_map_ne Gm hdet)
  have hpos : (Algebra.norm ℤ Gm.det).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    exact (Algebra.norm_ne_zero_iff).2 (det_map_ne Gm hdet)
  have : Finite ((Fin n → 𝓞 E) ⧸ Rg) := Nat.finite_of_card_ne_zero (hcard ▸ hpos)
  let θ : Submodule (𝓞 E) ((Fin n → 𝓞 E) ⧸ Rg) → Submodule (𝓞 E) (Fin n → E) :=
    fun H ↦ (H.comap Rg.mkQ).map (psi G)
  let Gen : Set (Submodule (𝓞 E) ((Fin n → 𝓞 E) ⧸ Rg)) :=
    {H | ∃ s : Fin n → (Fin n → 𝓞 E) ⧸ Rg, Submodule.span (𝓞 E) (Set.range s) = H}
  have hsub : Between G ⊆ θ '' Gen := by
    rintro C ⟨h0, h1, hfg⟩
    have hRC : Rg ≤ C.comap (psi G) := by
      rintro _ ⟨m, rfl⟩
      show psi G (Gm *ᵥ m) ∈ C
      rw [psi_mulVec Gm hdet]
      exact h0 ⟨m, rfl⟩
    refine ⟨(C.comap (psi G)).map Rg.mkQ, ?_, ?_⟩
    · obtain ⟨b, hb, hgen⟩ := Fr.genMod_fg (E := E) (Nat.card ((Fin n → 𝓞 E) ⧸ Rg)) Nat.card_pos.ne' n C hfg
      have hb' : ∀ a, ∃ m, psi G m = b a := fun a ↦ h1 (hb a)
      choose mb hmb using hb'
      refine ⟨fun a ↦ Rg.mkQ (mb a), le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        refine Submodule.mem_map_of_mem ?_
        show psi G (mb a) ∈ C
        rw [hmb]
        exact hb a
      · rintro _ ⟨m, hm, rfl⟩
        obtain ⟨c, z, hz, hx⟩ := hgen (psi G m) hm
        obtain ⟨mz, hmz⟩ := h1 hz
        have hN : (Nat.card ((Fin n → 𝓞 E) ⧸ Rg)) • Rg.mkQ mz = 0 := card_nsmul_eq_zero'
        have hm_eq : m = ∑ a, c a • mb a + (Nat.card ((Fin n → 𝓞 E) ⧸ Rg)) • mz := by
          apply psi_injective G hdet
          rw [map_add, map_sum, map_nsmul, hx, hmz, ← Nat.cast_smul_eq_nsmul E]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_smul, hmb]
        rw [hm_eq, map_add, map_sum, map_nsmul, hN, add_zero]
        exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
    · show (((C.comap (psi G)).map Rg.mkQ).comap Rg.mkQ).map (psi G) = C
      rw [Submodule.comap_map_mkQ, sup_eq_right.2 hRC, Submodule.map_comap_eq, inf_eq_right.2 h1]
  have hGfin : Gen.Finite := by
    refine (Set.finite_range fun s : Fin n → (Fin n → 𝓞 E) ⧸ Rg ↦ Submodule.span (𝓞 E) (Set.range s)).subset ?_
    rintro H ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  have hGcard : Gen.ncard ≤ Nat.card ((Fin n → 𝓞 E) ⧸ Rg) ^ n := by
    have := Formalism.HermitianLattices.LatticeEstimates.moduli_intermediate_bound (𝓞 E) ((Fin n → 𝓞 E) ⧸ Rg) n
    rw [← Nat.card_coe_set_eq]
    exact this
  refine ⟨(hGfin.image θ).subset hsub, ?_⟩
  calc (Between G).ncard ≤ (θ '' Gen).ncard := Set.ncard_le_ncard hsub (hGfin.image θ)
    _ ≤ Gen.ncard := Set.ncard_image_le hGfin
    _ ≤ _ := by rw [← hcard]; exact hGcard
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
