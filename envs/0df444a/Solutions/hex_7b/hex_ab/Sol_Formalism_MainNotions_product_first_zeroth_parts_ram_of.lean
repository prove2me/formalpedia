-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.ram_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:26:47.96407+00:00
-- url     : https://prove2.me/submissions/879e6317-ccf8-4826-b0e5-759f65984b36

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_82.hex_70.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_trp_ram
import Theorems.hex_e2.hex_b9.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_DU_ram
import Theorems.hex_97.hex_af.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_UD_ram
import Theorems.hex_13.hex_2b.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_Nm_U
import Theorems.hex_d3.hex_fd.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_Nm_D
import Theorems.hex_9a.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_mem_MramI
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (hF : FiSt D u) (hM : DiaMul D u) (hX : CrossDia D u) (hU : UnfAll D u) :
    ∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ MramI D u i,
      Uop D u i v φ ∈ MramI D u i ∧ Dop D u i v φ ∈ MramI D u i ∧
      (∀ a, dia D u i v a φ ∈ MramI D u i) ∧ trp D u i v φ = 0 ∧
      Dop D u i v (Uop D u i v φ) = ((D.mem u).A.T : ℂ) ^ (D.R.N i - 1) • φ ∧
      Uop D u i v (Dop D u i v φ) = ((D.mem u).A.T : ℂ) ^ (D.R.N i - 1) • φ := by
  intro i hi v φ hφ
  obtain ⟨hφF, hφN⟩ := mem_MramI.mp hφ
  obtain ⟨H⟩ := hU i hi v
  obtain ⟨hUF, hDF, hdF⟩ := hF i hi v φ hφF
  refine ⟨mem_MramI.mpr ⟨hUF, fun v' => ?_⟩, mem_MramI.mpr ⟨hDF, fun v' => ?_⟩,
    fun a => mem_MramI.mpr ⟨hdF a, fun v' => ?_⟩, H.trp_ram hφF (hφN v) hUF, H.DU_ram hφF (hφN v) hUF,
    H.UD_ram hφF (hφN v) hDF⟩
  · by_cases h : v = v'
    · subst h; exact H.Nm_U hφF (hφN v) hUF
    · have : Nm D u i v' (Uop D u i v φ) = Uop D u i v (Nm D u i v' φ) := by
        unfold Nm; rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl (fun a _ => (hX i hi v v' h φ hφF a).1)
      rw [this, hφN v', map_zero]
  · by_cases h : v = v'
    · subst h; exact H.Nm_D hφF (hφN v) hDF
    · have : Nm D u i v' (Dop D u i v φ) = Dop D u i v (Nm D u i v' φ) := by
        unfold Nm; rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl (fun a _ => (hX i hi v v' h φ hφF a).2.1)
      rw [this, hφN v', map_zero]
  · by_cases h : v = v'
    · subst h
      have h0 := hφN v
      unfold Nm at h0 ⊢
      rw [LinearMap.sum_apply] at h0 ⊢
      calc ∑ b, dia D u i v b (dia D u i v a φ) = ∑ b, dia D u i v (b * a) φ :=
            Finset.sum_congr rfl (fun b _ => ((hM i hi v φ hφF).2 b a).symm)
        _ = ∑ b, dia D u i v b φ := Fintype.sum_equiv (Equiv.mulRight a) _ _ (fun b => rfl)
        _ = 0 := h0
    · have : Nm D u i v' (dia D u i v a φ) = dia D u i v a (Nm D u i v' φ) := by
        unfold Nm; rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl (fun b _ => (hX i hi v v' h φ hφF b).2.2 a)
      rw [this, hφN v', map_zero]
end Formalism.MainNotions.product_first_zeroth_parts
