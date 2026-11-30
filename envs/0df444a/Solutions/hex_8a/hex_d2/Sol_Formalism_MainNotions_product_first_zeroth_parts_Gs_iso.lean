-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.Gs_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:49:29.255008+00:00
-- url     : https://prove2.me/submissions/75076fdf-f410-4b71-9c91-13502f79bb25

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_5d.hex_e4.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_dia_adjoint
import Theorems.hex_9a.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_mem_MramI
import Theorems.hex_ec.hex_ee.Thm_Formalism_MainNotions_product_first_zeroth_parts_Gs_apply
import Theorems.hex_e4.hex_7b.Thm_Formalism_MainNotions_product_first_zeroth_parts_GsD_apply
import Theorems.hex_08.hex_34.Thm_Formalism_MainNotions_product_first_zeroth_parts_GsD_Gs
import Theorems.hex_92.hex_de.Thm_Formalism_MainNotions_product_first_zeroth_parts_ipC_sum_left
import Theorems.hex_53.hex_09.Thm_Formalism_MainNotions_product_first_zeroth_parts_ipC_sum_right
import Theorems.hex_bf.hex_d4.Thm_Formalism_MainNotions_product_first_zeroth_parts_ipC_smul_right
import Theorems.hex_49.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_Gs_ram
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
variable (hF : FiSt D u) (hM : DiaMul D u) (hX : CrossDia D u) (hU : UnfAll D u)
include hF hM hX hU
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {i : ℕ} (hi : i ≤ D.R.m) (v) {φ ψ : Fn D u i} (hφ : φ ∈ MramI D u i) (hψ : ψ ∈ MramI D u i) :
    (D.fm u).ipC i (Gs D u i v φ) (Gs D u i v ψ) = ((D.mem u).A.T : ℂ) * (D.fm u).ipC i φ ψ := by
  obtain ⟨H⟩ := hU i hi v
  have hβ := Gs_ram hF hM hX hU hi v hψ
  have hφF := (mem_MramI.mp hφ).1
  have hβF := (mem_MramI.mp hβ).1
  calc (D.fm u).ipC i (Gs D u i v φ) (Gs D u i v ψ)
      = ∑ a : ((D.mem u).A.Fv v)ˣ, (D.mem u).A.psiT v (-(a : (D.mem u).A.Fv v)) *
          (D.fm u).ipC i φ (dia D u i v a⁻¹ (Gs D u i v ψ)) := by
        rw [Gs_apply i v φ, ipC_sum_left]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [AddChar.map_neg_eq_conj, H.dia_adjoint hφF hβF a ((hF i hi v φ hφF).2.2 a) ((hF i hi v _ hβF).2.2 a⁻¹)]
    _ = (D.fm u).ipC i φ (GsD D u i v (Gs D u i v ψ)) := by rw [GsD_apply, ipC_sum_right]
    _ = ((D.mem u).A.T : ℂ) * (D.fm u).ipC i φ ψ := by
        rw [GsD_Gs hM i hi v ψ (mem_MramI.mp hψ).1, (mem_MramI.mp hψ).2 v, sub_zero, ipC_smul_right]
end Formalism.MainNotions.product_first_zeroth_parts
