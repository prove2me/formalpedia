-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.JC.isNilpotent_aeval_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:51:09.401146+00:00
-- url     : https://prove2.me/submissions/89302fab-ff06-4f4d-9468-7c1f96b38d8c

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_e7.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CharpolyNilpotence_IsNilpotentAevalCharpoly
import Theorems.hex_1d.hex_44.Thm_PositivityTheory_RgUd_T_Desc_JC_isNilpotent_of_trace_pow
import Theorems.hex_ae.hex_bb.Thm_PositivityTheory_RgUd_T_Desc_JC_trace_aeval_eq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix Polynomial
namespace PositivityTheory.RgUd.T.Desc.JC
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] {n : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem trace_aeval_eq_of_pZ_eq {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
    {x x₀ : Matrix (Fin n) (Fin n) k} (h : pZ Z x = pZ Z x₀) (p : k[X]) :
    trace (aeval x p) = trace (aeval x₀ p) := by
  have hM : (x.charpoly * x₀.charpoly).Monic := (charpoly_monic x).mul (charpoly_monic x₀)
  have hdeg : (x.charpoly * x₀.charpoly).natDegree = 2 * n := by
    rw [(charpoly_monic x).natDegree_mul (charpoly_monic x₀), charpoly_natDegree_eq_dim,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
    ring
  have hx : aeval x (x.charpoly * x₀.charpoly) = 0 := by
    rw [map_mul, aeval_self_charpoly, zero_mul]
  have hx0 : aeval x₀ (x.charpoly * x₀.charpoly) = 0 := by
    rw [map_mul, aeval_self_charpoly, mul_zero]
  rw [← aeval_modByMonic_eq_self_of_root hx, ← aeval_modByMonic_eq_self_of_root hx0]
  exact trace_aeval_eq h _ ((natDegree_modByMonic_le p hM).trans hdeg.le)
end PositivityTheory.RgUd.T.Desc.JC
end
end

set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.JC
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] {n : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Desc.JC
theorem _root_.solution [CharZero k] {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
    {x x₀ : Matrix (Fin n) (Fin n) k} (h : pZ Z x = pZ Z x₀) : IsNilpotent (aeval x x₀.charpoly) := by
  apply isNilpotent_of_trace_pow
  intro m hm
  rw [← map_pow, trace_aeval_eq_of_pZ_eq h, map_pow, aeval_self_charpoly, zero_pow (by omega),
    Matrix.trace_zero]
end PositivityTheory.RgUd.T.Desc.JC
