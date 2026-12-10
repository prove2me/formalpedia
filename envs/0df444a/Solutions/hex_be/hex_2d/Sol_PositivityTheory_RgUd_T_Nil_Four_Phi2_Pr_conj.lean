-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.Phi2.Pr_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:15:02.885745+00:00
-- url     : https://prove2.me/submissions/265bd34b-b3bb-4d5a-bf52-4ca806bf4a05

import Definitions.hex_b9.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_EInjective
import Definitions.hex_83.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_ContinuousQZ
import Definitions.hex_ed.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceNilpotentConeProjection
import Theorems.hex_e6.hex_d5.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_inv_mem_Gz
import Theorems.hex_08.hex_e1.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_conj_mem_nilpotent_cone
import Theorems.hex_f4.hex_f8.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_tr_conj
import Theorems.hex_f2.hex_95.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_Pr_unique
import Theorems.hex_4c.hex_c0.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_trace_nilpotent_cone_projection
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_84.hex_f4.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_E_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_84.hex_90.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_E_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Phi2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
variable (hZ : CR Z) (h : Hyp Z)
include hZ h
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Nil.Four.Phi2
theorem _root_.solution {g : GL (Fin n) k} (hg : g ∈ Gz Z) (x : Matrix (Fin n) (Fin n) k) :
    Pr Z (g.val * x * g⁻¹.val) = g.val * Pr Z x * g⁻¹.val := by
  have hPx : Pr Z x ∈ B0 Z := E_mem Z _
  refine (Pr_unique hZ h (conj_mem_nilpotent_cone hg hPx) ?_).symm
  funext j
  show trace (ee Z j * (g.val * Pr Z x * g⁻¹.val)) = trace (ee Z j * (g.val * x * g⁻¹.val))
  rw [tr_conj, tr_conj]
  have hee : ee Z j ∈ B0 Z := ((bas Z) j).2
  have hm := conj_mem_nilpotent_cone (inv_mem_Gz hg) hee
  rw [inv_inv] at hm
  exact (trace_nilpotent_cone_projection hZ h hm x).symm
end PositivityTheory.RgUd.T.Nil.Four.Phi2
