-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_image_mem_sup_604937a88890
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:40.39789+00:00
-- url     : https://prove2.me/submissions/e73851ce-57ec-46c8-afe5-c90c6e123492

import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MemSupIsotropicOfDualPairing
import Theorems.hex_c6.hex_7e.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_Lsub_iff_sup_and_orth_9a41eeda25dd
import Theorems.hex_b1.hex_cd.Thm_P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_isotropic_f07d4a763508
import Theorems.hex_27.hex_2f.Thm_P2M_Formalism_MainNotions_BridgeLemma__inner_z_orth_embedding_eq_zero_913ea85c97db
import Theorems.hex_ac.hex_0d.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_mem_sub_99093b34127c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u) (Λ : LatV D)
include he hz
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {x : (D.sp.X 0).V} :
    x ∈ L0X D Λ (lf D F0) ↔ D.sp.iXY 0 x ∈ Λ ⊔ toO (hS D) (Xsp (lf D F0)) := by
  rw [mem_orthLattice_iff_mem_sub]
  constructor
  · intro h
    exact ((mem_Lsub_iff_sup_and_orth F0 Λ).1 h.1).1
  · intro h
    exact ⟨(mem_Lsub_iff_sup_and_orth F0 Λ).2 ⟨h, orth_embedding_mem_orth_isotropic F0 he hz x⟩, inner_z_orth_embedding_eq_zero F0 he hz x⟩
end Formalism.MainNotions.BridgeLemma₂
