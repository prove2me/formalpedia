-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ker_dn_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:53:58.593912+00:00
-- url     : https://prove2.me/submissions/83dce3ba-29b4-403b-ae29-625fcd4f5b0a

import Definitions.hex_a5.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralSpanCoordinates
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Definitions.hex_24.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CoupledSumOfEntries
import Theorems.hex_e9.hex_07.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_kernel_eq_theta
import Theorems.hex_5d.hex_33.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cC_ne
import Theorems.hex_f7.hex_2e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_countG
import Theorems.hex_48.hex_cb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_hk_latTup_update
import Theorems.hex_40.hex_20.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_integral_span_coordinates
import Theorems.hex_7e.hex_89.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_kernel_nsmul
import Theorems.hex_26.hex_b6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_kernel_source_identity
import Theorems.hex_44.hex_bd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_kernel_target_identity
import Theorems.hex_bf.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_EE
import Theorems.hex_c5.hex_c6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_UP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
variable {Y}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hC : CountLoc) (hp : (p : X.G.Kf) ≠ 0) {a a' : X.G.Kf} (ha : a ≠ 0) (ha' : a' ≠ 0) {v : X.Pl}
    {j : ℕ} (hTh : ThEq Y a a' v j) (La : X.Lt j) (hLa : (X.Pj j).IsLatTup La.2) (c' : X.Lv.comp (j + 1))
    (L' : (X.Pj (j + 1)).Tup) (hL' : (X.Pj (j + 1)).IsLatTup L') (i : ℕ) (G : (X.Pj j).Xsp) :
    ∑ L1 ∈ EE (X.Pj (j + 1)) (X.vJ (j + 1) v) i (L' (X.vJ (j + 1) v)),
        Y.ker j La (c', Function.update L' (X.vJ (j + 1) v) L1) G =
      cA X a' v j i • ∑ l ∈ range (i + 1), (nC X v i l : X.G.Kf) •
        ∑ A1 ∈ UP (X.Pj j) (X.vJ j v) (i - l) (La.2 (X.vJ j v)),
          (cC X a v j (i - l))⁻¹ • Y.ker j (La.1, Function.update La.2 (X.vJ j v) A1) (c', L') G := by
  have e1 : ∀ L1 ∈ EE (X.Pj (j + 1)) (X.vJ (j + 1) v) i (L' (X.vJ (j + 1) v)),
      Y.ker j La (c', Function.update L' (X.vJ (j + 1) v) L1) G =
        cA X a' v j i • T0 Y a a' v j La (c', L') (X.ind v j La.2 (Function.update L' (X.vJ (j + 1) v) L1)) G := by
    intro L1 hL1
    have hE := (mem_EE _).1 hL1
    rw [kernel_eq_theta hTh La _ hLa (hk_latTup_update _ hL' _ L1 hE.1)]
    exact kernel_target_identity Y hp a a' ha' v j La c' L' i L1 hE _ G
  rw [Finset.sum_congr rfl e1, ← Finset.smul_sum, ← integral_span_coordinates, countG X hC v j i La.2 L' hLa hL', integral_span_coordinates]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [kernel_nsmul, integral_span_coordinates]
  congr 1
  refine Finset.sum_congr rfl fun A1 hA1 => ?_
  have hE := (mem_UP _).1 hA1
  rw [kernel_eq_theta hTh (La.1, Function.update La.2 (X.vJ j v) A1) (c', L') (hk_latTup_update _ hLa _ A1 hE.2.1) hL']
  have := kernel_source_identity Y hp a a' ha v j La (c', L') (i - l) A1 hE
    (X.ind v j (Function.update La.2 (X.vJ j v) A1) L') G
  rw [this, smul_smul, inv_mul_cancel₀ (cC_ne hp ha v j (i - l)), one_smul]
end Formalism.MainNotions.FormalGroupSystem.Pf
