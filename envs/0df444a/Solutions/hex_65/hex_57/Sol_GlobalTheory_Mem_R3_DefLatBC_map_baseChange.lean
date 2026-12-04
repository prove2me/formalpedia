-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DefLatBC.map_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:28:12.878733+00:00
-- url     : https://prove2.me/submissions/49c4947f-0473-416a-922b-a4ec802d0459

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_91.hex_6a.Thm_P2M_GlobalTheory_Mem_R3_DefLatBC_map_mulVec__91d1a2415451
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K']
namespace GlobalTheory.Mem.R3.DefLatBC
theorem _root_.solution (φ : K →+* K') {R R' : Type} [CommRing R] [CommRing R'] [Algebra R K] [Algebra R' K']
    {n n' d d' : ℕ} (C : Matrix (Fin n') (Fin n) K') (A : Matrix (Fin d') (Fin d) K')
    (L : Matrix (Fin d) (Fin n) K) (L' : Matrix (Fin d') (Fin n') K') (hL : L' * C = A * L.map φ)
    (N : Submodule R (Fin n → K)) :
    (Submodule.span R' ((fun x : Fin n → K => C *ᵥ (fun k => φ (x k))) '' (N : Set (Fin n → K)))).map
        ((Matrix.mulVecLin L').restrictScalars R') =
      Submodule.span R' ((fun x : Fin d → K => A *ᵥ (fun k => φ (x k))) ''
        (N.map ((Matrix.mulVecLin L).restrictScalars R) : Set (Fin d → K))) := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 2
  funext x
  simp only [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_mulVec, hL, ← Matrix.mulVec_mulVec, map_mulVec']
end GlobalTheory.Mem.R3.DefLatBC
