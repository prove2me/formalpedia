-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DefLatBC.gram_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:40:26.506103+00:00
-- url     : https://prove2.me/submissions/c1be9488-e734-4eed-a23d-b3200bcc6f96

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_63.hex_4f.Thm_GlobalTheory_Mem_R3_DefLatBC_map_conjTranspose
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
variable {K K' : Type} [Field K] [Field K'] [StarRing K] [StarRing K']
namespace GlobalTheory.Mem.R3.DefLatBC
theorem _root_.solution (φ : K →+* K') (hφ : ∀ x : K, φ (star x) = star (φ x)) {n n' d d' : ℕ}
    (C : Matrix (Fin n') (Fin n) K') (A : Matrix (Fin d') (Fin d) K')
    (H : Matrix (Fin n) (Fin n) K) (H' : Matrix (Fin n') (Fin n') K') (hH : Cᴴ * H' * C = H.map φ)
    (E : Matrix (Fin n) (Fin d) K) (E' : Matrix (Fin n') (Fin d') K') (hE : E' * A = C * E.map φ) :
    Aᴴ * (E'ᴴ * H' * E') * A = (Eᴴ * H * E).map φ := by
  calc Aᴴ * (E'ᴴ * H' * E') * A = (E' * A)ᴴ * H' * (E' * A) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (E.map φ)ᴴ * (Cᴴ * H' * C) * E.map φ := by
        rw [hE]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hH, map_conjTranspose φ hφ, Matrix.map_mul, Matrix.map_mul]
end GlobalTheory.Mem.R3.DefLatBC
