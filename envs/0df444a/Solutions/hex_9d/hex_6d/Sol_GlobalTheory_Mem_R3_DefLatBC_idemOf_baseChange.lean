-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DefLatBC.idemOf_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:05:01.120509+00:00
-- url     : https://prove2.me/submissions/c8362a1a-f8b3-44ed-a7eb-5108ede7c3e2

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_2c.hex_f5.Thm_GlobalTheory_Mem_R3_DefLatBC_gaMat_sum
import Theorems.hex_37.hex_03.Thm_GlobalTheory_Mem_R3_DefLatBC_chiIdem_baseChange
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
variable {K K' : Type} [Field K] [NumberField K] [StarRing K] [Field K'] [NumberField K'] [StarRing K']
  {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] {Pl0 Pl0' : Type}
variable (φ : K →+* K') (e : G ≃* G') (S : CSD K) (r : Representation K G S.Forms) (S' : CSD K') (r' : Representation K' G' S'.Forms)
  (C : Matrix (Fin S'.dim) (Fin S.dim) K') (hact : ∀ g : G, S'.actMat r' (e g) * C = C * (S.actMat r g).map φ)
include hact
namespace GlobalTheory.Mem.R3.DefLatBC
theorem _root_.solution (X : Finset (G → K)) (X' : Finset (G' → K'))
    (hX : ∀ χ' : G' → K', χ' ∈ X' ↔ ∃ χ ∈ X, χ' = fun g => φ (χ (e.symm g))) :
    S'.gaMat r' (idemOf X') * C = C * (S.gaMat r (idemOf X)).map φ := by
  unfold idemOf
  have h : (∑ χ ∈ X, S.gaMat r (chiIdem χ)).map φ = ∑ χ ∈ X, (S.gaMat r (chiIdem χ)).map φ := by
    ext a b
    simp [Matrix.sum_apply]
  rw [gaMat_sum, gaMat_sum, h, Matrix.sum_mul, Matrix.mul_sum]
  symm
  refine Finset.sum_bij (fun χ _ => fun g => φ (χ (e.symm g))) (fun χ hχ => (hX _).2 ⟨χ, hχ, rfl⟩) ?_ ?_ ?_
  · intro χ _ χ2 _ h
    funext g
    have := congrFun h (e g)
    exact φ.injective (by simpa using this)
  · intro χ' h
    obtain ⟨χ, hχ, rfl⟩ := (hX _).1 h
    exact ⟨χ, hχ, rfl⟩
  · intro χ _
    exact (chiIdem_baseChange φ e S r S' r' C hact χ).symm
end GlobalTheory.Mem.R3.DefLatBC
