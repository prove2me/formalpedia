-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DefLatBC.comap_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:26:32.534924+00:00
-- url     : https://prove2.me/submissions/78843dfe-ab71-43ba-a4f2-70793de28e15

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_91.hex_6a.Thm_P2M_GlobalTheory_Mem_R3_DefLatBC_map_mulVec__91d1a2415451
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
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
    {m : ℕ} (b : Fin m → R') (F : Fin m → K' →+ K) (hF : ∀ i a x, F i (φ a * x) = a * F i x)
    (hI : ∀ i (a : R'), ∃ r : R, F i (algebraMap R' K' a) = algebraMap R K r)
    (hb : ∀ x, x = ∑ i, algebraMap R' K' (b i) * φ (F i x))
    {n n' d d' : ℕ} (C : Matrix (Fin n') (Fin n) K') (hC : Function.Injective C.mulVec)
    (A : Matrix (Fin d') (Fin d) K') (hA : Function.Surjective A.mulVec)
    (E : Matrix (Fin n) (Fin d) K) (E' : Matrix (Fin n') (Fin d') K') (hE : E' * A = C * E.map φ)
    (N : Submodule R (Fin n → K)) (N' : Submodule R' (Fin n' → K'))
    (hN : N' = Submodule.span R' ((fun x : Fin n → K => C *ᵥ (fun k => φ (x k))) '' (N : Set (Fin n → K))))
    (M : Submodule R (Fin d → K)) (M' : Submodule R' (Fin d' → K'))
    (hM : ∀ x, x ∈ M ↔ E *ᵥ x ∈ N) (hM' : ∀ x, x ∈ M' ↔ E' *ᵥ x ∈ N') :
    M' = Submodule.span R' ((fun x : Fin d → K => A *ᵥ (fun k => φ (x k))) '' (M : Set (Fin d → K))) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨z, rfl⟩ := hA y
    rw [hM', Matrix.mulVec_mulVec, hE, ← Matrix.mulVec_mulVec, hN] at hy
    have key : ∀ w ∈ Submodule.span R' ((fun x : Fin n → K => C *ᵥ (fun k => φ (x k))) '' (N : Set (Fin n → K))),
        ∃ u, w = C *ᵥ u ∧ ∀ (a : R') i, (fun k => F i (algebraMap R' K' a * u k)) ∈ N := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨x, hx, rfl⟩ := hw
        refine ⟨_, rfl, fun a i => ?_⟩
        obtain ⟨r, hr⟩ := hI i a
        have : (fun k => F i (algebraMap R' K' a * φ (x k))) = r • x := by
          funext k
          rw [mul_comm, hF, hr, Pi.smul_apply, Algebra.smul_def, mul_comm]
        rw [this]
        exact N.smul_mem r hx
      | zero => exact ⟨0, by simp, fun a i => by
          simp only [Pi.zero_apply, mul_zero, map_zero]; exact N.zero_mem⟩
      | add w w' _ _ h h' =>
        obtain ⟨u, rfl, hu⟩ := h
        obtain ⟨u', rfl, hu'⟩ := h'
        refine ⟨u + u', (Matrix.mulVec_add _ _ _).symm, fun a i => ?_⟩
        have := N.add_mem (hu a i) (hu' a i)
        convert this using 1
        funext k
        simp [mul_add]
      | smul c w _ h =>
        obtain ⟨u, rfl, hu⟩ := h
        refine ⟨c • u, (Matrix.mulVec_smul _ _ _).symm, fun a i => ?_⟩
        have := hu (a * c) i
        convert this using 3 with k
        simp [Algebra.smul_def, mul_assoc]
    obtain ⟨u, hu, hu'⟩ := key _ hy
    have hu2 := hC hu
    have hz : z = ∑ i, b i • (fun k => φ (F i (z k))) := by
      funext k
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Algebra.smul_def]
      exact hb (z k)
    rw [hz, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Matrix.mulVec_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun k => F i (z k), ?_, rfl⟩)
    rw [SetLike.mem_coe, hM]
    have := hu' 1 i
    convert this using 1
    funext k
    rw [← hu2, map_one, one_mul]
    simp only [Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply, hF]
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, hM', Matrix.mulVec_mulVec, hE, ← Matrix.mulVec_mulVec, map_mulVec', hN]
    exact Submodule.subset_span ⟨_, (hM x).1 hx, rfl⟩
end GlobalTheory.Mem.R3.DefLatBC
