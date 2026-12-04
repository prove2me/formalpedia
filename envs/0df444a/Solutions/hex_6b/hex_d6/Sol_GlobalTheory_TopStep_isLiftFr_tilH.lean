-- Prove2me | solution 1 for GlobalTheory.TopStep.isLiftFr_tilH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:50:44.272027+00:00
-- url     : https://prove2.me/submissions/69a931d6-1658-43aa-b27b-730cd63fd967

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_39.hex_94.Thm_Formalism_L2_Col_DecoSet_til_val
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {N : ℕ} (hN : N = n + 1)
namespace GlobalTheory.TopStep
theorem _root_.solution (d : DecoSet E n ∅ SG) {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
    (w : SG) {f : Sp E n ≃ₗ[E] Sp E n} (hf : IsLiftFr d.1 w f) (t : Eˣ) (ht : (t : E) = (pi : E)) :
    IsLiftFr (DecoSet.tilH (ST := ST) hN pi d).1 w (sumE hN f t) := by
  classical
  subst hN
  have e : (DecoSet.tilH (ST := ST) rfl pi d).1 = d.1.til pi := DecoSet.til_val d hT hG
  rw [e]
  have i1 : ∀ x, initL E n (sumE rfl f t x) = f (prH E rfl x) := prH_sumE rfl f t
  have i2 : ∀ x, sumE rfl f t x (Fin.last n) = t * x (Fin.last n) := sumE_last rfl f t
  have h1 : ∀ x, sumE rfl f t x ∈ localization₂ w.1.asIdeal (tilN d.1.N) ↔ x ∈ stdAt E (n + 1) w.1 := fun x => by
    rw [mem_localization_tilN, mem_stdAt_succ rfl, i1, i2]
    refine and_congr (hf.1 _) ⟨fun h => ?_, fun h => ?_⟩
    · have := h.div_of_notMem (hG w)
      rwa [show algebraMap (𝓞 E) E pi = t from ht.symm, mul_div_cancel_left₀ _ t.ne_zero] at this
    · rw [ht]
      exact (IntAt.coe _ pi).mul h
  refine ⟨h1, fun x hx => ?_⟩
  show (if sumE rfl f t x ∈ localization₂ w.1.asIdeal (tilN d.1.N) then _ else _) = _
  rw [if_pos ((h1 x).2 hx), i1, i2, hf.2 _ ((mem_stdAt_succ rfl).1 hx).1, show algebraMap (𝓞 E) E pi = t from ht.symm,
    mul_div_cancel_left₀ _ t.ne_zero]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl
end GlobalTheory.TopStep
