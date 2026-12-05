-- Prove2me | solution 1 for Formalism.IndefR.Fin.placeLatDual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:35:41.77554+00:00
-- url     : https://prove2.me/submissions/f1d01097-77d1-469f-92ca-1afbda0d4f50

import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatOAnnIffOf
import Definitions.hex_9d.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDual
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Definitions.hex_0e.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDual
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Theorems.hex_5e.hex_50.Thm_Formalism_IndefR_Fin_PDA_globalDual
import Theorems.hex_d2.hex_2a.Thm_Formalism_IndefR_Fin_intAf_mul
import Theorems.hex_37.hex_8f.Thm_Formalism_IndefR_Fin_latO_ann_iff_of
import Theorems.hex_9e.hex_95.Thm_Formalism_IndefR_Fin_latO_isCompact
import Theorems.hex_36.hex_eb.Thm_Formalism_IndefR_Fin_latO_isOpen
import Theorems.hex_88.hex_3f.Thm_Formalism_IndefR_Fin_latO_smul_mem
import Theorems.hex_f9.hex_7d.Thm_Formalism_IndefR_Fin_lsdE_nsmul
import Theorems.hex_a6.hex_48.Thm_Formalism_IndefR_Fin_lsd_alg_int
import Theorems.hex_79.hex_45.Thm_Formalism_IndefR_Fin_lsd_decomp
import Theorems.hex_17.hex_6e.Thm_Formalism_IndefR_Fin_lsd_int_coord
import Theorems.hex_91.hex_62.Thm_Formalism_IndefR_Fin_lsd_mem
import Theorems.hex_fa.hex_69.Thm_Formalism_IndefR_Fin_lsd_snd
import Theorems.hex_d8.hex_c2.Thm_Formalism_IndefR_Fin_placeLatDual_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 160000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Lat
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
open Formalism.IndefR.PHeisFC
theorem latO_nsmul_mem (hΛS : IsSelfDualC S ΛS) (hΛT : IsSelfDualC T ΛT) :
    ∃ N : ℕ, 0 < N ∧ ∀ Y : WO S T, (∀ i j, finPart D (Y i j) ∈ intAE D) → (∀ i j, infPart D (Y i j) = 0) →
      N • Y ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True) := by
  obtain ⟨R, hR, hmem⟩ := lsd_mem S T ΛS ΛT hΛS hΛT
  obtain ⟨r, hr, hint⟩ := lsd_int_coord (D := D)
  set x : 𝓞 D.host.F := R * r
  have hx : x ≠ 0 := mul_ne_zero hR hr
  set N : ℕ := Ideal.absNorm (Ideal.span {x})
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => hx (by
    rw [Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at h; exact h)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {x}))
  refine ⟨N, hN, fun Y hfin hinf => ?_⟩
  rw [lsd_decomp S T Y hinf, Finset.smul_sum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [Finset.smul_sum]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  rw [Finset.smul_sum]
  refine AddSubgroup.sum_mem _ fun k _ => ?_
  rw [lsdE_nsmul]
  have hNF : (N : D.host.F) = (R : D.host.F) * ((q : D.host.F) * (r : D.host.F)) := by
    have := congrArg (fun z : 𝓞 D.host.F => (z : D.host.F)) hq
    simp only [x] at this
    rw [show ((N : 𝓞 D.host.F) : D.host.F) = (N : D.host.F) from by norm_cast] at this
    rw [← this]
    push_cast
    ring
  rw [hNF, map_mul, map_mul, mul_assoc, mul_assoc]
  refine hmem i j k _ (intAf_mul (lsd_alg_int q) ?_)
  rw [lsd_snd]
  exact hint _ (hfin i j) k
end Lat
end Formalism.IndefR.Fin
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
theorem latSelfDual (D : D7) : LatSelfDual D := by
  intro ψ hψ S T ΛS ΛT hS hT
  exact ⟨latO_isCompact S T ΛS ΛT hS hT, latO_isOpen S T ΛS ΛT hS hT,
    fun a ha u hu => latO_smul_mem S T ΛS ΛT ha hu,
    fun x hx => latO_ann_iff_of hψ S T hS hT (latO_nsmul_mem S T ΛS ΛT hS hT)
      (fun γ h => PDA.globalDual S T hS hT γ h) x hx⟩
end Formalism.IndefR.Fin
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
theorem solution (D : D7) : PlaceLatDual D := by
  exact placeLatDual_of (latSelfDual D)
