-- Prove2me | solution 1 for Formalism.L2.DIV.InertDat3.diffAt_of_mem_ixFin3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:23:38.447151+00:00
-- url     : https://prove2.me/submissions/5008bcc6-8549-4177-a9b6-5afa6c0c3189

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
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
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.InertDat3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty : Type}
  {B : BlockDat K G Pl0} (D : InertDat3 B I0 Ty) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
namespace Formalism.L2.DIV.InertDat3
theorem _root_.solution {X : Finset (G → K)} {p p' : Typ3 K Pl0 I0 Ty} (h : p ∈ D.ixFin3 X)
    (h' : p' ∈ D.ixFin3 X) (hne : p ≠ p') : D.DiffAt p p' := by
  have h1 := D.mem_resSet3_of_mem_ixFin3 h
  have h2 := D.mem_resSet3_of_mem_ixFin3 h'
  simp only [InertDat3.resSet3, Set.mem_setOf_eq] at h1 h2
  by_contra hd
  apply hne
  simp only [InertDat3.DiffAt, not_or, not_exists, not_not] at hd
  obtain ⟨hd1, hd2⟩ := hd
  refine Prod.ext (funext fun P0 => ?_) (funext fun q => ?_)
  · by_cases hP : P0 ∈ Set.range B.pl
    · obtain ⟨P, rfl⟩ := hP
      exact hd1 P
    · rw [h1.1 P0 hP, h2.1 P0 hP]
  · obtain ⟨P0, y⟩ := q
    by_cases hP : P0 ∈ Set.range D.plI
    · obtain ⟨P, rfl⟩ := hP
      exact hd2 (P, y)
    · rw [h1.2.1 P0 hP y, h2.2.1 P0 hP y]
end Formalism.L2.DIV.InertDat3
