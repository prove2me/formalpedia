-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Comb.restrict_succ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:18:42.955963+00:00
-- url     : https://prove2.me/submissions/6c29b598-bd1b-4068-b230-4ab14996faf6

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Theorems.hex_a3.hex_88.Thm_GlobalTheory_CompanionTheory_GE_Comb_map_inj
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_CompanionTheory_GE_Comb_map_restrict
import Theorems.hex_4b.hex_01.Thm_GlobalTheory_CompanionTheory_GE_Comb_modular
import Theorems.hex_00.hex_70.Thm_GlobalTheory_CompanionTheory_GE_Comb_powSub_anti
import Theorems.hex_eb.hex_5d.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_inf
import Theorems.hex_f9.hex_93.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_pow
import Theorems.hex_a6.hex_16.Thm_GlobalTheory_CompanionTheory_GE_Comb_sys_anti
import Theorems.hex_0e.hex_c6.Thm_GlobalTheory_CompanionTheory_GE_Comb_sys_iter
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_CompanionTheory_GE_Comb_sys_le
import Theorems.hex_68.hex_f5.Thm_GlobalTheory_CompanionTheory_GE_powSub_succ_le
import Theorems.hex_d6.hex_b6.Thm_P2M_GlobalTheory_CompanionTheory_GE_Comb_map_sup__a0755a84a7e8
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
theorem solution (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) {D : Subobject E} (hD : QC D)
    {c k : ℕ} (hc : ∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1))
    (ar : ∀ n, D ⊓ powSub I E (n + k) ≤ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) n))
    (e : ℕ) :
    restrictSys I D S k e = restrictSys I D S k (e + 1) ⊔ powSub I (D : X.Modules) (e + 1) := by
  apply map_inj D
  rw [map_sup', map_restrict, map_restrict]
  have hQ : (Subobject.map D.arrow).obj (powSub I (D : X.Modules) (e + 1 + 1)) ≤
      (Subobject.map D.arrow).obj (powSub I (D : X.Modules) (e + 1)) :=
    (Subobject.map D.arrow).monotone (powSub_succ_le I _ _)
  have hs : e + 1 + k = e + k + 1 := by omega
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    set W := D ⊓ S (e + k + 1) with hW
    have hWq : QC W := qc_inf hE hD (hS.qcoh _)
    have h1 : S (e + k) ≤ W ⊔ powSub I E (e + k + 1) := by
      refine (sys_iter hS (e + k) (1 + c)).trans (sup_le ?_ le_sup_right)
      rw [← add_assoc]
      refine (sys_le hS hE hD hc (e + k + 1)).trans (sup_le le_sup_left ?_)
      exact (powSub_anti I E (by omega)).trans le_sup_right
    have h2 : D ⊓ S (e + k) ≤ (W ⊔ powSub I E (e + k + 1)) ⊓ D :=
      le_inf (inf_le_right.trans h1) inf_le_left
    refine h2.trans ((modular hE hWq (qc_pow I hE _) inf_le_left).trans (sup_le ?_ ?_))
    · rw [hs]
      exact le_sup_left.trans le_sup_left
    · refine le_trans ?_ le_sup_right
      rw [inf_comm, ← hs]
      exact ar (e + 1)
  · rw [hs]
    refine sup_le (sup_le (le_inf inf_le_left ?_ |>.trans le_sup_left) (hQ.trans le_sup_right)) le_sup_right
    exact inf_le_right.trans (sys_anti hS (by omega))
