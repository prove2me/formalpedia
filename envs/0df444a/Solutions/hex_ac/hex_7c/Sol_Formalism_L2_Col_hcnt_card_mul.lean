-- Prove2me | solution 1 for Formalism.L2.Col.hcnt_card_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:56.54465+00:00
-- url     : https://prove2.me/submissions/11f3d579-c47b-414b-8333-3848d5161fd3

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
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
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) (hi : i ≤ finrank K V) :
    Nat.card {U : Submodule K V // finrank K U = i} *
        ∏ j : Fin i, (Fintype.card K ^ i - Fintype.card K ^ (j : ℕ)) =
      ∏ j : Fin i, (Fintype.card K ^ finrank K V - Fintype.card K ^ (j : ℕ)) := by
  classical
  haveI : Finite (Submodule K V) :=
    Finite.of_injective (fun U : Submodule K V => (U : Set V)) SetLike.coe_injective
  haveI : Fintype {U : Submodule K V // finrank K U = i} := Fintype.ofFinite _
  let f : {s : Fin i → V // LinearIndependent K s} → {U : Submodule K V // finrank K U = i} :=
    fun s => ⟨Submodule.span K (Set.range s.1), by rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩
  have hfib : ∀ U : {U : Submodule K V // finrank K U = i},
      Nat.card {s // f s = U} = ∏ j : Fin i, (Fintype.card K ^ i - Fintype.card K ^ (j : ℕ)) := by
    intro U
    have e1 : {s // f s = U} ≃ {t : Fin i → U.1 // LinearIndependent K t} :=
      (Equiv.subtypeEquivRight (fun s => by simp only [f, Subtype.ext_iff])).trans (hcntFibre i U.1 U.2)
    rw [Nat.card_congr e1, card_linearIndependent (by rw [U.2]), U.2]
  rw [← card_linearIndependent hi, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    Finset.sum_congr rfl (fun U _ => hfib U), Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]
end Formalism.L2.Col
