-- Prove2me | solution 1 for Formalism.L2.Col.owedS_inj_Pbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:39:51.327942+00:00
-- url     : https://prove2.me/submissions/05bffcd9-6cb5-4d17-9071-4f29a5de7b91

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_b9.hex_d5.Thm_Formalism_L2_Col_owedS_exists_int
import Theorems.hex_d2.hex_a4.Thm_Formalism_L2_Col_owedS_ringHom_eq
import Theorems.hex_fd.hex_d6.Thm_Formalism_L2_Col_owedS_emb_of_embO
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) {τ τ' : X.Tau}
    (h : pullW τ w = pullW τ' w) (hP : conjPrime₂ (pullW τ w) ∈ Pr.vT u) : τ = τ' := by
  apply owedS_emb_of_embO hX
  obtain ⟨h1, h2⟩ := T_unif hX hPr u ⟨conjPrime₂ (pullW τ w), hP⟩
  have hc : Nat.card (𝓞 X.E ⧸ (conjPrime₂ (pullW τ w)).asIdeal) = Pr.T u := by
    rw [← hPr.vT_norm u _ hP, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have := (conjPrime₂ (pullW τ w)).isPrime
  have key := owedS_ringHom_eq ((X.embO τ).comp (cO X.E)) ((X.embO τ').comp (cO X.E)) w.asIdeal w.isPrime.ne_top
    (conjPrime₂ (pullW τ w)).asIdeal (conjPrime₂ (pullW τ w)).ne_bot
    (fun x hx => hx) (fun x hx => by rw [h] at hx; exact hx) (Pr.T u) h1 h2
    (owedS_exists_int _ (hPr.T_prime u) hc)
  ext1 x
  have := DFunLike.congr_fun key (cO X.E x)
  simpa only [RingHom.comp_apply, cO_cO] using this
end Formalism.L2.Col
