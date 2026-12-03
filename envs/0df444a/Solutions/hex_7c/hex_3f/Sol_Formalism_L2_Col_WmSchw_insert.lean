-- Prove2me | solution 1 for Formalism.L2.Col.WmSchw.insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:01:32.846778+00:00
-- url     : https://prove2.me/submissions/2203321e-f101-414b-9ebc-abfb00f95c18

import Mathlib
import Definitions.hex_d2.hex_fc.Def_Formalism_LocalToGlobal_Columns_UnipotentRightActionFunctionsW
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_d3.hex_f9.Def_Formalism_LocalToGlobal_Columns_MemWmPerp
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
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
open NumberField IsDedekindDomain Module Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {K : Type} [Field K] {a b : ℕ}
open Classical
namespace Formalism.L2.Col
namespace WmSchw
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 E))} {Φ : (Sp E a →ₗ[E] Sp E b) → K} (hΦ : WmSchw S Φ)
    (P : HeightOneSpectrum (𝓞 E)) (hP : P ∉ S) {N' : Submodule (𝓞 E) (Sp E a)} {N : Submodule (𝓞 E) (Sp E b)}
    (hN' : Submodule.IsLattice E N') (hN : Submodule.IsLattice E N) :
    WmSchw (insert P S) (fun x => open Classical in if wmIntAt P N' N x then Φ x else 0) := by
  classical
  obtain ⟨A', B', A, B, hl, hper, hsupp⟩ := hΦ
  refine ⟨fun Q => if Q = P then N' else A' Q, fun Q => if Q = P then N' else B' Q,
    fun Q => if Q = P then N else A Q, fun Q => if Q = P then N else B Q, ?_, ?_, ?_⟩
  · intro Q hQ
    by_cases e : Q = P
    · simp only [if_pos e]
      exact ⟨hN', hN, hN', hN⟩
    · simp only [if_neg e]
      exact hl Q ((Finset.mem_insert.1 hQ).resolve_left e)
  · intro x y hy
    have hyP : wmIntAt P N' N y := by simpa using hy P (Finset.mem_insert_self P S)
    have hyS : ∀ Q ∈ S, wmIntAt Q (A' Q) (A Q) y := by
      intro Q hQ
      have hne : Q ≠ P := fun e => hP (e ▸ hQ)
      simpa [hne] using hy Q (Finset.mem_insert_of_mem hQ)
    have hiff : wmIntAt P N' N (x + y) ↔ wmIntAt P N' N x := by
      constructor
      · intro h z hz
        have := Submodule.sub_mem _ (h z hz) (hyP z hz)
        simpa using this
      · intro h z hz
        rw [LinearMap.add_apply]
        exact Submodule.add_mem _ (h z hz) (hyP z hz)
    simp only [hiff, hper x y hyS]
  · intro x hx Q hQ
    by_cases hint : wmIntAt P N' N x
    · have hx' : Φ x ≠ 0 := by simpa [hint] using hx
      by_cases e : Q = P
      · simp only [if_pos e]
        exact e ▸ hint
      · simp only [if_neg e]
        exact hsupp x hx' Q ((Finset.mem_insert.1 hQ).resolve_left e)
    · exact absurd (by simp [hint]) hx
end WmSchw
end Formalism.L2.Col
