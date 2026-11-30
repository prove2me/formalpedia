-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.serSupp_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:02.717234+00:00
-- url     : https://prove2.me/submissions/de78abbd-c50a-4f0b-84bf-99df2662f17a

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (D : D7) {V : Type} [AddCommGroup V] [Module ℂ V]
    (on : MonoidAlgebra ℂ (G0g D.nd) → Module.End ℂ V) (par : D.ntypes.Par → Submodule ℂ V)
    (lab : D.ntypes.Par → ∀ k : Fin 2, D.nd.PlG k → Polynomial (ZMod (D.host.g k))) (d : ℕ)
    (h : SerSupp D on par lab d) (σ' : D.ntypes.Par) (k : Fin 2) (v : D.nd.PlG k)
    (f : Polynomial (ZMod (D.host.g k))) (F : V) (hF : F ∈ par σ')
    (hne : on (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f)) F ≠ 0) : f = lab σ' k v := by
  obtain ⟨Pi, sp, sup, blk, hblk, hpar, hsup⟩ := h
  have key : ∃ P, (∀ k v, sup P k v = lab σ' k v * blk k v) ∧
      ∃ F' ∈ sp P, on (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f)) F' ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hne
    have hle : (⨆ P ∈ {P | ∀ k v, sup P k v = lab σ' k v * blk k v}, sp P) ≤
        LinearMap.ker (on (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f))) := by
      refine iSup₂_le fun P hP => ?_
      intro y hy
      exact LinearMap.mem_ker.mpr (hcon P hP y hy)
    exact LinearMap.mem_ker.mp (hle (hpar σ' hF))
  obtain ⟨P, hP, hex⟩ := key
  have h1 := hsup P k v f hex
  rw [hP k v] at h1
  have h2 : blk k v * (f - lab σ' k v) = 0 := by
    rw [mul_sub, mul_comm (blk k v) f, mul_comm (blk k v) (lab σ' k v), h1, sub_self]
  exact sub_eq_zero.mp ((hblk k v).1.mul_right_eq_zero_iff.mp h2)
end Formalism.MainNotions.PrimeDegreeVariant
