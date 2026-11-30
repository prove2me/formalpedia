-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjGauge.hInt_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:55:58.820982+00:00
-- url     : https://prove2.me/submissions/917da905-53df-4075-87ac-814683110ef0

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Theorems.hex_85.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_inV_pt
import Theorems.hex_8d.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_rc_cv
import Theorems.hex_8b.hex_aa.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_pw_cv
import Theorems.hex_8c.hex_2a.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_log_rel
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_1b.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_of_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfConjGauge
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.SelfConjGauge
theorem _root_.solution [CharZero C] (V : VF C) (X : RawChart C d I κ) (hBi : BiInt X V) (ζ : C) (hζ : ζ ^ V.l = 1)
    (n : ℕ) (hn : 0 < n) (γ δ c : κ → PowerSeries C) (hγ : IsCv V γ) (hδ : IsCv V δ) (hc : IsCv V c)
    (hN : NormRel X V.l n ζ γ δ) :
    IntS V (Formalism.IncomingBounds.mvExp (∑ k ∈ Finset.range V.l, HH X (rc (ζ ^ k) γ) c - HH X (pw n δ) c)) ∧
      IntS V (Formalism.IncomingBounds.mvExp (∑ k ∈ Finset.range V.l, HH X c (rc (ζ ^ k) γ) - HH X c (pw n δ))) := by
  have hζint : V.Ge 0 ζ := V.ge_of_pow_eq_one V.l_prime.ne_zero hζ
  have hrc : ∀ k, IsCv V (rc (ζ ^ k) γ) := fun k => rc_cv (hζint.pow k) hγ
  have hpw : IsCv V (pw n δ) := pw_cv hn hδ
  have pt : ∀ (j : Fin 2) (x : κ → PowerSeries C), IsCv V x → IsPt V (fun i => inV j (x i)) :=
    fun j x hx i => inV_pt j (hx i).1 (hx i).2
  refine ⟨?_, ?_⟩
  · exact (hBi (Fin 2) V.l (fun k i => inV 0 (rc (ζ ^ k) γ i)) (fun i => inV 0 (pw n δ i))
      (fun i => inV 1 (c i)) (fun k => pt 0 _ (hrc k)) (pt 0 _ hpw) (pt 1 _ hc)
      (log_rel X 0 hn (fun i => (hγ i).1) (fun i => (hδ i).1) hN)).1
  · exact (hBi (Fin 2) V.l (fun k i => inV 1 (rc (ζ ^ k) γ i)) (fun i => inV 1 (pw n δ i))
      (fun i => inV 0 (c i)) (fun k => pt 1 _ (hrc k)) (pt 1 _ hpw) (pt 0 _ hc)
      (log_rel X 1 hn (fun i => (hγ i).1) (fun i => (hδ i).1) hN)).2
end Formalism.L2.FormalSeriesBounds.SelfConjGauge
