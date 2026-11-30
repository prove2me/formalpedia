-- Prove2me | solution 1 for Formalism.L2.Pj.appSub_hd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:37:05.385141+00:00
-- url     : https://prove2.me/submissions/c4634b68-30e6-458a-8f3c-0ffba725bfbc

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
import Theorems.hex_9d.hex_bc.Thm_P2M_Formalism_L2_Pj_hd_pow_mem__69219cff74eb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {Λ : Type*} [CommRing Λ] {σ : Type*} [DecidableEq σ] (hd : (σ →₀ ℕ) → Λ →+ Λ)
variable {hd}
namespace Formalism.L2.Pj
theorem _root_.solution (hd0 : ∀ x, hd 0 x = x)
    (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z)
    {L : Type*} [CommRing L] (ι : L →+* Λ) (F : Subring L) (I : Ideal Λ) (hL : (σ →₀ ℕ) → L → L)
    (hdι : ∀ β x, hd β (ι x) = ι (hL β x)) (hF : ∀ β, ∀ f ∈ F, hL β f ∈ F) (β : σ →₀ ℕ) {r : Λ}
    (hr : r ∈ appSub ι F I) : hd β r ∈ appSub ι F I := by
  intro n
  obtain ⟨f, hf, hfr⟩ := hr (n + Finsupp.degree β)
  refine ⟨hL β f, hF β f hf, ?_⟩
  have h := hd_pow_mem' hd0 hdm I _ hfr β
  rwa [map_sub, hdι, Nat.add_sub_cancel] at h
end Formalism.L2.Pj
