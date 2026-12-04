-- Prove2me | solution 1 for GlobalTheory.BChain.mul_xi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:43:46.910543+00:00
-- url     : https://prove2.me/submissions/00c27885-a6d5-438b-aa4e-539d9ef54a49

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChain
import Theorems.hex_03.hex_0d.Thm_GlobalTheory_BChain_nu_dvd_xi_sub
import Theorems.hex_3e.hex_fa.Thm_GlobalTheory_BChain_theta_xi
import Theorems.hex_b2.hex_5f.Thm_GlobalTheory_BChain_theta_mu
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_18.hex_49.Thm_GlobalTheory_MemLoc_Model_theta_mu
import Theorems.hex_fa.hex_fd.Thm_GlobalTheory_MemLoc_Model_theta_xi
import Theorems.hex_6e.hex_79.Thm_ReciprocityTheory_PGsh_Ainf_theta_xi
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open WittVector Ideal
open GlobalTheory GlobalTheory.BChain
open GlobalTheory.Sandwich GlobalTheory.QLog
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable {ε : PreTilt O p}
  (hker : RingHom.ker (fontaineTheta O p) = span {xi ε})
  (hsurj : Function.Surjective (fontaineTheta O p))
  (hnzd : ∀ y : Ainf p O, y * xi ε = 0 → y = 0)
  (hsat : ∀ a : O, (p : O) * a = 0 → a = 0)
include hker hsurj hnzd hsat
namespace GlobalTheory.BChain
theorem _root_.solution (x : Ainf p O) :
    x * xi ε ∈ span {(p : Ainf p O), mu ε} ↔
      fontaineTheta O p (nu ε) ∣ fontaineTheta O p x := by
  obtain ⟨c0, hc0⟩ := nu_dvd_xi_sub ε
  have hmu := xi_mul_nu ε
  constructor
  · intro hx
    obtain ⟨c, d, hcd⟩ := mem_span_pair.1 hx
    have h1 := congrArg (fontaineTheta O p) hcd
    rw [map_add, map_mul, map_mul, map_mul, map_natCast, theta_xi hker, theta_mu hker] at h1
    have hc : fontaineTheta O p c = 0 := hsat _ (by linear_combination h1)
    rw [← RingHom.mem_ker, hker, mem_span_singleton'] at hc
    obtain ⟨c', hc'⟩ := hc
    have h2 := hnzd (x - nu ε * d - p * c') (by linear_combination -hcd - (p : Ainf p O) * hc' - d * hmu)
    have h3 := congrArg (fontaineTheta O p) hc0
    rw [map_sub, map_natCast, map_mul, theta_xi hker] at h3
    refine ⟨fontaineTheta O p d - fontaineTheta O p c0 * fontaineTheta O p c', ?_⟩
    have hx' : x = nu ε * d + p * c' := by linear_combination h2
    rw [hx', map_add, map_mul, map_mul, map_natCast]
    linear_combination (-fontaineTheta O p c') * h3
  · rintro ⟨o, ho⟩
    obtain ⟨z, rfl⟩ := hsurj o
    have h : x - nu ε * z ∈ RingHom.ker (fontaineTheta O p) := by
      rw [RingHom.mem_ker, map_sub, map_mul, ho, sub_self]
    rw [hker, mem_span_singleton'] at h
    obtain ⟨w, hw⟩ := h
    exact mem_span_pair.2 ⟨w * xi ε, z + w * c0, by
      linear_combination (-(z + w * c0)) * hmu + xi ε * hw - (w * xi ε) * hc0⟩
end GlobalTheory.BChain
