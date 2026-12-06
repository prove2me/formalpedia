-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__CD_aB_mem_one_6f77d0a1ad2d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:10:16.218773+00:00
-- url     : https://prove2.me/submissions/9e24b0a7-d3a5-4688-b4ed-61eab63abf8b

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_9f.hex_2d.Thm_P2M_PositivityTheory_LocInh__CD_aB_4824311965f2
import Theorems.hex_87.hex_56.Thm_PositivityTheory_LocInh_ainfMap_injective
import Theorems.hex_f3.hex_29.Thm_PositivityTheory_LocInh_ainfMap_surjective
import Theorems.hex_cc.hex_6d.Thm_P2M_PositivityTheory_LocInh_tiltMap__O_0d4b2c115c25
import Theorems.hex_9d.hex_83.Thm_PositivityTheory_LocInh_fil_nat
import Theorems.hex_b1.hex_98.Thm_P2M_PositivityTheory_LocInh__D_aD_c0e04afa3cc2
import Theorems.hex_92.hex_2c.Thm_GroundTheory_PAdicHodge_AInf_ker_fontaineTheta_eq_span_xi
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_56.hex_64.Thm_PositivityTheory_LocInh_frob_ainfMap_teich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (a : Ainf l) : ιCD l (Per6.aB l a) ∈ Per6.FilD l 1 ↔
    ∃ b : Ainf l, a = (∑ i ∈ Finset.range l,
      (WittVector.teichmuller l ((frobeniusEquiv (OCb l) l).symm (εO l))) ^ i) * b := by
  have hξ : Per6.ainfMap l (∑ i ∈ Finset.range l,
      (WittVector.teichmuller l ((frobeniusEquiv (OCb l) l).symm (εO l))) ^ i) =
      AInf.xi (K := ℂ_[l]) (epsilon l) := by
    have e : Per6.tiltMap l ((frobeniusEquiv (OCb l) l).symm (εO l)) =
        (frobeniusEquiv (PreTilt ↥(normInteger ℂ_[l]) l) l).symm (epsilon l) := by
      apply (frobeniusEquiv (PreTilt ↥(normInteger ℂ_[l]) l) l).injective
      rw [RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def, ← map_pow,
        frobeniusEquiv_symm_pow_p, tiltMap_εO]
    rw [map_sum, AInf.xi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, frob_ainfMap_teich, e]
  have h1 : ιCD l (Per6.aB l a) ∈ Per6.FilD l 1 ↔
      Per6.ainfMap l a ∈ Ideal.span {AInf.xi (K := ℂ_[l]) (epsilon l)} := by
    rw [ιCD_aB, ← AInf.ker_fontaineTheta_eq_span_xi untilt_epsilon
      untilt_frobeniusEquiv_symm_epsilon_ne_one, RingHom.mem_ker]
    refine (fil_nat (Per6.aD l a) 1).trans ?_
    rw [pow_one, RingHom.mem_ker, θD_aD]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  rw [h1, Ideal.mem_span_singleton, ← hξ]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := ainfMap_surjective c
    exact ⟨b, ainfMap_injective (hc.trans (map_mul _ _ _).symm)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨Per6.ainfMap l b, map_mul _ _ _⟩
end PositivityTheory.LocInh
