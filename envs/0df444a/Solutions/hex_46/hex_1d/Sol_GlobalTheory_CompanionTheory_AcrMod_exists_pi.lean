-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AcrMod.exists_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:08:56.123936+00:00
-- url     : https://prove2.me/submissions/54c43f66-00b6-4aa8-908d-59476811c9e8

import Mathlib
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Theorems.hex_db.hex_01.Thm_GlobalTheory_CompanionTheory_AcrMod_l_mem_pfil
import Theorems.hex_5d.hex_16.Thm_GlobalTheory_CompanionTheory_AcrMod_sharp_zero
import Theorems.hex_b4.hex_43.Thm_GlobalTheory_CompanionTheory_AcrMod_uToPQ_th
import Theorems.hex_7a.hex_cc.Thm_CrystallineSemistableComparison_PAlg_sharp_pi
import Theorems.hex_14.hex_35.Thm_CrystallineSemistableComparison_RL_sharp_cong
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_61.hex_cc.Thm_GlobalTheory_CompanionTheory_RootsLC_sharp_zero
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AcrMod
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ)
namespace GlobalTheory.CompanionTheory.AcrMod
theorem _root_.solution : ∃ π : A.A →+* A.Acr n ⧸ A.PFil n,
    (∀ a, π a = Ideal.Quotient.mk _ (A.toAcr n (WittVector.teichmuller l a))) ∧ Function.Surjective π ∧
      π A.pi = 0 ∧ (n ≠ 0 → RingHom.ker π = Ideal.span {A.pi}) := by
  let g : A.W →+* A.Acr n ⧸ A.PFil n := (Ideal.Quotient.mk _).comp (A.toAcr n)
  let π : A.A →+* A.Acr n ⧸ A.PFil n :=
    (WittVector.constantCoeff : A.W →+* A.A).liftOfSurjective A.constantCoeff_surjective ⟨g, fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ((A.mem_span_l_iff x).2 hx)
      rw [RingHom.mem_ker, map_mul, RingHom.comp_apply (Ideal.Quotient.mk _) (A.toAcr n) (l : A.W), map_natCast,
        Ideal.Quotient.eq_zero_iff_mem.2 (l_mem_pfil A n), mul_zero]⟩
  have hπ : ∀ x : A.W, π (x.coeff 0) = g x := fun x => RingHom.liftOfSurjective_comp_apply _ _ _ x
  have ht : ∀ a, π a = Ideal.Quotient.mk _ (A.toAcr n (WittVector.teichmuller l a)) := fun a => by
    have := hπ (WittVector.teichmuller l a)
    rwa [WittVector.teichmuller_coeff_zero] at this
  have hs : ∀ a, π a = A.uToPQ n (A.sharp a) := fun a => by
    rw [ht]
    exact (uToPQ_th A n _).symm
  refine ⟨π, ht, fun y => ?_, ?_, fun hn => ?_⟩
  · obtain ⟨u, rfl⟩ := (RL.uToQ A n).2.2.1 y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact ⟨x.coeff 0, (hπ x).trans (uToPQ_th A n x).symm⟩
  · rw [hs, sharp_pi, map_natCast, ← map_natCast (Ideal.Quotient.mk (A.PFil n))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (l_mem_pfil A n)
  · ext a
    have h := (RL.sharp_cong A).2.1 a 0
    rw [sharp_zero, sub_zero, sub_zero] at h
    rw [RingHom.mem_ker, hs, ← RingHom.mem_ker, (RL.uToQ A n).2.2.2 hn, h]
end GlobalTheory.CompanionTheory.AcrMod
