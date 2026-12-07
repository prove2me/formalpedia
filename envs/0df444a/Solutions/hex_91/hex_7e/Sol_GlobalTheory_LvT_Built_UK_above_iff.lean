-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UK.above_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:54:52.017878+00:00
-- url     : https://prove2.me/submissions/d7196097-9826-4539-a43f-8a8466e81069

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_LvT_Built_UK_eq_of_pair
import Theorems.hex_66.hex_32.Thm_GlobalTheory_LvT_Built_UK_pair_eq_of_deco
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_5f.hex_0d.Thm_Formalism_L2_Col_Deco_Ok_dnN_up
import Theorems.hex_5f.hex_4f.Thm_Formalism_L2_Col_Deco_Ok_up_f_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_LvT_Pts_TAt_move
import Theorems.hex_15.hex_0e.Thm_GlobalTheory_LvT_Pts_TAt_ne
import Theorems.hex_f8.hex_1e.Thm_GlobalTheory_LvT_Pts_inv_smul_mem_of_redL
import Theorems.hex_a6.hex_a9.Thm_GlobalTheory_LvT_Pts_mem_pair_ker
import Theorems.hex_a0.hex_d3.Thm_GlobalTheory_LvT_Pts_pair_up
import Theorems.hex_95.hex_a6.Thm_GlobalTheory_LvT_Pts_pair_up_ne
import Theorems.hex_56.hex_98.Thm_GlobalTheory_LvT_Pts_redL_add
import Theorems.hex_fd.hex_a3.Thm_GlobalTheory_LvT_Pts_redL_smul
import Theorems.hex_b1.hex_16.Thm_GlobalTheory_LvT_Pts_redL_surj
import Theorems.hex_77.hex_05.Thm_GlobalTheory_TestLat_WeylLocal_le_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.UK
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂)
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n}
  {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {T : ℕ}
namespace GlobalTheory.LvT.Built.UK
theorem _root_.solution (sp : Split A T) (ht : A.Tied T) {b : S.β} (P : ST) {d d₁ : S.D b} (ho : (sp.off b).r d d₁) :
    Above A b P d d₁ ↔
      (∀ Q, Q ≠ P → pair ((tAt sp).unif Q) _ (ht.ok b d₁) = pair ((tAt sp).unif Q) _ (ht.ok b d)) ∧
      (pair ((tAt sp).unif P) _ (ht.ok b d)).Inc (pair ((tAt sp).unif P) _ (ht.ok b d₁)) := by
  have h := tAt sp
  have hd := ht.ok b d
  constructor
  · rintro ⟨x, hx, hf, rfl⟩
    have e := ht.up_deco b d P x hx hf
    refine ⟨fun Q hQ => ?_, ?_⟩
    · rw [pair_eq_of_deco _ _ e]
      exact pair_up_ne h hd hQ hx _
    · rw [pair_eq_of_deco _ (ht.ok b (A.up b d P x)) e]
      refine ⟨x, hf, le_locP _ _ hx, ?_, ?_⟩
      · ext y
        rw [mem_pair_ker _ (h.ne P), hd.dnN_up P (h.move P) (h.unif P).mem (h.unif P).nsq hx hf]
        rfl
      · have := hd.up_f_inv P (h.move P) (h.unif P).mem (h.unif P).nsq hx hf
        rw [map_natCast] at this
        exact this
  · rintro ⟨h1, x, hf, hp⟩
    have hx : x ∈ localization₂ P.1.asIdeal (A.N b d) := hp.1
    obtain ⟨x', hx', hr⟩ := redL_surj (redL (A.N b d) P.1 x)
    have hx'' : x' ∈ localization₂ P.1.asIdeal (A.N b d) := le_locP _ _ hx'
    have hf' : A.f b d P x' = 1 := by
      have hneg : (-1 : GlobalTheory.LvT.Inh.valO P.1) • x ∈ localization₂ P.1.asIdeal (A.N b d) := (locO P.1 _).smul_mem _ hx
      have h0 : redL (A.N b d) P.1 (x' + (-1 : GlobalTheory.LvT.Inh.valO P.1) • x) = 0 := by
        rw [redL_add hx'' hneg, redL_smul _ hx, hr, map_neg, map_one, neg_one_smul, add_neg_cancel]
      have h2 := inv_smul_mem_of_redL (h.unif P) ((localization₂ _ _).add_mem hx'' hneg) h0
      have h3 := hd.f_smul P (T : 𝓞 E) _ h2
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (h.unif P).mem, zero_mul, ← algebraMap_smul E (T : 𝓞 E), map_natCast,
        smul_inv_smul₀ (h.unif P).ne_zero] at h3
      have e : x' = (x' + (-1 : GlobalTheory.LvT.Inh.valO P.1) • x) + x := by rw [neg_one_smul]; abel
      have h4 := hd.f_add P _ ((localization₂ _ _).add_mem hx'' hneg) _ hx
      rw [← e, h3, zero_add] at h4
      exact h4.trans hf
    refine ⟨x', hx', hf', ?_⟩
    have e := ht.up_deco b d P x' hx' hf'
    refine eq_of_pair sp ht ((sp.off b).trans ((sp.off b).symm ho) (sp.off_up b d P x' hx' hf')) fun Q => ?_
    rw [pair_eq_of_deco _ (ht.ok b (A.up b d P x')) e]
    by_cases hQ : Q = P
    · subst hQ
      exact (pair_up h hd Q hx' hf' hr hp _).symm
    · rw [h1 Q hQ]
      exact (pair_up_ne h hd hQ hx' _).symm
end GlobalTheory.LvT.Built.UK
