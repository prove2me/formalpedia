-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.tau_atT
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:48:01.039139+00:00
-- url     : https://prove2.me/submissions/dd57ff4c-57db-48c1-986b-c64b7bf73b37

import Theorems.hex_54.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prBelow_plF
import Theorems.hex_81.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prBelow_eq
import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Mathlib.Tactic
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
set_option maxHeartbeats 1000000

section
open Module NumberField IsDedekindDomain Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters

section
variable {D : D7} (L : SizeData₂ D)

theorem aux_plOver (K : Type) [Field K] [NumberField K] (p : ℕ) (z : slopeLatticeData.FinPl K) :
    z ∈ LChain2.plOver K p ↔ LChain2.prBelow z = p := by
  have hfin : {w : slopeLatticeData.FinPl K | LChain2.prBelow w = p}.Finite := by
    have hne : ∀ w : slopeLatticeData.FinPl K, w.1 ≠ ⊥ := fun w =>
      Ring.ne_bot_of_isMaximal_of_not_isField w.2 (RingOfIntegers.not_isField K)
    by_cases hp : p = 0
    · refine Set.Finite.subset Set.finite_empty (fun w hw => ?_)
      have h0 : Ideal.absNorm (w.1.under ℤ) = 0 := by
        have hw' : LChain2.prBelow w = p := hw
        rw [hp] at hw'; exact hw'
      rw [Ideal.absNorm_eq_zero_iff] at h0
      have : w.1.IsPrime := w.2.isPrime
      exact absurd h0 (mt Ideal.eq_bot_of_comap_eq_bot (hne w))
    · have hI : (Ideal.span {((p : ℕ) : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
        simp [Ideal.span_singleton_eq_bot, hp]
      have hf := Ideal.finite_factors hI
      have hsub : {w : slopeLatticeData.FinPl K | LChain2.prBelow w = p} ⊆
          (fun w : slopeLatticeData.FinPl K => (⟨w.1, w.2.isPrime, hne w⟩ : HeightOneSpectrum (𝓞 K))) ⁻¹'
            {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {((p : ℕ) : 𝓞 K)}} := by
        intro w hw
        have h1 : (Ideal.absNorm (w.1.under ℤ) : ℤ) ∈ w.1.under ℤ := Ideal.absNorm_mem _
        have hw' : Ideal.absNorm (w.1.under ℤ) = p := hw
        rw [hw'] at h1
        have h2 : ((p : ℕ) : 𝓞 K) ∈ w.1 := by
          have := Ideal.mem_comap.mp h1
          simpa using this
        show w.1 ∣ Ideal.span {((p : ℕ) : 𝓞 K)}
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact h2
      refine Set.Finite.subset (hf.preimage ?_) hsub
      intro a _ b _ h
      exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
  unfold LChain2.plOver
  rw [dif_pos hfin, Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem aux_mem_SOf (z : slopeLatticeData.FinPl D.what₂.LL) : z ∈ SOf L ↔ LChain2.prBelow z ∈ prOf L := by
  unfold SOf
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    rw [aux_plOver] at hz
    rw [hz]; exact hp
  · intro h
    exact ⟨_, h, (aux_plOver _ _ z).mpr rfl⟩

theorem aux_plB_plF (w : D.what₂.places.Pl) : plB D (plF D w) = w := by
  unfold plB plF
  exact D.plEq.symm_apply_apply w

theorem aux_plF_plB (z : slopeLatticeData.FinPl D.what₂.LL) : plF D (plB D z) = z := by
  apply Subtype.ext
  unfold plF plB
  simp only [Equiv.apply_symm_apply]

theorem aux_mem_plF (w : D.what₂.places.Pl) : plF D w ∈ SOf L ↔ D.what₂.places.resChar w ∈ prOf L := by
  rw [aux_mem_SOf, FamRec.prBelow_plF]

theorem aux_supp_mem {w : D.what₂.places.Pl} (hw : w ∈ L.supp) : plF D w ∈ SOf L := by
  rw [aux_mem_plF]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw)

theorem aux_not_supp {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∉ SOf L) : plB D z ∉ L.supp := by
  intro h
  have := aux_supp_mem L h
  rw [aux_plF_plB] at this
  exact hz this

theorem aux_sg_off (u : D.what₂.Word) {w : D.what₂.places.Pl} (hw : w ∉ L.supp) : L.sg u w = 0 := by
  unfold SizeData₂.sg
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h1 : L.gainD j w = 0 := by
    unfold SizeData₂.gainD
    split_ifs
    · rfl
    · exact L.gain_supp j w hw
  rw [h1, L.F_supp j w hw, L.E_supp u j w hw]; ring

theorem aux_sgZ (u : D.what₂.Word) (z : slopeLatticeData.FinPl D.what₂.LL) :
    sgZ L u z = ⌊DV.ur D (plB D z) (L.sg u (plB D z))⌋ := by
  unfold sgZ
  rw [Finsupp.onFinset_apply]
  split_ifs with h
  · rfl
  · rw [aux_sg_off L u (aux_not_supp L h)]
    simp [DV.ur]

theorem aux_tauZ (z : slopeLatticeData.FinPl D.what₂.LL) :
    tauZ L z = ⌊DV.ur D (plB D z) (L.tau (plB D z))⌋ := by
  unfold tauZ
  rw [Finsupp.onFinset_apply]
  split_ifs with h
  · rfl
  · rw [L.tau_supp _ (aux_not_supp L h)]
    simp [DV.ur]

theorem aux_tau_nat (hτ : TauNat L) (z : slopeLatticeData.FinPl D.what₂.LL) :
    (tauZ L z : ℝ) = (D.what₂.places.ramIdx (plB D z) : ℝ) * L.tau (plB D z) := by
  obtain ⟨n, hn⟩ := hτ (plB D z)
  rw [aux_tauZ]
  unfold DV.ur
  rw [hn, ← Nat.cast_mul, Int.floor_natCast]
  push_cast; ring

end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
theorem _root_.solution (htT : ∀ u w, D.what₂.places.resChar w = (D.mem u).A.T → L.tau w = 0) (u : D.what₂.Word)
    {z : slopeLatticeData.FinPl D.what₂.LL} (hz : LChain2.prBelow z = (D.mem u).A.T) : tauZ L z = 0  := by
  have h : D.what₂.places.resChar (plB D z) = (D.mem u).A.T := by rw [← FamRec.prBelow_eq]; exact hz
  rw [aux_tauZ, htT u _ h]
  simp [DV.ur]

