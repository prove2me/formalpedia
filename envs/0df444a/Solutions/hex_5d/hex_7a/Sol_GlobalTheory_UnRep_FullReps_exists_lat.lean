-- Prove2me | solution 1 for GlobalTheory.UnRep.FullReps.exists_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:38.283533+00:00
-- url     : https://prove2.me/submissions/24f02bdd-2abc-4e67-b32a-f6fdd9d75632

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryClassNumberDecomposition
import Definitions.hex_ba.hex_85.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupportStatement
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_UnRep_FullReps_Bd_mul
import Theorems.hex_26.hex_f5.Thm_GlobalTheory_UnRep_FullReps_cut_inv
import Theorems.hex_d5.hex_20.Thm_GlobalTheory_UnRep_FullReps_exists_nat_bd
import Theorems.hex_44.hex_75.Thm_GlobalTheory_UnRep_FullReps_exists_supp_bd
import Theorems.hex_b9.hex_7b.Thm_GlobalTheory_UnRep_FullReps_smul_mem_of_bd
import Theorems.hex_fe.hex_4b.Thm_GlobalTheory_UnRep_FullReps_conjLat_le
import Theorems.hex_b6.hex_6c.Thm_GlobalTheory_UnRep_FullReps_conjLat_unimod
import Theorems.hex_fb.hex_73.Thm_GlobalTheory_UnRep_FullReps_moved_of_splitPl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_af.hex_64.Thm_GlobalTheory_AdLat_exists_lattice_latOf
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e3.hex_c1.Thm_GlobalTheory_NatMulMem_main
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_UnRep_StdInhab_main
import Theorems.hex_fb.hex_52.Thm_GlobalTheory_UnRep_StdInhab_moved_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.FullReps
open GlobalTheory.AdLat.Translate GlobalTheory.UnRep.SmallMat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.UnRep.FullReps
theorem _root_.solution (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (bad : ℕ) (h2 : 2 ∣ bad)
    (h : GL (Fin n) (RA (maximalRealSubfield E) E)) (hh : IsUnA (IsCMField.complexConj E) 1 h.1)
    (hs : SuppSplit (IsCMField.complexConj E) (bad * l.M) h.1) :
    ∃ (Λ : Submodule (𝓞 E) (Fin n → E)) (N : ℕ),
      (Λ : Set (Fin n → E)) = latOf (maximalRealSubfield E) h.1 (stdLat E n) ∧ (conjLat H Λ).Unimod ∧
      (conjLat H Λ).TrivAt bad ∧ (conjLat H Λ).TrivAt l.M ∧ (conjLat H Λ).LevOK N l.M ∧
      GenLat.SplitSupp H (conjLat H Λ) := by
  obtain ⟨-, -, hfg, hsp, -⟩ := StdInhab.main E H n
  obtain ⟨Λ, hΛ, -⟩ := exists_lattice_latOf (maximalRealSubfield E) E n (stdLat E n) h hfg hsp
  obtain ⟨e, -, -, he, hcut⟩ := hs
  have hcut' := cut_inv h _ hcut
  have he' : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
      ((bad * l.M : ℕ) : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal → e v = 0 := fun v hv => by
    by_contra h0
    exact (he v h0).2 hv
  obtain ⟨t, ht, hb⟩ := exists_nat_bd _ hfg hsp _ e he' _ hcut
  obtain ⟨t', ht', hb'⟩ := exists_nat_bd _ hfg hsp _ e he' _ hcut'
  obtain ⟨s, hs0, hs, hc⟩ := exists_supp_bd _ hfg hsp e _ hcut
  obtain ⟨s', hs0', hs', hc'⟩ := exists_supp_bd _ hfg hsp e _ hcut'
  have hk : (t' * t).Coprime (bad * l.M) := Nat.Coprime.mul_left ht' ht
  have hnat : ∀ u : ℕ, Ideal.span {((u * (t' * t) : ℕ) : 𝓞 E)} • (conjLat H Λ).La ≤ stdLat E n ∧
      Ideal.span {((u * (t' * t) : ℕ) : 𝓞 E)} • stdLat E n ≤ (conjLat H Λ).La := fun u => by
    refine conjLat_le H (by rw [← H.bar_eq, map_natCast]) (smul_mem_of_bd hfg hsp hΛ ?_ ?_)
    · have := hb.mul ((u * t' : ℕ) : 𝓞 E)
      rwa [← Nat.cast_mul, mul_assoc] at this
    · have := hb'.mul ((u * t : ℕ) : 𝓞 E)
      rwa [← Nat.cast_mul, mul_assoc, mul_comm t] at this
  have h1 := hnat 1
  rw [one_mul] at h1
  refine ⟨Λ, l.M * (t' * t), hΛ, conjLat_unimod H hh hΛ, ⟨_, hk.coprime_mul_right_right, h1⟩,
    ⟨_, hk.coprime_mul_left_right, h1⟩, ⟨l.odd.mul ?_, dvd_mul_right _ _, le_inf (hnat _).2 Submodule.smul_le_right⟩,
    algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) (s' * s), ?_, ?_⟩
  · exact Nat.Coprime.odd_of_right (hk.coprime_mul_right_right.coprime_dvd_right h2)
  · exact (map_ne_zero_iff _ (RingOfIntegers.algebraMap.injective _ _)).2 (mul_ne_zero hs0' hs0)
  · rw [← and_assoc]
    refine ⟨conjLat_le H ?_ (smul_mem_of_bd hfg hsp hΛ ?_ ?_), fun P hP hm => ?_⟩
    · exact (IsCMField.complexConj E).commutes ((s' * s : 𝓞 (maximalRealSubfield E)) : maximalRealSubfield E)
    · rw [map_mul]; exact hc.mul _
    · rw [mul_comm, map_mul]; exact hc'.mul _
    · rw [← StdInhab.moved_iff]
      let v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) :=
        ⟨P.comap (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E)), Ideal.comap_isPrime _ _, fun h0 =>
          mul_ne_zero hs0' hs0 (by rw [← Ideal.mem_bot, ← h0]; exact hm)⟩
      have hv : e v ≠ 0 := (v.isPrime.mem_or_mem (show s' * s ∈ v.asIdeal from hm)).elim (hs' v) (hs v)
      exact moved_of_splitPl H v (he v hv).1 P hP rfl
end GlobalTheory.UnRep.FullReps
