-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChTw.Match.exists_unitary_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:05:17.707717+00:00
-- url     : https://prove2.me/submissions/bfefc6eb-64f7-461c-bb22-46277958bf25

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_f6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcPrVEqOneOfAdAt
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_54.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicLiftTypePrimeReductions
import Theorems.hex_d3.hex_5a.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_UnitaryLift_exists_lift
import Theorems.hex_29.hex_bd.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_UnitaryLift_false_of_primes_mem
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_ColPeriod_mem_divs
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_09.hex_2d.Thm_GlobalTheory_Mem_Col2_AdPlace_bc_prV_eq_one_of_adAt
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_19.hex_ab.Thm_GlobalTheory_Mem_DetClass_exists_lift
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_0a.hex_be.Thm_GlobalTheory_TestLat_WeylLocal_exists_lift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match
open UnitaryLift
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (u : B.Word) (n : ℕ)
    (x : ∀ w : (B.primes X).vGs, GL (Fin n) (𝓞 B.fields.E ⧸ w.1.asIdeal)), ∃ t : GA B n,
      (∃ p : DecoF B.fields.E n ∅ ∅ ∅, PtOf t p ∧ p.deco.1.N = stdLat B.fields.E n) ∧
      (∀ v : HeightOneSpectrum (𝓞 B.host.F), ((B.T u : 𝓞 B.host.F) ∈ v.asIdeal ∨ ∀ j, (B.host.g j : 𝓞 B.host.F) ∉ v.asIdeal) →
        bc (prV (E := B.host.E) v) t = 1) ∧
      ∀ (w : (B.primes X).vGs) (r j : Fin n), HasRes w.1 (adAt B.host.F w.1 ((t : Matrix (Fin n) (Fin n) _) r j)) ((x w).1 r j) := by
  intro B X I _ l u n x
  classical
  have hPr := l.pr
  have hne : ∀ i, B.fields.conjO ((B.primes X).piG i) ≠ 0 := fun i h => by
    have e := hPr.piG_norm i
    rw [h, mul_zero] at e
    exact (hPr.g_prime i).ne_zero (by exact_mod_cast e.symm)
  have hvG : ∀ w : HeightOneSpectrum (𝓞 B.fields.E), w ∈ (B.primes X).vGs →
      ∃ i, B.fields.conjO ((B.primes X).piG i) ∈ w.asIdeal := by
    intro w h
    rcases Finset.mem_union.1 h with h | h
    exacts [⟨0, (mem_divs (hne 0) w).1 h⟩, ⟨1, (mem_divs (hne 1) w).1 h⟩]
  have hgI : ∀ w : HeightOneSpectrum (𝓞 B.fields.E), w ∈ (B.primes X).vGs ∨ conjPrime₂ w ∈ (B.primes X).vGs →
      ∃ i, (((B.primes X).g i : ℕ) : 𝓞 B.fields.E) ∈ w.asIdeal := by
    rintro w (h | h)
    · obtain ⟨i, hi⟩ := hvG w h
      exact ⟨i, by rw [← hPr.piG_norm i]; exact Ideal.mul_mem_left _ _ hi⟩
    · obtain ⟨i, hi⟩ := hvG _ h
      refine ⟨i, ?_⟩
      rw [← hPr.piG_norm i]
      apply Ideal.mul_mem_right
      have h2 := (mem_conjP w _).1 hi
      rwa [show cO B.fields.E (B.fields.conjO ((B.primes X).piG i)) = (B.primes X).piG i from cO_cO _] at h2
  have hgne : ∀ i i' : Fin 2, i ≠ i' → (B.primes X).g i ≠ (B.primes X).g i' := by
    intro i i' h
    fin_cases i <;> fin_cases i'
    · exact absurd rfl h
    · exact hPr.g_ne
    · exact fun e => hPr.g_ne e.symm
    · exact absurd rfl h
  have hQ : ∀ P ∈ (B.primes X).vGs, conjPrime₂ P ∉ (B.primes X).vGs := by
    intro P hP hP'
    obtain ⟨i, hi⟩ := hvG P hP
    obtain ⟨i', hi'⟩ := hvG _ hP'
    have hi'' := (mem_conjP P _).1 hi'
    rw [show cO B.fields.E (B.fields.conjO ((B.primes X).piG i')) = (B.primes X).piG i' from cO_cO _] at hi''
    by_cases e : i = i'
    · subst e
      obtain ⟨a, b, hab⟩ := hPr.piG_cop i
      apply P.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← hab]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hi'') (Ideal.mul_mem_left _ _ hi)
    · have h1 : (((B.primes X).g i : ℕ) : 𝓞 B.fields.E) ∈ P.asIdeal := by
        rw [← hPr.piG_norm i]; exact Ideal.mul_mem_left _ _ hi
      have h2 : (((B.primes X).g i' : ℕ) : 𝓞 B.fields.E) ∈ P.asIdeal := by
        rw [← hPr.piG_norm i']; exact Ideal.mul_mem_right _ _ hi''
      exact false_of_primes_mem P.isPrime.ne_top (hPr.g_prime i) (hPr.g_prime i') (hgne i i' e) h1 h2
  obtain ⟨t, hpt, hoff, hres⟩ := exists_lift (F := B.host.F) B.sp.cm n _ hQ x
  refine ⟨t, hpt, fun v hv => ?_, hres⟩
  refine GlobalTheory.Mem.Col2.AdPlace.bc_prV_eq_one_of_adAt _ _ n v t fun w hw i j => ?_
  have hunder : ∀ m : ℕ, ((m : ℕ) : 𝓞 B.fields.E) ∈ w.asIdeal → ((m : ℕ) : 𝓞 B.host.F) ∈ v.asIdeal := by
    intro m hm
    rw [← hw]
    show ((m : ℕ) : 𝓞 B.host.F) ∈ w.asIdeal.under (𝓞 B.host.F)
    rwa [Ideal.under_def, Ideal.mem_comap, map_natCast]
  have hfree : w ∉ (B.primes X).vGs ∧ conjPrime₂ w ∉ (B.primes X).vGs := by
    by_contra hcon
    obtain ⟨k, hk⟩ := hgI w (by tauto)
    have hkv := hunder _ hk
    rcases hv with hv | hv
    · have hT : (((B.primes X).T u : ℕ) : 𝓞 B.host.F) ∈ v.asIdeal := hv
      exact false_of_primes_mem v.isPrime.ne_top (hPr.T_prime u) (hPr.g_prime k) (hPr.T_ne_g u k) hT hkv
    · exact hv k hkv
  exact hoff w hfree.1 hfree.2 i j
end GlobalTheory.Mem.Col2.TC.ChTw.Match
