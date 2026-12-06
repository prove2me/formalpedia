-- Prove2me | solution 1 for GlobalTheory.ColNorms.LastDatum.locSmall_locTop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:31:05.229475+00:00
-- url     : https://prove2.me/submissions/5acd9452-791e-4827-a09d-3adce7a4ea21

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_41.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSixth
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
import Definitions.hex_a3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecond
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_ef.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantEighth
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_57.hex_f1.Thm_GlobalTheory_ColNorms_LastDatum_norm_psi
import Theorems.hex_56.hex_01.Thm_GlobalTheory_SymLevelDatum_intAt_add_iff
import Theorems.hex_c3.hex_7c.Thm_GlobalTheory_SymLevelDatum_locSmall_phiGS
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_TopStep_atNL_last
import Theorems.hex_16.hex_70.Thm_GlobalTheory_TopStep_intAt_nat
import Theorems.hex_52.hex_4e.Thm_GlobalTheory_TopStep_locTop_congr
import Theorems.hex_6f.hex_0a.Thm_GlobalTheory_TopStep_locTop_supp
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_7e.hex_65.Thm_GlobalTheory_TopStep_rank_add_mul_eq_penultimate_rank
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.BasicNotions
open NumberField
end Formalism.BasicNotions
end
end
section
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
end Red
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Local
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
variable {P}
end Local
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
end Red
end GlobalTheory.TopStep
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
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.LastDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory.TopStep
variable {X : Fields}
variable {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
theorem solution (hm : R.m = m2 + 2) (hc : cst.Ok) (hs : cst.sharp = true) {P : rowSG Pr sel mu} (hP : P.1 ∈ Pr.vGs)
    {y' : Sp X.E (R.N (m2 + 1))} (hy' : ∀ i, IntAt P.1 ((Formalism.L2.Col.qOf P.1 : X.E) * y' i)) :
    LocSmall (Formalism.L2.Col.qOf P.1) (stdAt X.E (R.N (m2 + 1)) P.1) (stdAt X.E (R.N R.m) P.1)
      (fun y => locTop Ch sel mu cst m2 P y y') 1 := by
  have hq := qOf_ne_zero (P := P.1)
  have hsingle : ∀ s : Fin (R.N (m2 + 1)), (Pi.single s 1 : Sp X.E (R.N (m2 + 1))) ∈ stdAt X.E (R.N (m2 + 1)) P.1 := fun s =>
    mem_stdAt.2 fun i => by
      rw [Pi.single_apply]
      split_ifs
      · simpa using intAt_nat (P := P.1) 1
      · simpa using intAt_nat (P := P.1) 0
  refine ⟨fun x hx y hy => mem_stdAt.2 fun l => ?_, fun x z hz => ?_, fun σ x => ?_⟩
  · rw [apply_eq_sum]
    exact intAt_sum _ fun j _ => (mem_stdAt.1 hy j).mul (mem_stdAt.1 (locTop_supp hm hP hx j) l)
  · have hz' : ∀ s l, IntAt P.1 (z (Pi.single s 1) l) := fun s l => mem_stdAt.1 (hz _ (hsingle s)) l
    have e : ∀ s l, (x + (Formalism.L2.Col.qOf P.1 : X.E) • z) (Pi.single s 1) l =
        x (Pi.single s 1) l + (Formalism.L2.Col.qOf P.1 : X.E) * z (Pi.single s 1) l := fun s l => rfl
    have hi : ∀ s l, IntAt P.1 ((x + (Formalism.L2.Col.qOf P.1 : X.E) • z) (Pi.single s 1) l) ↔ IntAt P.1 (x (Pi.single s 1) l) :=
      fun s l => by rw [e, GlobalTheory.SymLevelDatum.intAt_add_iff P.1 ((intAt_nat _).mul (hz' s l))]
    by_cases hx : ∀ s l, IntAt P.1 (x (Pi.single s 1) l)
    · refine locTop_congr hm hc hP hy' fun s l => ⟨(hi s l).2 (hx s l), hx s l, ?_⟩
      rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hq]
      exact hz' s l
    · have h1 : locTop Ch sel mu cst m2 P x y' = 0 := by
        by_contra h
        exact hx fun s l => mem_stdAt.1 (locTop_supp hm hP h s) l
      have h2 : locTop Ch sel mu cst m2 P (x + (Formalism.L2.Col.qOf P.1 : X.E) • z) y' = 0 := by
        by_contra h
        exact hx fun s l => (hi s l).1 (mem_stdAt.1 (locTop_supp hm hP h s) l)
      exact h2.trans h1.symm
  · show ‖σ (locTop Ch sel mu cst m2 P x y')‖ ≤ 1
    unfold locTop
    rw [map_mul, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) ?_
    · unfold PhiTop
      rw [if_pos hP, hs, if_pos rfl]
      have hq0 : Formalism.L2.Col.qOf P.1 ≠ 0 := fun h0 => P.1.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
      have hN : ∀ j, R.N j = R.k + j * R.t + j := fun j => by unfold Ranks.N; ring
      have h0 : Formalism.L2.Col.cOf R (m2 + 1) = 0 := by unfold Formalism.L2.Col.cOf; omega
      refine (GlobalTheory.SymLevelDatum.locSmall_phiGS X.E X.K P.1 _ _ _ _ _ _ _ R.m _ _ 0 _ hq0 (Ideal.absNorm_mem _)
        ?_ ?_ ?_ ?_ ?_).2.2 σ _
      · rw [h0, rank_add_mul_eq_penultimate_rank hm, add_zero]
      · rw [h0, hN, hN, hm, show m2 + 2 = m2 + 1 + 1 from rfl, add_mul (m2 + 1) 1]; omega
      · rw [hN]; omega
      · rw [hN]; omega
      · unfold Ranks.r; omega
    · unfold ftY
      rw [if_pos hP]
      split_ifs with h
      · refine (norm_psi hc P ?_ σ).le
        have he : IntAt P.1 ((epsSg : ℤ) : X.E) := intCast_mem (intRing P.1) _
        have h' : ∀ j, IntAt P.1 (x (Pi.single j 1) (Br.iL (N_m_succ R))) := fun j => by
          have := h j
          rwa [LinearMap.comp_apply, atNL_last] at this
        have := he.mul (intAt_sum Finset.univ fun j _ => (hy' j).mul (h' j))
        convert this using 1
        rw [LinearMap.comp_apply, atNL_last, apply_eq_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp
