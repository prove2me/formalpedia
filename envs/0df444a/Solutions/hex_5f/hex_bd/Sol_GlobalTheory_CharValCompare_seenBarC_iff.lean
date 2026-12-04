-- Prove2me | solution 1 for GlobalTheory.CharValCompare.seenBarC_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:51:35.789894+00:00
-- url     : https://prove2.me/submissions/8b520152-e8e5-46f6-930b-f04ab2213ba4

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CharValCompare_T_mem
import Theorems.hex_6c.hex_30.Thm_GlobalTheory_CharValCompare_T_eq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_20.hex_cf.Thm_GlobalTheory_exists_comap_eq_or_eq_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7} {Z : Dat} {s : Seam D Z.X} {χ : TaylorLogMetric.IdE D → ℂ}
  {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} {S : Set ℕ}
  {mu : Tup Z.X.F Z.X.E Z.X.K S} {cst : LocCst Z.X (rowSG Z.Pr sel mu)}
namespace GlobalTheory.CharValCompare
theorem _root_.solution (hZ : Z.Ok) {u : Z.Pr.Word} {P : HeightOneSpectrum (𝓞 Z.X.E)} (hP : P ∈ Z.Pr.vT u) (w : HeightOneSpectrum (𝓞 Z.X.K)) :
    seenBarC Z.Pr u w ↔ ((Z.Pr.T u : ℕ) : 𝓞 Z.X.K) ∈ w.asIdeal ∧ ∃ τ, SeesPbar w τ P := by
  constructor
  · intro h
    obtain ⟨τ₀⟩ : Nonempty Z.X.Tau := Fintype.card_pos_iff.1 hZ.fields.f_pos
    have hT : ((Z.Pr.T u : ℕ) : 𝓞 Z.X.K) ∈ w.asIdeal := by
      rw [T_eq hZ u τ₀]
      exact Ideal.mul_mem_left _ _ (h τ₀)
    obtain ⟨τ, h1 | h1⟩ := GlobalTheory.exists_comap_eq_or_eq_conj Z.X hZ.fieldsConditions _ (hZ.primes.T_prime u) w P hT (T_mem hZ hP)
    · have h2 : Z.X.conjO (Z.Pr.piT u) ∈ (pullW τ w).asIdeal := h τ
      rw [show pullW τ w = P from h1] at h2
      exact absurd h2 (conj_piT_notMem hZ.primes u ⟨P, hP⟩)
    · exact ⟨hT, τ, h1⟩
  · rintro ⟨_, τ, h⟩ τ'
    have h2 : cO Z.X.E (Z.Pr.piT u) ∈ (pullW τ w).asIdeal := by
      rw [show pullW τ w = conjPrime₂ P from h, mem_conjP, cO_cO]
      exact decoFin_mem_of_mem_divs hP
    have h3 : Z.X.embO τ' (Z.X.conjO (Z.Pr.piT u)) = Z.X.embO τ (Z.X.conjO (Z.Pr.piT u)) := by
      apply RingOfIntegers.ext
      change Z.X.emb τ' (star (Z.Pr.piT u : Z.X.E)) = Z.X.emb τ (star (Z.Pr.piT u : Z.X.E))
      rw [hZ.fields.emb_star, hZ.fields.emb_star, hZ.primes.piT_Kq u τ' τ]
    rw [h3]
    exact h2
end GlobalTheory.CharValCompare
