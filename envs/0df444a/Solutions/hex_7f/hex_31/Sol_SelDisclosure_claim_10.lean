-- Prove2me | solution 1 for SelDisclosure.claim_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:11:00.944963+00:00
-- url     : https://prove2.me/submissions/5b86c202-5207-4abe-8817-0b01ba745da6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor
import Theorems.hex_2f.hex_11.Thm_SelDisclosure_proposition_9

open MeasureTheory ProbabilityTheory Filter Topology
open SelDisclosure

private lemma distFactor_le_of_splinters {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D']
    [DecidableEq D] (G : Game J D) (G' : Game J D') (hsplit : Splinters G.f G'.f) :
    ∀ j k : Fin J, distFactor G.f j k ≤ distFactor G'.f j k := by
  intro j k
  rcases hsplit with ⟨π, hπ⟩
  unfold distFactor
  by_cases htop : (⨆ d', ENNReal.ofReal (G'.f k d') / ENNReal.ofReal (G'.f j d')) = ⊤
  · rw [htop]; exact le_top
  · refine iSup_le fun d => ?_
    set M : ENNReal := ⨆ d', ENNReal.ofReal (G'.f k d') / ENNReal.ofReal (G'.f j d')
    set S : Finset D' := Finset.univ.filter (fun d' => π d' = d)
    have hterm : ∀ d' ∈ S, ENNReal.ofReal (G'.f k d') ≤ M * ENNReal.ofReal (G'.f j d') := by
      intro d' _
      have hd' : ENNReal.ofReal (G'.f k d') / ENNReal.ofReal (G'.f j d') ≤ M :=
        le_iSup (fun d' => ENNReal.ofReal (G'.f k d') / ENNReal.ofReal (G'.f j d')) d'
      by_cases hj : ENNReal.ofReal (G'.f j d') = 0
      · rw [hj] at hd' ⊢
        by_cases hk : ENNReal.ofReal (G'.f k d') = 0
        · simp [hk]
        · exfalso
          rw [ENNReal.div_zero hk] at hd'
          exact htop (top_le_iff.mp hd')
      · exact ENNReal.div_le_iff_le_mul (Or.inl hj) (Or.inl ENNReal.ofReal_ne_top) |>.mp hd'
    have hsum : ∑ d' ∈ S, ENNReal.ofReal (G'.f k d') ≤ M * ∑ d' ∈ S, ENNReal.ofReal (G'.f j d') := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d' _ => G'.f_nonneg k d'),
        ← ENNReal.ofReal_sum_of_nonneg (fun d' _ => G'.f_nonneg j d'),
        hπ k d, hπ j d] at hsum
    by_cases hj : ENNReal.ofReal (G.f j d) = 0
    · rw [hj] at hsum ⊢
      simp only [mul_zero, nonpos_iff_eq_zero] at hsum
      simp [hsum]
    · exact ENNReal.div_le_of_le_mul' (by rwa [mul_comm])

theorem solution {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D'] [DecidableEq D]
    (G : Game J D) (G' : Game J D') (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hsplit : Splinters G.f G'.f)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β') :
    eqReceiverPayoff G ur σ β ≤ eqReceiverPayoff G' ur σ' β' := by
  exact (proposition_9 G G' hG hθ hp hg ur hur σ β hσ σ' β' hσ').1
    (fun j k _ => distFactor_le_of_splinters G G' hsplit j k)
