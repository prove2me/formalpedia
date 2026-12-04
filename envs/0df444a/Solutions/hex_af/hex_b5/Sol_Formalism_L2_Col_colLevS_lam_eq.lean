-- Prove2me | solution 1 for Formalism.L2.Col.colLevS_lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:07:31.234416+00:00
-- url     : https://prove2.me/submissions/28d19082-c697-4e83-9611-eb6f045d94e5

import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
import Theorems.hex_70.hex_e4.Thm_Formalism_L2_Col_gll_N
import Theorems.hex_1a.hex_93.Thm_Formalism_L2_Col_gll_t_pos
import Theorems.hex_f9.hex_48.Thm_Formalism_L2_Col_gll_Nm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_9d.hex_db.Thm_Formalism_L2_Col_glm_lamGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
open Formalism.L2.Forms (InJ aOf skipOf fcOf)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']
namespace Formalism.L2.Col
theorem _root_.solution {j : ℕ} (hj : j ≤ R.m) (w : Pr.vGs) (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* k') (σ₀ : X.K →+* ℂ)
    (M : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)) (hM : M ∈ (colLevS Ch j w).H) :
    σ₀ (((colLevS Ch j w).lam ⟨M, hM⟩ : X.Kˣ) : X.K) =
      Formalism.L2.Forms.lamJ (glmPsi e σ₀ (Ch.psi0 w)) (fun s => glmChi e σ₀ (extChi (fun s => Ch.chi s w) s)) (aOf R j) R.t j (skipOf R j)
        ((M : Matrix (Fin (R.N j)) (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)).map e) := by
  have ht := gll_t_pos R
  have key : ∀ l : Lev (𝓞 X.E ⧸ w.1.asIdeal) X.K (R.N j), l = colLevS Ch j w → ∀ hM' : M ∈ l.H,
      σ₀ ((l.lam ⟨M, hM'⟩ : X.Kˣ) : X.K) =
        Formalism.L2.Forms.lamJ (glmPsi e σ₀ (Ch.psi0 w)) (fun s => glmChi e σ₀ (extChi (fun s => Ch.chi s w) s)) (aOf R j) R.t j
          (skipOf R j) ((M : Matrix (Fin (R.N j)) (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)).map e) := by
    intro l hl hM'
    by_cases h1 : j + 1 < R.m
    · have ha : aOf R j = R.k + j := if_pos (by omega)
      have hs : skipOf R j = R.k := if_pos h1
      rw [ha, hs]
      have hl' : l = ⟨HX (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) R.k R.t j,
          lamX (Ch.psi0 w) (extChi fun s => Ch.chi s w) (R.N j) R.k R.m R.t j⟩ := by
        rw [hl]; unfold colLevS colLev; rw [if_pos h1, if_pos (by omega)]
      subst hl'
      refine glm_lamGen e σ₀ _ _ (SX R.k R.m j) ht (by rw [gll_N]) (fun x hx => ?_) ⟨M, hM'⟩
      unfold SX
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, h | h⟩
        · exact h
        · omega
      · intro h; exact ⟨by omega, Or.inl h⟩
    · by_cases h2 : j + 1 = R.m
      · have ha : aOf R j = R.k + j := if_pos (by omega)
        have hs : skipOf R j = R.N j := if_neg h1
        rw [ha, hs]
        have hl' : l = ⟨HX (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) R.k R.t j ⊓ fixCol (R.N j) (𝓞 X.E ⧸ w.1.asIdeal) R.k,
            (lamX (Ch.psi0 w) (extChi fun s => Ch.chi s w) (R.N j) R.k R.m R.t j).comp (Subgroup.inclusion inf_le_left)⟩ := by
          rw [hl]; unfold colLevS; rw [if_neg h1, if_pos h2]
        subst hl'
        refine glm_lamGen e σ₀ _ _ (SX R.k R.m j) ht (by rw [gll_N]) (fun x hx => ?_) ⟨M, hM'.1⟩
        unfold SX
        rw [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro _; rw [gll_N]; omega
        · intro _; exact ⟨by omega, Or.inr h2⟩
      · have hjm : j = R.m := by omega
        subst hjm
        have ha : aOf R R.m = R.r := if_neg (by omega)
        have hs : skipOf R R.m = R.N R.m := if_neg h1
        rw [ha, hs]
        have hl' : l = ⟨HXmsharp (𝓞 X.E ⧸ w.1.asIdeal) (R.N R.m) R.k R.r R.t R.m,
            lamXmsharp (Ch.psi0 w) (extChi fun s => Ch.chi s w) (R.N R.m) R.k R.r R.t R.m⟩ := by
          rw [hl]; unfold colLevS; rw [if_neg h1, if_neg h2]
        subst hl'
        refine glm_lamGen e σ₀ _ _ (Finset.range (R.r - 1)) ht (by rw [gll_Nm]; omega) (fun x hx => ?_) ⟨M, hM'.1.1⟩
        rw [Finset.mem_range]
        constructor
        · intro _; rw [gll_Nm]; omega
        · intro _; omega
  exact key _ rfl hM
end Formalism.L2.Col
