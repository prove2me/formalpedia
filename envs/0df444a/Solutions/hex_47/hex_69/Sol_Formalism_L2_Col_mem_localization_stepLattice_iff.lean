-- Prove2me | solution 1 for Formalism.L2.Col.mem_localization_stepLattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:28.692978+00:00
-- url     : https://prove2.me/submissions/6e29ba9c-2f14-4f47-bb11-36a4330d90db

import Definitions.hex_c1.hex_01.Def_Formalism_LocalToGlobal_Columns_TiedValBw
import Definitions.hex_d7.hex_87.Def_Formalism_LocalToGlobal_Columns_TiedValBwL
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Definitions.hex_77.hex_a0.Def_Formalism_LocalToGlobal_Columns_TiedValBwP
import Theorems.hex_1c.hex_6d.Thm_Formalism_L2_Col_BvLat_equivG
import Theorems.hex_d8.hex_8d.Thm_Formalism_L2_Col_GSD_mem_intOf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ)
include hX
namespace Formalism.L2.Col
theorem _root_.solution (w : HeightOneSpectrum (𝓞 X.K)) (v : {P // P ∈ Pr.vT u}) (x : (stepGSD W Λ u i).EqFun) :
    x ∈ localization₂ w.asIdeal (stepBv W Λ u i v) ↔ ∀ c : StCl W Λ u i,
      (x : (stepGSD W Λ u i).D → (stepGSD W Λ u i).V) ((stepGSD W Λ u i).outSec.rep c) ∈
        localization₂ w.asIdeal (BvLat W u i v ((stepGSD W Λ u i).outSec.rep c)) := by
  constructor
  · rintro ⟨t, ht, h⟩ c
    exact ⟨t, ht, h _⟩
  · intro h
    classical
    let _ := (stepOk W Λ hX u i).fintypeCl
    choose t ht htx using h
    refine ⟨∏ c, t c, ?_, ?_⟩
    · intro hmem
      obtain ⟨c, -, hc'⟩ := (w.isPrime.prod_mem_iff).1 hmem
      exact ht c hc'
    · refine ((stepGSD W Λ u i).mem_intOf_iff _ (BvLat_equivG W u i (Λ i) v) (stepGSD W Λ u i).outSec _).2 fun c => ?_
      have h2 : ∀ F : VV X.K (W.lamTrue u i), t c • F ∈ BvLat W u i v ((stepGSD W Λ u i).outSec.rep c) →
          (∏ c, t c) • F ∈ BvLat W u i v ((stepGSD W Λ u i).outSec.rep c) := by
        intro F hF
        rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ c), mul_comm]
        have e : ((∏ x ∈ Finset.univ.erase c, t x) * t c) • F = (∏ x ∈ Finset.univ.erase c, t x) • (t c • F) := mul_smul _ _ _
        rw [e]
        exact Submodule.smul_mem _ _ hF
      exact h2 _ (htx c)
end Formalism.L2.Col
