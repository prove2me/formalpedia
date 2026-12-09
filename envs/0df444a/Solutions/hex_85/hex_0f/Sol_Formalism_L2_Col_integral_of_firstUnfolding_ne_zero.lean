-- Prove2me | solution 1 for Formalism.L2.Col.integral_of_firstUnfolding_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:16.258623+00:00
-- url     : https://prove2.me/submissions/47c69fc1-0966-444b-bcbd-ae38aaef0c05

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution {n' c' n c : ℕ} (Ψ : Loc.SF E K (n' + c') (n + c)) (a : ℕ) (qq : E)
    (hsupp : ∀ y, Ψ y ≠ 0 → ∀ s l, IntAt P (qq ^ a * y (Pi.single s 1) l))
    (psi : E → K) (vals : Finset E) (wt : K) (xj : (Fin n' → E) →ₗ[E] (Fin n → E))
    (h : Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi vals wt Ψ xj ≠ 0) (s : Fin n') (l : Fin n) :
    IntAt P (qq ^ a * xj (Pi.single s 1) l) := by
  unfold Loc.E1 at h
  have h1 := right_ne_zero_of_mul h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h2 := left_ne_zero_of_mul ht
  have h3 := hsupp _ h2 (Fin.castAdd c' s) (Fin.castAdd c l)
  have e : Loc.xx1 xj t (Pi.single (Fin.castAdd c' s) 1) (Fin.castAdd c l) = xj (Pi.single s 1) l := by
    unfold Loc.xx1
    rw [← LinearMap.toMatrix'_apply, LinearMap.toMatrix'_toLin', Matrix.of_apply]
    have hf : ¬ Loc.IsFree n' n c (Fin.castAdd c l).1 (Fin.castAdd c' s).1 := fun hf => absurd s.2 (not_lt.2 hf.1)
    rw [dif_neg hf, dif_pos (show (Fin.castAdd c' s).1 < n' from s.2), dif_pos (show (Fin.castAdd c l).1 < n from l.2),
      LinearMap.toMatrix'_apply]
    rfl
  rw [e] at h3
  exact h3
end Formalism.L2.Col
