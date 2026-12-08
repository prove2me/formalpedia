-- Prove2me | solution 1 for Formalism.L2.Col.vl_natW_lamTrue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:45:10.969871+00:00
-- url     : https://prove2.me/submissions/f1db01df-3263-4078-a8b6-f7e3ffd16810

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Theorems.hex_de.hex_e0.Thm_Formalism_L2_Forms_natW_shW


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
  (hc : CMData X.F X.E) (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ)
omit hc hX σ₀ hσ
namespace Formalism.L2.Col
theorem _root_.solution (τ : X.Tau) : (W.lamTrue u i τ).natW = (W.lamN u i τ).natW := by
  rw [lamTrue_eq_shW]
  exact natW_shW _ _
end Formalism.L2.Col
