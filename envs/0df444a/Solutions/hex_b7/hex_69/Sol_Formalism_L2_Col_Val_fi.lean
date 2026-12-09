-- Prove2me | solution 1 for Formalism.L2.Col.Val.fi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:38:43.43665+00:00
-- url     : https://prove2.me/submissions/80c743d3-f406-44d3-94c2-780ffa74c737

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_10.hex_95.Thm_Formalism_L2_Col_fi_iff_FiC
import Theorems.hex_d2.hex_a8.Thm_Formalism_L2_Col_tieLev_isLevOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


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
  (u : Pr.Word) (i : ℕ) (c₀ : DiaG X.E (Pr.vT u)) (hS : DecoPtSurj hc (R.N i) (Pr.vT u) Pr.vGs)
namespace Formalism.L2.Col
namespace Val
theorem _root_.solution (Q : ValCrd W Λ σ₀ u i) : Val.Fi W Λ hc hX hPr σ₀ hσ u i c₀ hS Q := by
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  intro φ
  exact fi_iff_FiC hc σ₀ hσ (W.lamTrue u i) (fun d => d.1.Lsh) (Λ i) c₀ (stepOk W Λ hX u i) hS
    (tieLev_isLevOf hc hX hPr σ₀ u (Λ i)) φ
end Val
end Formalism.L2.Col
