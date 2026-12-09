-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_tgt_of_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:40:37.557387+00:00
-- url     : https://prove2.me/submissions/a5472a7f-6e3c-4271-9ae4-f510f9aff11d

import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {i : ℕ} {w : rowSG Pr sel mu} {hal : AutY X R i} {hbe : AutY X R (i + 1)}
    (hd : ∀ A' B', cst.A ≤ A' → cst.B ≤ B' → E1at Ch sel mu { cst with A := A', B := B' } i w hal hbe = E1at Ch sel mu cst i w hal hbe)
    (h : TargetEquivarianceLargeDepths Ch sel mu cst i w hal hbe) : TargetEquivarianceAtPrime Ch sel mu cst i w hal hbe := by
  obtain ⟨A₀, B₀, h⟩ := h
  intro r' hr' c' hc' hx y
  have e := h (max A₀ cst.A) (max B₀ cst.B) (le_max_left _ _) (le_max_left _ _) r' hr' c' hc' hx y
  rw [hd _ _ (le_max_right _ _) (le_max_right _ _)] at e
  exact e
end Formalism.L2.Col
