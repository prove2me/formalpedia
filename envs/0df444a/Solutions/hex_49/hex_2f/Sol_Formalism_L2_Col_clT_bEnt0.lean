-- Prove2me | solution 1 for Formalism.L2.Col.clT_bEnt0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:52:34.929436+00:00
-- url     : https://prove2.me/submissions/487634c6-cf56-4841-83b3-ea0582960cbd

import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_d0.hex_17.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnfoldEquiv
import Definitions.hex_c9.hex_c8.Def_Formalism_LocalToGlobal_Columns_ChainLawXiTgt
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {E : Type} [Field E] {n : ℕ} (q : ℕ) (g : Sp E n →ₗ[E] Sp E n) {l s : ℕ} (hl : l < n) (hs : s < n) :
    ocbBEnt n n q g l s = Loc.atN (g (Loc.eN E n s)) l := by
  unfold ocbBEnt LocE.scE
  rw [if_pos hs, if_pos hl, sub_zero, zpow_zero, mul_one]
end Formalism.L2.Col
