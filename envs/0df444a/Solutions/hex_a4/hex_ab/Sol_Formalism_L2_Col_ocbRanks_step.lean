-- Prove2me | solution 1 for Formalism.L2.Col.ocbRanks_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:14:06.306325+00:00
-- url     : https://prove2.me/submissions/c6e5369f-d827-46de-97f2-78e567001a33

import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
variable {Ch sel mu cst}
namespace Formalism.L2.Col
theorem _root_.solution {m2 i : ℕ} (hm : R.m = m2 + 2) (hi : i < m2) :
    ocbRanks R.k R.m R.t (i + 1) (R.N i) (cOf R (i + 1)) (R.N (i + 1)) := by
  have hk := R.m_add_three_le_k
  obtain ⟨a, ha⟩ := R.m_even
  have e1 : i * (R.t + 1) = i * R.t + i := by ring
  have e2 : (i + 1) * (R.t + 1) = (i + 1) * R.t + i + 1 := by ring
  refine ⟨by omega, R.m_even, by omega, by omega, by omega, rfl, ?_, ?_⟩
  · unfold cOf Ranks.N
    rw [e1, Nat.add_sub_cancel]
    omega
  · unfold cOf Ranks.N
    rw [e2]
    omega
end Formalism.L2.Col
