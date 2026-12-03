-- Prove2me | solution 1 for P2M_Formalism_L2_Col_localization_le_of_le_localization__a2b7bb0e76ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:31:24.343904+00:00
-- url     : https://prove2.me/submissions/5a75bcee-8d00-4cad-b32d-3b26158d2636

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {Q : HeightOneSpectrum (𝓞 E)} {M L : Submodule (𝓞 E) (Sp E n)} (h : M ≤ localization₂ Q.asIdeal L) :
    localization₂ Q.asIdeal M ≤ localization₂ Q.asIdeal L := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := (mem_locP Q M x).1 hx
  obtain ⟨t, ht, htx⟩ := (mem_locP Q L _).1 (h hsx)
  exact (mem_locP Q L x).2 ⟨t * s, fun hm => (Q.isPrime.mem_or_mem hm).elim ht hs, by rw [mul_smul]; exact htx⟩
end Formalism.L2.Col
