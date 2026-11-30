-- Prove2me | solution 1 for Formalism.HermitianLatticesTheory.massTelescope_std_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T12:18:38.333596+00:00
-- url     : https://prove2.me/submissions/ef41ea30-79d5-4e6b-858f-b3f095399577

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
import Theorems.hex_81.hex_f2.Thm_Formalism_HermitianLatticesTheory_massTelescope_symm
import Theorems.hex_fd.hex_15.Thm_Formalism_HermitianLatticesTheory_massTelescope_isLattice
import Theorems.hex_82.hex_28.Thm_Formalism_HermitianLatticesTheory_massTelescope_def
import Theorems.hex_fe.hex_c7.Thm_Formalism_HermitianLatticesTheory_massBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K]
namespace Formalism.HermitianLatticesTheory
theorem _root_.solution (hCM : IsCMUnram K) (n : ℕ) :
    0 < mass (massTelescope_form K n) (massTelescope_lat K n) := by
  exact (massBasic K (Fin n → K) (massTelescope_form K n) (massTelescope_symm K n)
    (fun x hx => massTelescope_def K hCM n x hx) (massTelescope_lat K n)
    (massTelescope_isLattice K n)).2.2
end Formalism.HermitianLatticesTheory
