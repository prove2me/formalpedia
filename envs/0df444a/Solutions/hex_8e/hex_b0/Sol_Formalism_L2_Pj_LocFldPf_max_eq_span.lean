-- Prove2me | solution 1 for Formalism.L2.Pj.LocFldPf.max_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:43:36.995581+00:00
-- url     : https://prove2.me/submissions/9f49842f-7e22-4e48-af67-b95858b2ccf1

import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
import Theorems.hex_dd.hex_bf.Thm_Formalism_L2_Pj_LocFldPf_lt_one_iff_le
import Theorems.hex_44.hex_59.Thm_Formalism_L2_Pj_LocFldPf_mem_max_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open IsDedekindDomain NumberField HeightOneSpectrum Filter
open scoped WithZero Topology
open Formalism.L2.Pj.LocFldPf
variable {R : Type} [CommRing R] [IsDedekindDomain R] {L : Type} [Field L] [Algebra R L]
  [IsFractionRing R L] (w : HeightOneSpectrum R)
local notation "Lw" => adicCompletion L w
local notation "Ow" => adicCompletionIntegers L w
namespace Formalism.L2.Pj.LocFldPf
theorem _root_.solution {π : Ow} (hπ : Valued.v (π : Lw) = WithZero.exp (-1 : ℤ)) :
    IsLocalRing.maximalIdeal Ow = Ideal.span {π} := by
  ext x
  rw [mem_max_iff, Ideal.mem_span_singleton, lt_one_iff_le, ← hπ]
  exact (adicCompletionIntegers.integers L w).le_iff_dvd
end Formalism.L2.Pj.LocFldPf
