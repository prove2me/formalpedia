-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.S_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:17.172693+00:00
-- url     : https://prove2.me/submissions/bcc17dd8-2208-4d3f-a7a8-efda0d10f249

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_cf.hex_1a.Thm_Formalism_MainNotions_product_first_zeroth_parts_int_mem
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (i : ℕ) (w : D.what₂.places.Pl) : ((D.fm u).S i w).FG := by
  obtain ⟨t, ht⟩ := ((D.fm u).lat_good i).2.1
  refine ⟨t, le_antisymm (Submodule.span_mono (by rw [← ht]; exact Submodule.subset_span)) ?_⟩
  unfold MemberForms.S locW
  rw [Submodule.span_le]
  intro x hx
  rw [SetLike.mem_coe, ← ht] at hx
  rw [SetLike.mem_coe]
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul r y _ h =>
    have : r • y = (⟨(r : D.what₂.LL), int_mem w r⟩ : Ow D w) • y := by
      rw [Subring.smul_def, ← algebraMap_smul D.what₂.LL r y]
    rw [this]; exact Submodule.smul_mem _ _ h
end Formalism.MainNotions.product_first_zeroth_parts
