-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.Pt_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:33:36.80756+00:00
-- url     : https://prove2.me/submissions/743e25ea-703e-4156-870e-c18fc025edcf

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_6d.hex_b1.Thm_Formalism_MainNotions_product_first_zeroth_parts_emb_mem
import Theorems.hex_10.hex_d4.Thm_Formalism_MainNotions_product_first_zeroth_parts_blk_IntSpan
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (P : Pend D u) (h4 : ArchimedeanSignatureMatching P) (hPF : ∀ φ ∈ (D.fm u).Fi D.R.m, Pt D u φ ∈ (D.fm u).ptC)
    (w : D.what₂.places.Pl) : ∀ x ∈ (D.fm u).S D.R.m w,
      ∃ y ∈ (D.fm u).SP w, (D.fm u).ptEmb y = Pt D u ((D.fm u).emb D.R.m x) := by
  intro x hx
  refine (P.pt_co w _ (hPF _ (emb_mem _ x))).mpr (fun c => ?_)
  rw [P.Pt_eq w _ (emb_mem _ x) c]
  exact blk_IntSpan P h4 w _ (P.lat_co w x hx c)
end Formalism.MainNotions.product_first_zeroth_parts
