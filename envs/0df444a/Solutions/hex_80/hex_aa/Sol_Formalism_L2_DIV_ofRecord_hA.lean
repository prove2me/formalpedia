-- Prove2me | solution 1 for Formalism.L2.DIV.ofRecord_hA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:50:33.270671+00:00
-- url     : https://prove2.me/submissions/32d2beae-5d98-4700-b57b-f447ce12fa3c

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_52.hex_3a.Thm_Formalism_L2_DIV_ofRecord_La
import Theorems.hex_8b.hex_06.Thm_Formalism_L2_DIV_ofRecord_aT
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
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh
namespace Formalism.L2.DIV
theorem _root_.solution (hDel : D.s.Del = (Del : ℚ)) (hEta : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)) (C : ℝ) (u : D.what₂.Word) :
    DV.SZbP D L C u = (ofRecord D L Del h0).hA C (D.mem u).A.T := by
  have s : (∑ t ∈ D.host.TT, (((ofRecord D L Del h0).aT t : ℚ) : ℝ) * Real.log ((D.mem u).A.T : ℝ)) =
      ∑ t : D.host.TT, (L.aT t : ℝ) * Real.log ((D.mem u).A.T : ℝ) := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl (fun t _ => by rw [ofRecord_aT D L Del h0 t])
  have hS : (ofRecord D L Del h0).Sc = L.Sc := by
    rw [L.Sc_eq, hDel]
    unfold NumDatum.Sc
    push_cast
    rfl
  have hE : (ofRecord D L Del h0).eta = L.etaSz := hEta.symm
  have e : (ofRecord D L Del h0).hA C (D.mem u).A.T =
      -(∑ t ∈ D.host.TT, (((ofRecord D L Del h0).aT t : ℚ) : ℝ) * Real.log ((D.mem u).A.T : ℝ)) +
        C * ((D.host.TT.card : ℝ) * L.sc.b' * (D.R.N D.R.m : ℝ) +
          (D.R.f : ℝ) * ((D.R.m : ℝ) * (ofRecord D L Del h0).eta + (ofRecord D L Del h0).Sc) * (D.R.N D.R.m : ℝ) +
          (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2) * (ofRecord D L Del h0).La := rfl
  rw [e, s, hS, hE, ofRecord_La]
  rfl
end Formalism.L2.DIV
