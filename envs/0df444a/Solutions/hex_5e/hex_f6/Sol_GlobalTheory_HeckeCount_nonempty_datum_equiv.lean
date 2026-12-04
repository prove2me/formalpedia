-- Prove2me | solution 1 for GlobalTheory.HeckeCount.nonempty_datum_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:56:55.224388+00:00
-- url     : https://prove2.me/submissions/2273edbd-5dc8-4108-b98c-efe2d76a773b

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1e.hex_4a.Thm_GlobalTheory_HeckeCompare_IsAct_nat
import Theorems.hex_55.hex_55.Thm_GlobalTheory_HeckeCompare_isAct_ptAct
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_HeckeCompare_natCast_mem_conj
import Theorems.hex_a8.hex_ca.Thm_GlobalTheory_HeckeCompare_splitPrime_iff
import Theorems.hex_73.hex_56.Thm_GlobalTheory_HeckeCompare_tate_facts
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
noncomputable section
open GlobalTheory GlobalTheory.HeckeCount
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G GlobalTheory.IndefiniteRowSideFullHecke.HeckeIsogenyKernels GlobalTheory.HeckeCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {B : Type} [CommRing B] {b : Base l B} {k : Type} [Field k] {s : Sp k ⟶ Sp B}
  [IsAlgClosed k] [CharZero k] (hL : Out.Laws) (o : Obj D l b s) {p : ℕ} {P : Ideal (𝓞 E)}
include hL
namespace GlobalTheory.HeckeCount
theorem _root_.solution (h : IsSplitPrimeOff l p P) (i : ℕ) :
    Nonempty ({C₀ : Subgroup (Pts o.t) // IsHeckeDatum o.t P i C₀} ≃
      LatCount D p (conjIdeal H P) (Ideal.absNorm P ^ i)) := by
  obtain ⟨hP, -, hp, hpP, -⟩ := (splitPrime_iff l p P).1 h
  obtain ⟨⟨I⟩, -, -⟩ := tate_facts hL o
  have h0 : Ideal.absNorm P ≠ 0 := fun e => by
    rw [Ideal.absNorm_eq_zero_iff.1 e] at hpP
    exact Nat.cast_ne_zero.2 hp.pos.ne' (Ideal.mem_bot.1 hpP)
  exact ⟨(Equiv.subtypeEquivRight fun C₀ => Iff.rfl).trans
    (datumEquiv I hp.pos (fun x => (isAct_ptAct o.t _).nat p x) (natCast_mem_conj hpP) (pow_ne_zero i h0))⟩
end GlobalTheory.HeckeCount
