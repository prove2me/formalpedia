-- Prove2me | solution 1 for GlobalTheory.MemLoc.TFil.fil_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:53:46.893219+00:00
-- url     : https://prove2.me/submissions/7256e825-cc3f-4718-a72a-abb0e099575f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsDataStatement
import Definitions.hex_53.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPowStatement
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLogTeichmullerAcrisEqMuMulUnitStatement
import Definitions.hex_06.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisLogTeichmullerUniqueGaloisFrobeniusBdRStatement
import Definitions.hex_44.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelopeStatement
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Theorems.hex_29.hex_0e.Thm_GlobalTheory_T_bdRPlus_filtration_eq_fontaineXi_pow
import Theorems.hex_ab.hex_f2.Thm_GlobalTheory_T_thetaBdRPlus_surjective_ker_units_equivariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TFil
variable {l : ℕ} [Fact l.Prime]
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
namespace GlobalTheory.MemLoc.TFil
theorem _root_.solution {e : Per.Fl l} (he : IsEps e) (y v : Per.BdRp l) (hv : IsUnit v)
    (hy : y = aDp l (xi e) * v) : y ∈ Per.FilP l 1 ∧ y ∉ Per.FilP l 2 := by
  obtain ⟨hF, hr, -, -⟩ := GlobalTheory.T.bdRPlus_filtration_eq_fontaineXi_pow l e he
  obtain ⟨-, hk, -, -, -⟩ := GlobalTheory.T.thetaBdRPlus_surjective_ker_units_equivariant l
  refine ⟨(hF 1 y).2 ⟨v, by rw [hy, pow_one]⟩, fun h => ?_⟩
  obtain ⟨c, hc⟩ := (hF 2 y).1 h
  have h1 : v - aDp l (xi e) * c = 0 := by
    apply hr
    rw [mul_sub, ← hy, hc]
    ring
  have h2 : v ∈ Per.FilP l 1 := (hF 1 v).2 ⟨c, by rw [pow_one]; exact sub_eq_zero.1 h1⟩
  exact (hv.map (Per.θD l)).ne_zero ((hk v).2 h2)
end GlobalTheory.MemLoc.TFil
