-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKLt1.pw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:45:41.070796+00:00
-- url     : https://prove2.me/submissions/c60f165f-52aa-4cfc-bfac-dbb9157a7ee6

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}
namespace PositivityTheory.AdelicQuotientData.PKLt1
theorem _root_.solution (hK5a : TransformsEmbedding) (hk : 1 ≤ k) (hkm : k < m) {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ)
    {ι : GA E k →* GA E m} (hι : IsEmb ι) {φ : XB E m} (hφ : Good ψ (m - 1) (φ : GA E m → ℂ)) (φ' : XB E k)
    (g : GA E k) :
    PW ψ (fun g => pT ψ k (m - k) φ (ι g)) φ' g = Wh ψ φ (ι g) * conj (Wh ψ φ' g) := by
  unfold PW Wh
  rw [(hK5a E m k hk hkm ψ hψ ι hι φ hφ).2.2.2.1 g]
end PositivityTheory.AdelicQuotientData.PKLt1
