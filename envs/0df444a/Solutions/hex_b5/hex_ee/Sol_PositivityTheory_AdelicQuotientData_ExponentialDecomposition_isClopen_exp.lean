-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.ExponentialDecomposition.isClopen_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:00:10.035843+00:00
-- url     : https://prove2.me/submissions/da5ee98e-ce2b-4685-aa43-8d28a8374285

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_27.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ExponentialDecomposition
import Theorems.hex_5c.hex_f1.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_isOpen_exp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
open PositivityTheory.AdelicQuotientData.ExponentialDecomposition
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
namespace PositivityTheory.AdelicQuotientData.ExponentialDecomposition
theorem _root_.solution (l : Fin n → ℤ) : IsClopen {x : GL (Fin n) F | Iwasawa.iwasawaExponent F n x = l} :=
  ⟨isOpen_compl_iff.1 (isOpen_exp F n {l}ᶜ), isOpen_exp F n {l}⟩
end PositivityTheory.AdelicQuotientData.ExponentialDecomposition
