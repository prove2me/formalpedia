-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.Re.regInt_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:37.311963+00:00
-- url     : https://prove2.me/submissions/f8e67406-84ae-474e-bae1-59a2b5ea1aaa

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_6e.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
import Definitions.hex_dc.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_CuspDiscrete
import Definitions.hex_c3.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_d2.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_ExhaustionRegularFiniteClause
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
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.Re
open GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.Rs.Re
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ} {V : Submodule ℂ (Sm E N)}
    {τ : E →+* ℂ} {m M : Multiset ℂ} (hV : HasInfCharGL V τ m) (hle : m ≤ M) (hM : M.Nodup)
    (hint : ∀ x ∈ M, ∀ y ∈ M, ∃ n : ℤ, x - y = n) : RegInt V τ :=
  ⟨m, hV, Multiset.nodup_of_le hle hM, fun x hx y hy => hint x (Multiset.mem_of_le hle hx) y (Multiset.mem_of_le hle hy)⟩
end PositivityTheory.Rg.Rs.Re
